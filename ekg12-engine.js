/* =========================================================================
   12-LEAD EKG ENGINE — shared by 12-Lead-Trainer.html and EMR-Sim (app.js)
   -------------------------------------------------------------------------
   One copy of the cardiac-vector model, morphology bank, paced rhythms,
   artifact model and answer key, so an improvement here reaches both the
   trainer and the EMR. Change it here, then bump the ?v= tag in BOTH
   12-Lead-Trainer.html and EMR-Sim.html.

   Loaded as a plain <script> before each page's own script; everything
   below is visible to the scripts that load after it.
   - 12-Lead Trainer adds its quiz lists (GROUPS, CONFUSE, OPT) and its view.
   - app.js adds the EMR-only patterns, the printed-page renderer and the
     window.EKGEngine API (see "EMR-SIM ADDITIONS" in app.js).
   The Monitor and Telemetry simulators use the simpler engine in
   ekg-waveforms.js instead.
   ========================================================================= */
'use strict';
/* =====================================================================
   CONSTANTS — paper geometry (all drawing is done in millimetres)
   ===================================================================== */
const DT = 0.001;              // sample interval (s)
const MM_PER_S = 25;           // paper speed
const MM_PER_MV = 10;          // gain
const PAGE_S = 10;             // one 12-lead page = 10 s
const COL_S = 2.5;             // each column of the 3 x 4 layout
const LEFT_MM = 10;            // left margin holding the 1 mV calibration pulse
const PAGE_MM = PAGE_S*MM_PER_S;   // 250 mm
const W_MM = LEFT_MM + PAGE_MM;    // 260 mm
const H_MM = 150;
const ROW_BASE = [25, 61, 97, 133];  // isoelectric line of each row (mm from top)
const ROW_H = 36;
const LIVE_S = 120;            // length of generated live sequence (s) — a multiple of PAGE_S
const LAYOUT = [['I','aVR','V1','V4'],['II','aVL','V2','V5'],['III','aVF','V3','V6']];
const RHY_LEAD = 'II';
const LEADS = ['I','II','III','aVR','aVL','aVF','V1','V2','V3','V4','V5','V6'];

/* =====================================================================
   RANDOM + NOISE — identical to the copy in trainer-common.js (the Rhythm
   Trainer needs them without this engine). Declared as plain functions so
   the 12-Lead Trainer can load both files without a clash.
   ===================================================================== */
function mulberry32(a){return function(){a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
function makeRng(seed){
  const f = mulberry32(seed>>>0);
  return {
    next:f,
    u:(a,b)=>a+(b-a)*f(),
    i:(a,b)=>Math.floor(a+(b-a+1)*f()),
    pick:arr=>arr[Math.floor(f()*arr.length)],
    chance:p=>f()<p
  };
}
function newSeed(){return Math.floor(Math.random()*2147483647)+1;}
// Smooth random signal in [-1,1] with cosine interpolation between nodes
function makeNoise(rng, spacing, t0, t1){
  const n = Math.ceil((t1-t0)/spacing)+3, v = new Float32Array(n);
  for(let i=0;i<n;i++) v[i]=rng.u(-1,1);
  return t=>{
    const x=(t-t0)/spacing; let i=Math.floor(x);
    if(i<0) i=0; if(i>n-2) i=n-2;
    const f=x-i, w=(1-Math.cos(Math.PI*f))/2;
    return v[i]*(1-w)+v[i+1]*w;
  };
}


/* =====================================================================
   CARDIAC VECTOR MODEL
   The heart is modelled as a moving dipole (x = left, y = inferior,
   z = anterior, in mV). Every wave is a sum of Gaussian vector components.
   Limb leads follow Einthoven/Goldberger exactly (I + III = II, etc.);
   precordial leads are projections onto chest-lead vectors with
   proximity gain, plus optional local (non-dipolar) terms for
   regional findings such as Brugada or Wellens.
   ===================================================================== */
const vs=(v,k)=>[v[0]*k,v[1]*k,v[2]*k];
const va=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
const vn=v=>{ const m=Math.hypot(v[0],v[1],v[2])||1; return vs(v,1/m); };
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const PREC = {
  V1:{v:[-0.45,0.05,0.89], g:1.3}, V2:{v:[-0.09,0.05,1.0], g:2.0}, V3:{v:[0.26,0.1,0.96], g:2.1},
  V4:{v:[0.5,0.2,0.84], g:2.0},    V5:{v:[0.85,0.2,0.5], g:1.6},   V6:{v:[1.0,0.2,0.05], g:1.2}
};
function projLead(L, v){
  const I=v[0], II=0.5*v[0]+0.866*v[1], III=II-I;
  switch(L){
    case 'I': return I; case 'II': return II; case 'III': return III;
    case 'aVR': return -(I+II)/2; case 'aVL': return (I-III)/2; case 'aVF': return (II+III)/2;
    default: return PREC[L].g*dot(PREC[L].v, v);
  }
}

class Ecg{
  constructor(rng, t0, t1){
    this.rng=rng; this.t0=t0; this.t1=t1;
    this.g=[]; this.pl=[]; this.loc=[]; this.beats=[]; this.ans={}; this.hl=null;
    this.swap=false; this.caption=''; this.art={}; this.looseEl=null; this.sp=null; this.pExtra=[]; this.noPR=false;
  }
  g3(c,s,v,k){ if(k===0) return; this.g.push({c, s, v:(k==null?v:vs(v,k))}); }
  p3(on,off,r1,r2,v,k){ this.pl.push({on, off, r1, r2, v:(k==null?v:vs(v,k))}); }
  lg(lead,c,s,a){ if(a) this.loc.push({lead, c, s, a}); }
  lp(lead,on,off,r1,r2,a){ if(a) this.loc.push({lead, on, off, r1, r2, a, p:1}); }
  // Pacemaker output spike: a very narrow dipole component, so its height differs from lead to lead
  spike(t,v){ this.g.push({c:Math.round(t*1000)/1000, s:0.0011, v}); }
  // One P-QRS-T complex. tOn = QRS onset.
  beat(tOn, sp, o){
    const odd = (o.i%2===1), qk = (sp.alt && odd) ? sp.alt : 1;
    const pOn = tOn - sp.pr, pc = sp.pace;
    if(pc){ if(pc.a) this.spike(pOn-pc.lat, pc.a); if(pc.v2) this.spike(tOn-pc.vlat-pc.d2, pc.v2); if(pc.v) this.spike(tOn-pc.vlat, pc.v); }
    if(sp.p) for(const c of sp.p) this.g3(pOn+c[0], c[1], c[2]);
    if(sp.prseg) this.p3(pOn+0.085, tOn+0.004, 0.008, 0.004, sp.prseg);
    for(const c of sp.qrs) this.g3(tOn+c[0], c[1], (sp.altV && odd) ? va(c[2], sp.altV) : c[2], qk);
    const J = tOn+sp.qd, QT = sp.qtc*Math.sqrt(o.rr), tEnd = tOn+QT, T = sp.t, pk = tEnd-2.4*T.s;
    if(T.v){ this.g3(pk, T.s, T.v); if(!T.sym) this.g3(pk-1.2*T.s, T.s*1.1, T.v, 0.3); }
    if(T.v2) this.g3(pk+T.d2, T.s2, T.v2);
    if(sp.st){ const s=sp.st; this.p3(J+(s.dj||0), pk+(s.de||0), s.r1||0.008, s.r2||0.035, s.v); }
    if(sp.u) this.g3(tEnd+0.075, 0.042, sp.u);
    if(sp.jw) this.g3(J+0.008, 0.012, sp.jw);
    if(sp.local) sp.local(this, {tOn, J, pk, tEnd, pOn, T, rr:o.rr, i:o.i});
    const b = {t:tOn+0.04, on:tOn, off:J, pOn:sp.p?pOn:null, prOn:(pc&&pc.a)?pOn-pc.lat:(sp.p?pOn:null), spA:(pc&&pc.a)?pOn-pc.lat:null, spV:(pc&&pc.v)?tOn-pc.vlat:null, pk, tEnd, qt:QT, rr:o.rr};
    this.beats.push(b); return b;
  }
}

function render(E, D){
  const n=Math.round(D/DT)+1, X=new Float32Array(n), Y=new Float32Array(n), Z=new Float32Array(n);
  for(const e of E.g){
    const lo=e.c-4*e.s, hi=e.c+4*e.s; if(hi<0||lo>D) continue;
    const i0=Math.max(0,Math.ceil(lo/DT)), i1=Math.min(n-1,Math.floor(hi/DT)), inv=1/(2*e.s*e.s), v=e.v;
    for(let i=i0;i<=i1;i++){ const x=i*DT-e.c, w=Math.exp(-x*x*inv); X[i]+=v[0]*w; Y[i]+=v[1]*w; Z[i]+=v[2]*w; }
  }
  const platW=(e,t)=>1/(1+Math.exp(-(t-e.on)/e.r1))/(1+Math.exp((t-e.off)/e.r2));
  for(const e of E.pl){
    const lo=e.on-7*e.r1, hi=e.off+7*e.r2; if(hi<0||lo>D) continue;
    const i0=Math.max(0,Math.ceil(lo/DT)), i1=Math.min(n-1,Math.floor(hi/DT)), v=e.v;
    for(let i=i0;i<=i1;i++){ const w=platW(e,i*DT); X[i]+=v[0]*w; Y[i]+=v[1]*w; Z[i]+=v[2]*w; }
  }
  const L={};
  L.I=X; const II=new Float32Array(n); for(let i=0;i<n;i++) II[i]=0.5*X[i]+0.866*Y[i]; L.II=II;
  const III=new Float32Array(n), aVR=new Float32Array(n), aVL=new Float32Array(n), aVF=new Float32Array(n);
  for(let i=0;i<n;i++){ III[i]=II[i]-X[i]; aVR[i]=-(X[i]+II[i])/2; aVL[i]=(X[i]-III[i])/2; aVF[i]=(II[i]+III[i])/2; }
  L.III=III; L.aVR=aVR; L.aVL=aVL; L.aVF=aVF;
  for(const k of ['V1','V2','V3','V4','V5','V6']){
    const a=new Float32Array(n), pv=PREC[k].v, g=PREC[k].g;
    for(let i=0;i<n;i++) a[i]=g*(pv[0]*X[i]+pv[1]*Y[i]+pv[2]*Z[i]);
    L[k]=a;
  }
  for(const e of E.loc){
    const a=L[e.lead];
    if(e.p){ const lo=e.on-7*e.r1, hi=e.off+7*e.r2; if(hi<0||lo>D) continue;
      const i0=Math.max(0,Math.ceil(lo/DT)), i1=Math.min(n-1,Math.floor(hi/DT));
      for(let i=i0;i<=i1;i++) a[i]+=e.a*platW(e,i*DT);
    } else { const lo=e.c-4*e.s, hi=e.c+4*e.s; if(hi<0||lo>D) continue;
      const i0=Math.max(0,Math.ceil(lo/DT)), i1=Math.min(n-1,Math.floor(hi/DT)), inv=1/(2*e.s*e.s);
      for(let i=i0;i<=i1;i++){ const x=i*DT-e.c; a[i]+=e.a*Math.exp(-x*x*inv); }
    }
  }
  if(E.swap){ // LA/RA electrodes reversed
    const I=L.I.map(x=>-x), II2=L.III, III2=L.II, aVR2=L.aVL, aVL2=L.aVR;
    L.I=I; L.II=II2; L.III=III2; L.aVR=aVR2; L.aVL=aVL2;
  }
  // Electrode-level artifact: each electrode carries its own noise; leads are re-derived from electrodes,
  // so (for example) a loose LL electrode disturbs II, III and aVF but leaves lead I clean.
  const els=Object.keys(E.art);
  if(els.length){
    const ev={};
    for(const el of els){ const fs=E.art[el], a=new Float32Array(n); for(let i=0;i<n;i++){ const t=i*DT; let s=0; for(const f of fs) s+=f(t); a[i]=s; } ev[el]=a; }
    const Z0=new Float32Array(0), R=ev.RA||null, Lf=ev.LA||null, F=ev.LL||null;
    for(let i=0;i<n;i++){
      const r=R?R[i]:0, l=Lf?Lf[i]:0, f=F?F[i]:0, wct=(r+l+f)/3;
      L.I[i]+=l-r; L.II[i]+=f-r; L.III[i]+=f-l; L.aVR[i]+=r-(l+f)/2; L.aVL[i]+=l-(r+f)/2; L.aVF[i]+=f-(r+l)/2;
      for(const k of ['V1','V2','V3','V4','V5','V6']) L[k][i]+=(ev[k]?ev[k][i]:0)-wct;
    }
  }
  return L;
}

/* =====================================================================
   MORPHOLOGY BUILDING BLOCKS
   ===================================================================== */
// Normal adult QRS/P/T spec. o: overrides (ax range, A amplitude, qd duration, zb posterior bias, sep, term, tA, pa)
function baseSpec(r, o={}){
  const ax = o.axis!=null ? o.axis : r.u(o.ax?o.ax[0]:5, o.ax?o.ax[1]:75);
  const A = o.A || r.u(0.95,1.3), a = ax*Math.PI/180;
  const qd = o.qd || r.u(0.08,0.098), k = qd/0.09;
  const cx=Math.cos(a), cy=Math.sin(a), zb = (o.zb!=null) ? o.zb : r.u(0.6,0.85);
  const m1=[0.8*A*cx, 0.8*A*cy, 0.2*A], m2=[0.6*A*cx, 0.6*A*cy, -zb*A];
  const sep = o.sep || [-0.16*r.u(0.7,1.2), 0.05, 0.22*r.u(0.7,1.2)];
  const term = o.term || vs([-0.12*A,-0.16*A,-0.18*A], r.u(0.5,1.1));
  const pa = (o.pa||1)*r.u(0.8,1.2);
  return {
    ax, A, qd, k, dir:vn([cx,cy,-0.45]),
    pr: o.pr || r.u(0.13,0.18), qtc: o.qtc || r.u(0.38,0.43),
    qrs:[[0.012*k,0.006*k,sep],[0.034*k,0.0095*k,m1],[0.05*k,0.0095*k,m2],[0.07*k,0.008*k,term]],
    p:[[0.03,0.016,vs([0.04,0.10,0.05],pa)],[0.058,0.017,vs([0.08,0.06,-0.02],pa)]],
    t:{v:vs([0.32*r.u(0.85,1.15),0.24*r.u(0.85,1.15),0.17*r.u(0.8,1.2)], (o.tA||1)*r.u(0.85,1.15)), s:r.u(0.036,0.043)}
  };
}
function sinus(E, rate, sp){
  E.sp=sp; const r=E.rng, RR=60/rate; let t=E.t0+r.u(0,RR), i=0;
  while(t<E.t1){ const rr=RR*(1+r.u(-0.015,0.015)); E.beat(t, sp, {rr, i}); t+=rr; i++; }
}
const LAE_P = (r,pa)=>[[0.03,0.016,vs([0.04,0.10,0.05],pa)],[0.078,0.021,vs([0.12,0.08,-0.08],pa)]];
const RAE_P = (r,pa)=>[[0.035,0.0145,vs([0.05,0.24,0.12],pa)],[0.06,0.016,vs([0.07,0.05,-0.02],pa)]];
// ST-elevation infarction: injury vector stv, hyperacute T in the same direction, optional Q waves
function stemi(E, rt, stv, o={}){
  const r=E.rng, sp=baseSpec(r, o.base||{});
  sp.st={v:stv, r1:0.006, r2:0.035};
  sp.t.v=va(sp.t.v, vs(stv, o.tk!=null?o.tk:r.u(0.9,1.4)));
  if(o.mod) o.mod(sp, r);
  sinus(E, rt, sp);
}
// Local T-wave changes in chosen precordial leads: depth (mV) below the baseline, relative to the normal T
function localT(map, depth, o={}){
  return (E,b)=>{ for(const L in map){ const k=map[L], base=projLead(L, b.T.v);
    if(o.biphasic){ E.lg(L, b.pk+0.035, 0.035, -(base*0.55+depth*k)); }
    else { E.lg(L, b.pk-1.2*b.T.s, b.T.s*1.1, -0.3*base); E.lg(L, b.pk, b.T.s*(o.sw||1), -(base+depth*k)); } } };
}

/* =====================================================================
   12-LEAD BANK
   ans: accepted systematic answers for chamber / ST-T / location.
   Rate, axis, PR, QRS and QTc are computed from the generated tracing.
   ===================================================================== */
const N_ANS = {chamb:['none'], stt:['none'], loc:['none']};
/* =====================================================================
   PACED RHYTHMS
   Output spikes are narrow dipole components, so they are big in some leads and nearly absent in others.
   Ventricular pacing from the RV apex produces an LBBB-like wide QRS with a superior axis; biventricular
   pacing activates the LV late-to-early, giving a dominant R in V1 and a negative QRS in lead I.
   ===================================================================== */
function spikeVec(r, mag){ return vs(vn([r.u(0.2,1), r.u(-0.4,1), r.u(-0.6,0.8)]), mag); }
function pacedRun(E, rate, sp, jit){
  E.sp=sp; const r=E.rng, RR=60/rate; let t=E.t0+r.u(0,RR), i=0;
  while(t<E.t1){ const rr=RR*(1+(jit?r.u(-jit,jit):0)); E.beat(t, sp, {rr, i}); t+=rr; i++; }
}
// Wide, LBBB-like paced complex: ax = frontal axis, zd = anterior (+) / posterior (−) direction of the mean vector
function pacedWide(r, ax, zd, qd, A){
  const a=ax*Math.PI/180, k=qd/0.15, dir=[Math.cos(a),Math.sin(a),zd], m=vs(dir,A), un=vn(dir), sp=baseSpec(r,{axis:ax, qtc:r.u(0.46,0.5), qd});
  sp.qd=qd; sp.qrs=[[0.03*k,0.014*k,vs(m,0.25)],[0.066*k,0.021*k,vs(m,0.8)],[0.108*k,0.021*k,vs(m,0.75)]];
  sp.st={v:vs(un,-r.u(0.1,0.15)), r1:0.01, r2:0.04}; sp.t={v:vs(un,-r.u(0.3,0.4)), s:0.05};
  return sp;
}

const RH_LIST = [
/* ---------- NORMAL & TECHNICAL ---------- */
{id:'normal', g:'Normal & Technical', name:'Normal 12-lead EKG', rate:[55,98],
 gen:(E,rt)=>sinus(E,rt,baseSpec(E.rng)),
 ans:N_ANS,
 crit:{axis:'Normal (−30° to +90°)',int:'PR 120–200 ms · QRS < 110 ms · QTc ≤ 450 (men) / 460 (women) ms',p:'Upright in I, II, aVF; inverted in aVR',qrs:'Small septal q in I, aVL, V5–V6; R waves grow V1→V6 with transition at V3–V4',st:'Isoelectric',t:'Upright in I, II, V3–V6; inverted in aVR (V1 may be inverted)',leads:'—',key:'Know normal cold — every abnormal pattern is a departure from it'}},
{id:'erepol', g:'Normal & Technical', name:'Benign early repolarization', rate:[50,85],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{tA:r.u(1.25,1.5)}); sp.st={v:vs([0.28,0.3,0.32],r.u(0.22,0.32)), r1:0.016, r2:0.04};
   const nA=r.u(0.07,0.13); sp.local=(E,b)=>{ for(const [L,k] of [['V2',0.6],['V3',1],['V4',1],['V5',0.8],['V6',0.4]]) E.lg(L,b.J+0.004,0.0075,nA*k); };
   sinus(E,rt,sp); E.caption='J-point notch with concave ST elevation, no reciprocal depression'; },
 ans:{chamb:['none'],stt:['jwave','diffuse'],loc:['none','diffuse']},
 hl:[{leads:['V2','V3','V4','V5'],kind:'up',txt:'J notch / ST↑'}],
 crit:{axis:'Normal',int:'Normal; QTc normal',p:'Normal; no PR depression',qrs:'Notched or slurred J point (“fishhook”), most often V2–V5',st:'Concave (“smiley”) elevation, usually < 2 mm, most prominent V2–V5',t:'Tall, broad, concordant',leads:'V2–V5 (± II, III, aVF)',key:'Young, asymptomatic, stable over time; no reciprocal ST depression (except aVR)'}},
{id:'lareversal', g:'Normal & Technical', name:'Limb lead reversal (LA/RA)', rate:[55,95],
 gen:(E,rt)=>{ sinus(E,rt,baseSpec(E.rng)); E.swap=true; E.caption='Lead I is upside-down: P, QRS and T all negative'; },
 ans:N_ANS,
 hl:[{leads:['I'],kind:'note',txt:'all inverted'},{leads:['aVR'],kind:'note',txt:'upright'}],
 crit:{axis:'Appears rightward or extreme — an artifact of the reversal',int:'Normal',p:'Inverted P wave in lead I; upright P in aVR',qrs:'Lead I globally negative; II ↔ III and aVR ↔ aVL exchanged',st:'Normal',t:'Inverted in lead I',leads:'I, II, III, aVR, aVL (aVF unchanged)',key:'Global negativity in lead I with NORMAL precordial R-wave progression (unlike dextrocardia) — repeat the EKG'}},

/* ---------- CONDUCTION ---------- */
{id:'rbbb', g:'Conduction', name:'Right bundle branch block', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qd:0.08, zb:r.u(0.35,0.5)}), qd=r.u(0.125,0.15);
   sp.qrs.push([qd-0.046,0.023,vs([-0.45,0.05,0.6],r.u(0.8,1.1))]); sp.qd=qd;
   sp.local=localT({V1:1,V2:0.8,V3:0.35}, r.u(0.12,0.22)); sinus(E,rt,sp); E.caption='Terminal R′ in V1 and broad S in I and V6'; },
 ans:{chamb:['none'],stt:['secondary','none'],loc:['none']},
 hl:[{leads:['V1','V2'],kind:'note',txt:'rsR′'},{leads:['I','V6'],kind:'note',txt:'wide S'}],
 crit:{axis:'Usually normal',int:'QRS ≥ 120 ms',p:'Normal',qrs:'rsR′ (“M”) in V1–V2; wide, slurred S wave in I, aVL, V5–V6',st:'Mild depression V1–V3 (secondary)',t:'Inverted V1–V3 (discordant to the R′)',leads:'V1–V2; I, V6',key:'Late rightward–anterior forces: R′ in V1, wide S in the lateral leads'}},
{id:'lbbb', g:'Conduction', name:'Left bundle branch block', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, ax=r.u(-25,40), A=r.u(1.2,1.45), a=ax*Math.PI/180, qd=r.u(0.14,0.17), k=qd/0.15;
   const dir=[Math.cos(a),Math.sin(a),-0.72], m=vs(dir,A), un=vn(dir), sp=baseSpec(r,{axis:ax, qtc:r.u(0.42,0.45)});
   sp.qd=qd; sp.qrs=[[0.022*k,0.012*k,[0.25,0.05,-0.15]],[0.058*k,0.02*k,vs(m,0.75)],[0.105*k,0.02*k,vs(m,0.8)]];
   sp.st={v:vs(un,-r.u(0.1,0.15)), r1:0.01, r2:0.04}; sp.t={v:vs(un,-r.u(0.3,0.4)), s:0.05};
   sinus(E,rt,sp); E.caption='Broad notched R in I/V6 with no septal q; deep QS in V1'; },
 ans:{chamb:['none'],stt:['secondary'],loc:['none']},
 hl:[{leads:['V1','V2'],kind:'note',txt:'deep QS'},{leads:['I','aVL','V6'],kind:'note',txt:'broad R'}],
 crit:{axis:'Normal or left',int:'QRS ≥ 120 ms',p:'Normal',qrs:'Broad, notched/slurred R in I, aVL, V5–V6 with NO septal q; deep QS or rS in V1–V3',st:'Discordant: elevated V1–V3, depressed I, aVL, V5–V6',t:'Discordant to the main QRS deflection',leads:'V1–V3; I, aVL, V5–V6',key:'Appropriate discordance is expected — concordant ST changes suggest infarction (Sgarbossa)'}},
{id:'lafb', g:'Conduction', name:'Left anterior fascicular block', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng; sinus(E,rt,baseSpec(r,{ax:[-75,-50], sep:[-0.06*r.u(0.8,1.2),0.24*r.u(0.8,1.2),0.15], qd:r.u(0.088,0.105)})); E.caption='qR in I/aVL, rS in II/III/aVF, axis beyond −45°'; },
 ans:N_ANS,
 hl:[{leads:['I','aVL'],kind:'note',txt:'qR'},{leads:['II','III','aVF'],kind:'note',txt:'rS'}],
 crit:{axis:'Left axis deviation, −45° to −90°',int:'QRS < 120 ms',p:'Normal',qrs:'qR in I and aVL; rS in II, III, aVF',st:'Normal',t:'Normal',leads:'I, aVL; II, III, aVF',key:'Marked left axis with qR in aVL — the most common cause of LAD'}},
{id:'lpfb', g:'Conduction', name:'Left posterior fascicular block', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng; sinus(E,rt,baseSpec(r,{ax:[108,135], sep:[0.22*r.u(0.8,1.2),-0.24*r.u(0.8,1.2),0.12], qd:r.u(0.088,0.105)})); E.caption='rS in I, qR in III/aVF, axis beyond +100°'; },
 ans:N_ANS,
 hl:[{leads:['I','aVL'],kind:'note',txt:'rS'},{leads:['III','aVF'],kind:'note',txt:'qR'}],
 crit:{axis:'Right axis deviation, +100° to +180°',int:'QRS < 120 ms',p:'Normal',qrs:'rS in I and aVL; qR in III and aVF',st:'Normal',t:'Normal',leads:'I, aVL; III, aVF',key:'Diagnosis of exclusion — rule out RVH, lateral MI, PE, and limb-lead reversal first'}},
{id:'bifasc', g:'Conduction', name:'Bifascicular block (RBBB + LAFB)', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{ax:[-78,-58], sep:[-0.06,0.24,0.15], qd:0.08, A:r.u(1.15,1.4), zb:r.u(0.35,0.5)}), qd=r.u(0.125,0.15);
   sp.qrs.push([qd-0.046,0.023,vs([-0.28,-0.12,0.62],r.u(0.85,1.1))]); sp.qd=qd;
   sp.local=localT({V1:1,V2:0.8,V3:0.35}, r.u(0.12,0.2)); sinus(E,rt,sp); E.caption='RBBB pattern in V1 plus left axis deviation'; },
 ans:{chamb:['none'],stt:['secondary','none'],loc:['none']},
 hl:[{leads:['V1'],kind:'note',txt:'rsR′'},{leads:['II','III','aVF'],kind:'note',txt:'rS (LAD)'}],
 crit:{axis:'Left axis deviation (−45° to −90°)',int:'QRS ≥ 120 ms',p:'Normal',qrs:'RBBB morphology (rsR′ V1, wide S I/V6) plus rS in II, III, aVF',st:'Secondary changes V1–V3',t:'Inverted V1–V3',leads:'V1; II, III, aVF',key:'Two of three fascicles blocked — add a long PR and it becomes “trifascicular”'}},
{id:'wpw', g:'Conduction', name:'Wolff-Parkinson-White pattern', rate:[60,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{pr:r.u(0.085,0.11)}), ca=Math.cos(sp.ax*Math.PI/180), sa=Math.sin(sp.ax*Math.PI/180), pd=vn([0.75*ca+0.2,0.75*sa,0.4]), dA=r.u(0.3,0.42), sh=0.03;
   sp.qrs=[[0.016,0.013,vs(pd,dA*0.5)],[0.034,0.015,vs(pd,dA)],[0.05,0.012,vs(pd,dA*0.6)]].concat(sp.qrs.slice(1).map(c=>[c[0]+sh,c[1],c[2]]));
   sp.qd=0.09*sp.k*0.97+sh; sp.t.v=va(sp.t.v, vs(pd,-r.u(0.15,0.25)));
   sinus(E,rt,sp); E.caption='Short PR with a slurred delta-wave upstroke'; },
 ans:{chamb:['none'],stt:['secondary','none'],loc:['none']},
 hl:[{leads:['II','V4','V5'],kind:'note',txt:'delta wave'}],
 crit:{axis:'Variable (depends on pathway)',int:'PR < 120 ms · QRS ≥ 110–120 ms',p:'Normal',qrs:'Slurred initial upstroke (delta wave) widening the QRS',st:'Secondary, discordant to the delta wave',t:'Often discordant',leads:'Global — best seen where the delta wave is upright',key:'Short PR + delta wave = pre-excitation via an accessory pathway'}},

/* ---------- CHAMBER ENLARGEMENT ---------- */
{id:'lvh', g:'Chamber Enlargement', name:'Left ventricular hypertrophy with strain', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{A:r.u(1.5,1.8), ax:[-10,55], zb:r.u(0.82,0.95), qd:r.u(0.092,0.108)});
   const un=vn([Math.cos(sp.ax*Math.PI/180), Math.sin(sp.ax*Math.PI/180), -0.35]);
   sp.st={v:vs(un,-r.u(0.08,0.12)), r1:0.015, r2:0.05}; sp.t={v:vs(un,-r.u(0.22,0.3)), s:0.05};
   if(r.chance(0.5)) sp.p=LAE_P(r,r.u(0.9,1.1)); sinus(E,rt,sp); E.caption='Very tall voltages with lateral ST depression / asymmetric T inversion'; },
 ans:{chamb:['lvh'],stt:['secondary','depression'],loc:['none','lateral']},
 hl:[{leads:['V1','V2'],kind:'note',txt:'deep S'},{leads:['V5','V6','aVL'],kind:'down',txt:'tall R + strain'}],
 crit:{axis:'Normal or left',int:'QRS may be mildly prolonged (< 120 ms)',p:'Often left atrial enlargement',qrs:'Sokolow-Lyon: S V1 + R V5 or V6 ≥ 35 mm; or R aVL ≥ 11 mm; Cornell: R aVL + S V3 > 28 mm (men) / 20 mm (women)',st:'Downsloping depression in I, aVL, V5–V6 (strain)',t:'Asymmetric inversion in lateral leads',leads:'V1–V2 (deep S); I, aVL, V5–V6 (tall R + strain)',key:'High voltage alone is common in young/thin patients — strain pattern adds specificity'}},
{id:'rvh', g:'Chamber Enlargement', name:'Right ventricular hypertrophy', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{ax:[100,140], zb:-r.u(0.35,0.55), A:r.u(1.1,1.35), qd:r.u(0.085,0.1)});
   sp.local=(E,b)=>{ for(const [L,k] of [['V1',1],['V2',0.9],['V3',0.45]]){ E.lg(L,b.pk,b.T.s,-(projLead(L,b.T.v)+0.2*k)); E.lp(L,b.J,b.pk-0.04,0.01,0.03,-0.07*k); } };
   if(r.chance(0.6)) sp.p=RAE_P(r,r.u(0.9,1.1)); sinus(E,rt,sp); E.caption='Dominant R wave in V1 with right axis deviation'; },
 ans:{chamb:['rvh'],stt:['secondary','twi','depression'],loc:['none','anterior']},
 hl:[{leads:['V1','V2'],kind:'note',txt:'tall R + strain'},{leads:['V5','V6','I'],kind:'note',txt:'deep S'}],
 crit:{axis:'Right axis deviation (> +90°)',int:'Normal',p:'Often right atrial enlargement',qrs:'R > S in V1 (R ≥ 7 mm); deep S in V5–V6; rS in I',st:'Depression V1–V3 (RV strain)',t:'Inverted V1–V3',leads:'V1–V3; I, V5–V6',key:'RAD + dominant R in V1 — consider pulmonary hypertension, chronic lung disease, congenital disease'}},
{id:'lae', g:'Chamber Enlargement', name:'Left atrial enlargement', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r); sp.p=LAE_P(r,r.u(0.95,1.15)); sinus(E,rt,sp); E.caption='Broad notched P in II; deep, wide terminal negative P in V1'; },
 ans:{chamb:['lae'],stt:['none'],loc:['none']},
 hl:[{leads:['II'],kind:'note',txt:'P mitrale'},{leads:['V1'],kind:'note',txt:'neg. terminal P'}],
 crit:{axis:'Normal',int:'P-wave duration ≥ 120 ms',p:'Notched “M-shaped” P in II (P mitrale); terminal negative P in V1 ≥ 1 mm deep and ≥ 40 ms wide',qrs:'Normal',st:'Normal',t:'Normal',leads:'II; V1',key:'Look at the P wave in II and V1 on every EKG'}},
{id:'rae', g:'Chamber Enlargement', name:'Right atrial enlargement', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{ax:[55,85]}); sp.p=RAE_P(r,r.u(1.0,1.2)); sinus(E,rt,sp); E.caption='Tall, peaked P waves in II, III and aVF'; },
 ans:{chamb:['rae'],stt:['none'],loc:['none']},
 hl:[{leads:['II','III','aVF'],kind:'note',txt:'P > 2.5 mm'},{leads:['V1'],kind:'note',txt:'tall initial P'}],
 crit:{axis:'Normal to rightward',int:'P duration normal',p:'P ≥ 2.5 mm tall in II, III, aVF (P pulmonale); initial P in V1 > 1.5 mm',qrs:'Normal',st:'Normal',t:'Normal',leads:'II, III, aVF; V1',key:'Height, not width, defines right atrial enlargement'}},

/* ---------- ISCHEMIA & INFARCTION ---------- */
{id:'antstemi', g:'Ischemia & Infarction', name:'Anterior STEMI (LAD)', rate:[65,110],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.26,0.38); stemi(E,rt,vs([-0.15,-0.6,1],0.5*a),{mod:(sp,r)=>{ if(r.chance(0.5)){ sp.qrs[0][2]=[-0.05,0.02,-0.12]; E.caption='ST elevation V1–V4 with developing Q waves'; } }}); if(!E.caption) E.caption='Convex ST elevation in V1–V4'; },
 ans:{chamb:['none'],stt:['regional'],loc:['anterior']},
 hl:[{leads:['V1','V2','V3','V4'],kind:'up',txt:'ST↑'},{leads:['III','aVF'],kind:'down',txt:'recip.'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Loss of R waves / Q waves V1–V3 may develop',st:'Elevation ≥ 2 mm (men ≥ 40 y: ≥ 2 mm; women ≥ 1.5 mm) in V2–V3, ≥ 1 mm in other contiguous leads',t:'Hyperacute, broad, then inverting',leads:'V1–V4 (septal V1–V2, anterior V3–V4)',key:'Left anterior descending occlusion — activate the cath lab'}},
{id:'antlat', g:'Ischemia & Infarction', name:'Anterolateral STEMI', rate:[65,110],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.26,0.36); stemi(E,rt,vs([0.7,-0.35,0.75],0.5*a)); E.caption='ST elevation across V2–V6, I and aVL'; },
 ans:{chamb:['none'],stt:['regional'],loc:['antlat']},
 hl:[{leads:['V2','V3','V4','V5','V6','I','aVL'],kind:'up',txt:'ST↑'},{leads:['III','aVF'],kind:'down',txt:'recip.'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Q waves may develop',st:'Elevation V2–V6, I, aVL',t:'Hyperacute',leads:'V1–V6, I, aVL; reciprocal III, aVF',key:'Proximal LAD (or left main) — a large territory at risk'}},
{id:'latstemi', g:'Ischemia & Infarction', name:'Lateral STEMI', rate:[60,105],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.14,0.2); stemi(E,rt,vs([0.9,-0.5,-0.05],a),{tk:r.u(0.7,1.0)}); E.caption='ST elevation I, aVL, V5–V6 with reciprocal depression in III'; },
 ans:{chamb:['none'],stt:['regional'],loc:['lateral']},
 hl:[{leads:['I','aVL','V5','V6'],kind:'up',txt:'ST↑'},{leads:['III','aVF','V1'],kind:'down',txt:'recip.'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Q waves may develop in I, aVL',st:'Elevation I, aVL, V5–V6; reciprocal depression III, aVF',t:'Hyperacute',leads:'I, aVL, V5–V6',key:'Circumflex or diagonal — elevation in aVL can be subtle; the reciprocal change in III is often the giveaway'}},
{id:'infstemi', g:'Ischemia & Infarction', name:'Inferior STEMI', rate:[50,100],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.2,0.3); stemi(E,rt,vs([-0.25,1,-0.15],a),{mod:(sp,r)=>{ if(r.chance(0.4)) sp.qrs[0][2]=[0.06,-0.28,0.06]; }}); E.caption='ST elevation II, III, aVF (III > II) with reciprocal depression in aVL'; },
 ans:{chamb:['none'],stt:['regional'],loc:['inferior']},
 hl:[{leads:['II','III','aVF'],kind:'up',txt:'ST↑'},{leads:['I','aVL'],kind:'down',txt:'recip.'}],
 crit:{axis:'Normal',int:'Normal (watch for AV block)',p:'Normal',qrs:'Q waves may develop II, III, aVF',st:'Elevation II, III, aVF; reciprocal depression aVL (± I)',t:'Hyperacute',leads:'II, III, aVF',key:'ST↑ III > II suggests RCA — get right-sided leads (V4R) to look for RV infarction'}},
{id:'infpost', g:'Ischemia & Infarction', name:'Inferoposterior STEMI', rate:[50,100],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.2,0.28); stemi(E,rt,vs([-0.2,1,-0.65],a),{mod:(sp,r)=>{ sp.qrs[2][2][2]*=0.35; sp.qrs[1][2][2]+=0.15; sp.t.v[2]+=0.12; }}); E.caption='Inferior ST elevation plus ST depression V1–V3'; },
 ans:{chamb:['none'],stt:['regional'],loc:['infpost']},
 hl:[{leads:['II','III','aVF'],kind:'up',txt:'ST↑'},{leads:['V1','V2','V3'],kind:'down',txt:'posterior'},{leads:['aVL'],kind:'down',txt:'recip.'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Tall R in V1–V2 (posterior “Q waves” seen in mirror image)',st:'Elevation II, III, aVF; horizontal depression V1–V3',t:'Upright in V1–V3',leads:'II, III, aVF; V1–V3',key:'Anterior ST depression with inferior STEMI = posterior extension — consider posterior leads V7–V9'}},
{id:'poststemi', g:'Ischemia & Infarction', name:'Isolated posterior STEMI', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, a=r.u(0.5,0.66); stemi(E,rt,vs([0.05,0.06,-1],0.5*a),{tk:0,mod:(sp,r)=>{ sp.qrs[2][2][2]*=0.25; sp.qrs[1][2][2]+=0.28; sp.t.v[2]=0.12; sp.st.r1=0.005; sp.st.r2=0.02; sp.st.de=-0.035; }}); E.caption='Horizontal ST depression V1–V3 with tall R and upright T'; },
 ans:{chamb:['none'],stt:['regional','depression'],loc:['posterior']},
 hl:[{leads:['V1','V2','V3'],kind:'down',txt:'ST↓ (mirror)'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'R/S > 1 in V2; tall, broad R in V1–V2',st:'Horizontal depression V1–V3 (mirror image of posterior elevation)',t:'Upright in V1–V3',leads:'V1–V3 (V7–V9 confirm)',key:'“STEMI-equivalent”: flip the precordial leads upside down to see the elevation'}},
{id:'wellens', g:'Ischemia & Infarction', name:'Wellens syndrome', rate:[55,90],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r), typeA=r.chance(0.35), d=r.u(0.3,0.5);
   sp.local=localT({V1:0.35,V2:1,V3:1,V4:0.55}, typeA?d*0.5:d, {biphasic:typeA, sw:1.0});
   sinus(E,rt,sp); E.caption=typeA?'Biphasic T waves in V2–V3 (type A)':'Deep, symmetric T inversion in V2–V3 (type B)'; E.ans.typ=typeA; },
 ans:{chamb:['none'],stt:['twi'],loc:['anterior']},
 hl:[{leads:['V2','V3'],kind:'down',txt:'T wave'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Preserved R waves; no Q waves',st:'Isoelectric or < 1 mm elevation',t:'Type A: biphasic (up then down) V2–V3 · Type B: deep, symmetric inversion V2–V3',leads:'V2–V3 (± V1, V4)',key:'Critical proximal LAD stenosis in a pain-free patient — avoid stress testing; needs angiography'}},
{id:'dewinter', g:'Ischemia & Infarction', name:'de Winter T waves', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r), j=r.u(0.16,0.28), tt=r.u(0.45,0.7);
   sp.st={v:vs([-0.6,-0.45,0],r.u(0.06,0.09)), r1:0.006, r2:0.03, de:-0.06};
   sp.local=(E,b)=>{ for(const [L,k] of [['V1',0.4],['V2',1],['V3',1],['V4',0.9],['V5',0.6],['V6',0.35]]){ E.lp(L,b.J,b.J+0.03,0.004,0.03,-j*k); E.lg(L,b.pk,b.T.s*0.8,tt*k); } };
   sinus(E,rt,sp); E.caption='Upsloping J-point depression into tall, symmetric T waves'; },
 ans:{chamb:['none'],stt:['dewinter'],loc:['anterior']},
 hl:[{leads:['V2','V3','V4','V5'],kind:'down',txt:'J↓ + tall T'},{leads:['aVR'],kind:'up',txt:'ST↑'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Normal',st:'1–3 mm upsloping depression at the J point V1–V6; ~1 mm elevation in aVR',t:'Tall, prominent, symmetric in the precordial leads',leads:'V1–V6; aVR',key:'STEMI-equivalent of acute LAD occlusion — does not evolve into classic ST elevation'}},
{id:'avrisch', g:'Ischemia & Infarction', name:'Diffuse ischemia with ST elevation in aVR', rate:[85,120],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{tA:0.7}); sp.st={v:vs([-0.75,-0.6,-0.1],r.u(0.16,0.22)), r1:0.008, r2:0.025, de:-0.04}; sinus(E,rt,sp); E.caption='Widespread ST depression with ST elevation in aVR (and V1)'; },
 ans:{chamb:['none'],stt:['depression'],loc:['avr','diffuse']},
 hl:[{leads:['aVR','V1'],kind:'up',txt:'ST↑'},{leads:['I','II','V4','V5','V6'],kind:'down',txt:'ST↓'}],
 crit:{axis:'Normal',int:'Normal',p:'Normal',qrs:'Normal',st:'Depression ≥ 1 mm in ≥ 6 leads (maximal V4–V6, I, II) with elevation in aVR ± V1',t:'Often flattened',leads:'aVR (↑); I, II, V4–V6 (↓)',key:'Subendocardial ischemia — consider left main / three-vessel disease (or severe demand ischemia)'}},
{id:'oldinf', g:'Ischemia & Infarction', name:'Old inferior MI (pathologic Q waves)', rate:[55,90],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{ax:[-25,25]}); sp.qrs[0]=[0.019*sp.k,0.0105*sp.k,[0.06,-0.42*r.u(0.85,1.15),0.04]]; sp.t.v=[0.33,-0.1*r.u(0.8,1.4),0.2]; sinus(E,rt,sp); E.caption='Wide Q waves in II, III and aVF with inverted T waves'; },
 ans:{chamb:['none'],stt:['twi','none'],loc:['inferior']},
 hl:[{leads:['II','III','aVF'],kind:'note',txt:'Q waves'}],
 crit:{axis:'Normal to leftward',int:'Normal',p:'Normal',qrs:'Pathologic Q ≥ 40 ms or > 25% of the R-wave height in II, III, aVF',st:'Isoelectric',t:'Often inverted in II, III, aVF',leads:'II, III, aVF',key:'Q waves without ST elevation = prior (completed) infarction'}},

/* ---------- ELECTROLYTES & DRUGS ---------- */
{id:'hyperk', g:'Electrolytes & Drugs', name:'Hyperkalemia', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qd:r.u(0.1,0.118), pa:0.45, pr:r.u(0.18,0.22)}); sp.t={v:vs(vn(sp.t.v),r.u(0.9,1.2)), s:r.u(0.026,0.031), sym:true}; sinus(E,rt,sp); E.caption='Tall, narrow, symmetric “tented” T waves; flattened P waves'; },
 ans:{chamb:['none'],stt:['peaked'],loc:['none','diffuse']},
 hl:[{leads:['V2','V3','V4','II'],kind:'note',txt:'peaked T'}],
 crit:{axis:'Normal',int:'PR may lengthen; QRS widens as K⁺ rises',p:'Flattened, then lost',qrs:'Progressive widening; sine-wave pattern pre-arrest',st:'Normal early',t:'Tall, narrow-based, symmetric, “tented” — most obvious V2–V4',leads:'Precordial and inferior',key:'Peaked T → P flattening → QRS widening → sine wave: treat with calcium first'}},
{id:'hypok', g:'Electrolytes & Drugs', name:'Hypokalemia', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qtc:r.u(0.42,0.45)}), td=vn(sp.t.v); sp.t.v=vs(td,r.u(0.1,0.16)); sp.st={v:vs(td,-r.u(0.04,0.06)), r1:0.01, r2:0.04}; sp.u=vs(td,r.u(0.16,0.22)); sinus(E,rt,sp); E.caption='Flat T waves followed by prominent U waves'; },
 ans:{chamb:['none'],stt:['flatU','depression'],loc:['none','diffuse']},
 hl:[{leads:['V2','V3','V4'],kind:'note',txt:'U waves'}],
 crit:{axis:'Normal',int:'Apparent QT (really QU) prolonged',p:'May increase in amplitude',qrs:'Normal',st:'Mild depression',t:'Flattened, may merge with the U wave',leads:'Best in V2–V3',key:'Prominent U wave (≥ T-wave height) — check Mg²⁺ too; risk of torsades'}},
{id:'hyperca', g:'Electrolytes & Drugs', name:'Hypercalcemia', rate:[60,95],
 gen:(E,rt)=>{ const r=E.rng; sinus(E,rt,baseSpec(r,{qtc:r.u(0.3,0.33)})); E.caption='Very short ST segment — T wave arises right after the QRS'; },
 ans:{chamb:['none'],stt:['none'],loc:['none']},
 hl:[{leads:['II','V2','V3'],kind:'note',txt:'short ST/QT'}],
 crit:{axis:'Normal',int:'QTc short (< 360 ms)',p:'Normal',qrs:'Normal (Osborn waves if severe)',st:'Shortened or absent',t:'Begins immediately after the QRS',leads:'Global',key:'Short QT from a short ST segment — think malignancy, hyperparathyroidism'}},
{id:'hypoca', g:'Electrolytes & Drugs', name:'Hypocalcemia', rate:[60,95],
 gen:(E,rt)=>{ const r=E.rng; sinus(E,rt,baseSpec(r,{qtc:r.u(0.49,0.54)})); E.caption='Long, flat ST segment with a normal-shaped T wave'; },
 ans:{chamb:['none'],stt:['none'],loc:['none']},
 hl:[{leads:['II','V2','V3'],kind:'note',txt:'long ST/QT'}],
 crit:{axis:'Normal',int:'QTc prolonged',p:'Normal',qrs:'Normal',st:'Lengthened (the QT is long because the ST is long)',t:'Normal width and shape',leads:'Global',key:'Long QT with a normal T wave = lengthened ST segment'}},
{id:'lqt', g:'Electrolytes & Drugs', name:'Prolonged QT interval', rate:[50,85],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qtc:r.u(0.51,0.58)}); sp.t.s=r.u(0.058,0.07); if(r.chance(0.4)){ sp.t.v2=vs(sp.t.v,0.5); sp.t.d2=0.07; sp.t.s2=0.04; } sinus(E,rt,sp); E.caption='Long QT with a broad (sometimes notched) T wave'; },
 ans:{chamb:['none'],stt:['none'],loc:['none']},
 hl:[{leads:['II','V3','V5'],kind:'note',txt:'QTc > 500'}],
 crit:{axis:'Normal',int:'QTc > 470 (men) / 480 (women) ms; > 500 ms high risk',p:'Normal',qrs:'Normal',st:'Normal',t:'Broad, may be notched or bifid',leads:'Measure in II or V5 (longest QT)',key:'Drugs (antiarrhythmics, macrolides, antipsychotics, ondansetron), electrolytes, congenital — risk of torsades'}},
{id:'digoxin', g:'Electrolytes & Drugs', name:'Digoxin effect', rate:[55,85],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qtc:r.u(0.33,0.355), pr:r.u(0.18,0.23), tA:0.3}); sp.st={v:vs(vn([0.6,0.5,0.05]),-r.u(0.12,0.16)), r1:0.012, r2:0.06, de:0.03}; sinus(E,rt,sp); E.caption='Scooped (“Salvador Dalí”) ST depression; short QT'; },
 ans:{chamb:['none'],stt:['scooped','depression'],loc:['none','lateral','diffuse']},
 hl:[{leads:['II','V4','V5','V6'],kind:'down',txt:'scooped ST'}],
 crit:{axis:'Normal',int:'Short QT; PR may lengthen',p:'Normal',qrs:'Normal',st:'Sagging, “reverse tick” depression — best seen in leads with tall R waves',t:'Flattened, low or inverted',leads:'Lateral and inferior',key:'Digoxin EFFECT (therapeutic) — not toxicity, which causes arrhythmias'}},
{id:'tca', g:'Electrolytes & Drugs', name:'Sodium-channel blockade (TCA toxicity)', rate:[110,140],
 gen:(E,rt)=>{ const r=E.rng, qd=r.u(0.12,0.145), sp=baseSpec(r,{qd, qtc:r.u(0.46,0.5)}); sp.qrs.push([qd*0.8,0.016*qd/0.13,vs([-0.6,-0.45,0.12],sp.A*r.u(0.6,0.8))]); sp.t.v=vs(sp.t.v,0.7); sinus(E,rt,sp); E.caption='Sinus tachycardia, wide QRS, terminal R in aVR'; },
 ans:{chamb:['none'],stt:['secondary','none'],loc:['none']},
 hl:[{leads:['aVR'],kind:'note',txt:'R > 3 mm'},{leads:['I'],kind:'note',txt:'terminal S'}],
 crit:{axis:'Terminal 40 ms deviated rightward',int:'QRS > 100 ms (seizure risk) / > 160 ms (arrhythmia risk); QTc prolonged',p:'Normal',qrs:'Wide, with tall terminal R in aVR (> 3 mm) and deep S in I/aVL',st:'Secondary',t:'Variable',leads:'aVR; I, aVL',key:'Tachycardia + wide QRS + terminal R in aVR — give sodium bicarbonate'}},

/* ---------- OTHER ---------- */
{id:'pericarditis', g:'Other', name:'Acute pericarditis', rate:[90,115],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r); sp.st={v:vs([0.45,0.6,0.25],r.u(0.2,0.28)), r1:0.022, r2:0.045}; sp.prseg=vs([-0.3,-0.5,-0.12],r.u(0.15,0.22)); sinus(E,rt,sp); E.caption='Diffuse concave ST elevation with PR depression (PR elevation in aVR)'; },
 ans:{chamb:['none'],stt:['diffuse'],loc:['diffuse']},
 hl:[{leads:['I','II','aVF','V2','V3','V4','V5','V6'],kind:'up',txt:'ST↑'},{leads:['aVR'],kind:'down',txt:'ST↓ PR↑'}],
 crit:{axis:'Normal',int:'Often sinus tachycardia',p:'PR-segment depression (PR elevation in aVR)',qrs:'Normal',st:'Diffuse, concave elevation not confined to one territory; depression only in aVR (± V1)',t:'Upright early; inverts later (stage III)',leads:'Most leads; reciprocal aVR',key:'No reciprocal ST depression (other than aVR/V1) and PR depression distinguish it from STEMI'}},
{id:'effusion', g:'Other', name:'Pericardial effusion (low voltage + electrical alternans)', rate:[100,125],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{A:r.u(0.3,0.4), pa:0.6, tA:0.45}); sp.alt=r.u(0.6,0.75); sp.altV=vs([0.05,0.06,0.1],r.u(0.6,1)); sinus(E,rt,sp); E.caption='Small complexes whose height alternates beat to beat'; },
 ans:{chamb:['none'],stt:['none'],loc:['none']},
 hl:[{leads:['I','II','III','aVR','aVL','aVF'],kind:'note',txt:'< 5 mm'},{leads:['V2','V3'],kind:'note',txt:'alternans'}],
 crit:{axis:'Normal',int:'Sinus tachycardia',p:'Normal (low amplitude)',qrs:'Low voltage: < 5 mm in all limb leads and/or < 10 mm in all precordial leads; amplitude alternates beat to beat',st:'Normal (may coexist with pericarditis)',t:'Low amplitude',leads:'Global',key:'Tachycardia + low voltage + electrical alternans = tamponade until proven otherwise'}},
{id:'pe', g:'Other', name:'Acute pulmonary embolism (RV strain)', rate:[105,130],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{ax:[70,100], sep:[0.22,-0.28,0.1]}); sp.qrs[3]=[0.07*sp.k,0.009*sp.k,vs([-0.5,0.08,0.3],sp.A*r.u(0.5,0.7))]; sp.t.v=[0.3,-0.06,-0.12];
   sp.local=localT({V1:0.8,V2:1,V3:0.8,V4:0.4}, r.u(0.12,0.2)); if(r.chance(0.4)){ sp.p=RAE_P(r,1); E.ans.chamb=['rae','none']; } sinus(E,rt,sp); E.caption='Tachycardia, S1Q3T3, and T inversion V1–V4'; },
 ans:{chamb:['none'],stt:['twi'],loc:['none','anterior']},
 hl:[{leads:['I'],kind:'note',txt:'S1'},{leads:['III'],kind:'note',txt:'Q3 T3'},{leads:['V1','V2','V3'],kind:'down',txt:'T inv.'}],
 crit:{axis:'Rightward shift',int:'Sinus tachycardia (most common finding)',p:'May show right atrial enlargement',qrs:'S in I, Q in III (S1Q3T3); incomplete/complete RBBB possible',st:'Usually normal',t:'Inverted in III and V1–V4 (RV strain)',leads:'I, III; V1–V4',key:'S1Q3T3 is specific but insensitive — tachycardia and RV strain are more common'}},
{id:'hypothermia', g:'Other', name:'Hypothermia (Osborn waves)', rate:[38,55],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qtc:r.u(0.47,0.52), qd:r.u(0.095,0.11)}); sp.jw=vs(vn([0.55,0.6,0.25]),r.u(0.3,0.45)); sinus(E,rt,sp); E.caption='Positive hump at the J point (Osborn wave), bradycardia, long QT'; },
 ans:{chamb:['none'],stt:['jwave'],loc:['none','diffuse']},
 hl:[{leads:['II','aVF','V3','V4','V5'],kind:'note',txt:'Osborn wave'}],
 crit:{axis:'Normal',int:'Sinus bradycardia; prolonged PR, QRS and QT',p:'Normal',qrs:'Osborn (J) wave — positive deflection at the J point, larger as temperature falls',st:'J-point elevation',t:'May invert',leads:'Inferior and lateral precordial',key:'Bradycardia + Osborn waves (± shivering artifact) — rewarm; risk of VF'}},
{id:'brugada', g:'Other', name:'Brugada pattern (type 1)', rate:[60,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r), a=r.u(0.25,0.38);
   sp.local=(E,b)=>{ for(const [L,k] of [['V1',1],['V2',0.85],['V3',0.22]]){ E.lg(L,b.J-0.006,0.008,0.12*k); E.lp(L,b.J-0.004,b.J+0.085,0.004,0.045,a*k); E.lg(L,b.pk+0.01,b.T.s*1.05,-(projLead(L,b.T.v)+0.16*k)); } };
   sinus(E,rt,sp); E.caption='Coved ST elevation ≥ 2 mm in V1–V2 descending into an inverted T'; },
 ans:{chamb:['none'],stt:['coved'],loc:['none','anterior']},
 hl:[{leads:['V1','V2'],kind:'up',txt:'coved ST↑'}],
 crit:{axis:'Normal',int:'Normal (PR may be long)',p:'Normal',qrs:'RBBB-like terminal positivity in V1–V2',st:'Coved elevation ≥ 2 mm at the J point in V1–V2',t:'Inverted in V1–V2',leads:'V1–V2',key:'Sodium-channelopathy with sudden-death risk — ask about syncope and family history'}},

/* ---------- PACED ---------- */
{id:'apace', g:'Paced', name:'Atrial paced rhythm', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{pr:r.u(0.14,0.17)}); sp.pace={a:spikeVec(r,r.u(0.22,0.4)), lat:r.u(0.012,0.02)}; pacedRun(E,rt,sp); E.caption='Small atrial spike before every P wave; the QRS and T wave are normal'; },
 ans:N_ANS,
 hl:[{leads:['II','V1'],kind:'note',txt:'A spike → P'}],
 crit:{axis:'Normal (follows the patient’s native conduction)',int:'Spike-to-QRS 120–200 ms · QRS < 110 ms · QTc normal',p:'Atrial pacing spike immediately before each P wave',qrs:'Narrow and normal — the ventricles are activated through the normal conduction system',st:'Isoelectric',t:'Normal',leads:'Spike is most visible in II and V1',key:'Atrial spikes can be tiny — look for a small vertical line before the P wave, best seen in II and V1'}},
{id:'vpace', g:'Paced', name:'Ventricular paced rhythm (RV apical pacing)', rate:[55,85],
 gen:(E,rt)=>{ const r=E.rng, sp=pacedWide(r, r.u(-85,-45), -0.72, r.u(0.15,0.19), r.u(1.0,1.25)); sp.p=null; sp.pace={v:spikeVec(r,r.u(0.35,0.6)), vlat:0.004};
   E.noPR=true; E.ans.pr=['na'];
   if(r.chance(0.5)){ const pp=baseSpec(r).p, ar=r.u(rt+10,Math.min(105,rt+30)), PP=60/ar; for(let t=E.t0+r.u(0,PP); t<E.t1; t+=PP){ for(const c of pp) E.g3(t+c[0], c[1], c[2]); E.pExtra.push(t); } E.caption='Ventricular spike before every wide QRS; P waves march through independently'; }
   else E.caption='Ventricular spike before every wide QRS; no atrial activity or atrial spike';
   pacedRun(E,rt,sp); },
 ans:{chamb:['none'],stt:['secondary'],loc:['none']},
 hl:[{leads:['V1','V2','V3'],kind:'note',txt:'spike → QS'},{leads:['II','III','aVF'],kind:'down',txt:'neg. QRS'},{leads:['I','aVL'],kind:'note',txt:'R wave'}],
 crit:{axis:'Left superior (≈ −45° to −90°)',int:'No PR measured when only the ventricle is paced · QRS ≥ 120 ms (typically 160–200) · QTc overestimated',p:'None related to the QRS — absent, fibrillatory, or independent sinus P waves',qrs:'LBBB-like: deep QS or rS in V1–V3, upright in I and aVL, negative in II, III, aVF',st:'Secondary — discordant to the QRS',t:'Discordant to the QRS',leads:'Spike before every QRS; V1–V3; II, III, aVF',key:'Spike + LBBB morphology + superior axis = pacing from the RV apex. Use the modified Sgarbossa criteria to look for infarction'}},
{id:'avpace', g:'Paced', name:'AV sequential (dual-chamber) paced rhythm', rate:[55,95],
 gen:(E,rt)=>{ const r=E.rng, sp=pacedWide(r, r.u(-85,-45), -0.72, r.u(0.15,0.19), r.u(1.0,1.25)); sp.pr=r.u(0.13,0.165); sp.pace={a:spikeVec(r,r.u(0.22,0.4)), v:spikeVec(r,r.u(0.35,0.6)), lat:r.u(0.012,0.02), vlat:0.004}; pacedRun(E,rt,sp); E.caption='Atrial spike → P wave → ventricular spike → wide QRS'; },
 ans:{chamb:['none'],stt:['secondary'],loc:['none']},
 hl:[{leads:['II'],kind:'note',txt:'A + V spikes'},{leads:['V1','V2','V3'],kind:'note',txt:'LBBB-like'}],
 crit:{axis:'Left superior (≈ −45° to −90°)',int:'Atrial spike to QRS (programmed AV delay) 120–200 ms · QRS ≥ 120 ms',p:'Atrial spike before each P wave',qrs:'Wide LBBB-like complex with a ventricular spike ahead of it',st:'Secondary — discordant to the QRS',t:'Discordant to the QRS',leads:'Both spikes best seen in II and V1',key:'Two spikes per beat — atrial spike, P wave, ventricular spike, wide QRS'}},
{id:'ptrack', g:'Paced', name:'Atrial-sensed, ventricular-paced rhythm (P-tracking)', rate:[60,105],
 gen:(E,rt)=>{ const r=E.rng, sp=pacedWide(r, r.u(-85,-45), -0.72, r.u(0.15,0.19), r.u(1.0,1.25)); sp.pr=r.u(0.13,0.19); sp.pace={v:spikeVec(r,r.u(0.35,0.6)), vlat:0.004}; pacedRun(E,rt,sp,0.01); E.caption='Normal sinus P wave, then a ventricular spike after a fixed delay and a wide QRS'; },
 ans:{chamb:['none'],stt:['secondary'],loc:['none']},
 hl:[{leads:['II'],kind:'note',txt:'P → V spike'},{leads:['V1','V2','V3'],kind:'note',txt:'LBBB-like'}],
 crit:{axis:'Left superior (≈ −45° to −90°)',int:'P wave to ventricular spike (programmed AV delay) 120–200 ms · QRS ≥ 120 ms',p:'Normal sinus P wave before every spike; no atrial spike',qrs:'Wide LBBB-like complex with a ventricular spike ahead of it',st:'Secondary — discordant to the QRS',t:'Discordant to the QRS',leads:'Spike best seen in II and V1',key:'A native P wave drives the ventricular spike — the pacemaker tracks the sinus rate (rate varies with the sinus node)'}},
{id:'bivpace', g:'Paced', name:'Biventricular (CRT) paced rhythm', rate:[60,100],
 gen:(E,rt)=>{ const r=E.rng, sp=pacedWide(r, r.u(110,160), 0.55, r.u(0.125,0.15), r.u(0.95,1.2)); sp.pr=r.u(0.12,0.17);
   sp.pace={v:spikeVec(r,r.u(0.35,0.6)), vlat:0.004}; if(r.chance(0.65)) { sp.pace.v2=spikeVec(r,r.u(0.3,0.5)); sp.pace.d2=r.u(0.015,0.04); }
   pacedRun(E,rt,sp,0.01); E.caption='Spike(s) before a QRS with a dominant R in V1 and a negative QRS in lead I'; },
 ans:{chamb:['none'],stt:['secondary'],loc:['none']},
 hl:[{leads:['V1'],kind:'note',txt:'dominant R'},{leads:['I'],kind:'note',txt:'neg. QRS'},{leads:['V6'],kind:'note',txt:'S wave'}],
 crit:{axis:'Right or extreme (≈ +110° to +160°, “northwest” possible)',int:'QRS ≥ 120 ms but narrower than with RV pacing alone (≈ 120–150) · programmed AV delay 120–200 ms',p:'Usually sinus P waves tracked by the device',qrs:'RBBB-like: dominant R in V1, negative QRS in I, S wave in V6; one or two closely spaced spikes',st:'Secondary — discordant to the QRS',t:'Discordant to the QRS',leads:'V1 (R wave), I (negative); spikes in II and V1',key:'Dominant R in V1 with a negative lead I after a spike — biventricular pacing (CRT) in heart failure; a change to LBBB-like morphology suggests loss of LV capture'}}
];
const RH = {}; RH_LIST.forEach(r=>{ RH[r.id]=r; r.dx=r.id; });
const DX_NAMES = {}; RH_LIST.forEach(r=>{ DX_NAMES[r.dx]=r.name; });

/* =====================================================================
   ARTIFACT — modelled at the electrode, then re-derived into each lead
   ===================================================================== */
const ELS=['RA','LA','LL','V1','V2','V3','V4','V5','V6'], LIMB_ELS=['RA','LA','LL'];
const EL_NAMES={RA:'right arm (RA)',LA:'left arm (LA)',LL:'left leg (LL)',V1:'V1',V2:'V2',V3:'V3',V4:'V4',V5:'V5',V6:'V6'};
function applyArtifact(E, type, sev, rng){
  if(!type || type==='none') return;
  const m={mild:0.5,moderate:1,severe:1.7}[sev]||1, a=E.t0, b=E.t1;
  const add=(el,f)=>{ (E.art[el]=E.art[el]||[]).push(f); };
  const tremor=k=>{ const env=makeNoise(rng,0.6,a,b);
    for(const el of ELS){ const limb=LIMB_ELS.includes(el), amp=(limb?0.055:0.03)*k*m*rng.u(0.6,1.3), n=makeNoise(rng,0.007,a,b);
      add(el,t=>amp*n(t)*(0.45+0.55*Math.max(0,env(t)+0.4))); } };
  const ac=k=>{ const ph=rng.u(0,6.28);
    for(const el of ELS){ const amp=0.035*k*m*rng.u(0.15,1.2), dp=rng.u(-0.25,0.25); add(el,t=>amp*Math.sin(2*Math.PI*60*t+ph+dp)); } };
  const wander=k=>{ const f=rng.u(0.18,0.33), ph=rng.u(0,6.28);
    for(const el of ELS){ const limb=LIMB_ELS.includes(el), amp=(limb?0.09:0.24)*k*m*rng.u(0.5,1.2), p=ph+rng.u(-0.8,0.8), n=makeNoise(rng,1.6,a,b);
      add(el,t=>amp*(0.75*Math.sin(2*Math.PI*f*t+p)+0.45*n(t))); } };
  const loose=k=>{
    const el=rng.pick(['RA','LA','LL','RA','LA','LL','V1','V2','V3','V4','V5','V6']); E.looseEl=el;
    const list=[{s:rng.u(0.3,2.2),d:rng.u(0.4,1.1),off:rng.u(-0.45,0.45)}];
    for(let t=3+rng.u(0,2); t<b; t+=rng.u(1.8,4.5)) list.push({s:t,d:rng.u(0.3,1.1),off:rng.u(-0.45,0.45)});
    const n=makeNoise(rng,0.03,a,b), n2=makeNoise(rng,0.012,a,b), n3=makeNoise(rng,0.004,a,b);
    add(el,t=>{ let lo=0,hi=list.length-1; while(lo<hi){ const mid=(lo+hi+1)>>1; if(list[mid].s<=t) lo=mid; else hi=mid-1; }
      const B=list[lo], base=0.025*k*m*n3(t); if(t<B.s||t>B.s+B.d) return base;
      const env=Math.sin(Math.PI*(t-B.s)/B.d); return base+1.1*k*m*env*(0.7*n(t)+0.3*n2(t)+B.off); });
  };
  if(type==='tremor') tremor(1); else if(type==='ac') ac(1); else if(type==='wander') wander(1); else if(type==='loose') loose(1);
  else if(type==='mixed'){ tremor(0.7); wander(0.7); }
}

/* =====================================================================
   BUILD + ANSWER KEY
   ===================================================================== */
function buildEcg(id, seed, rate, art, live){
  const R=RH[id], rng=makeRng(seed), D=live?LIVE_S:PAGE_S;
  const E=new Ecg(rng, -3, D+1.5);
  const rt = rate!=null ? rate : Math.round(rng.u(R.rate[0],R.rate[1]));
  E.rate=rt; R.gen(E, rt);
  if(art && art.type && art.type!=='none') applyArtifact(E, art.type, art.sev, makeRng((seed*7919+13)>>>0));
  E.beats.sort((x,y)=>x.t-y.t);
  E.L=render(E, D); E.D=D; E.id=id; E.hl = E.hl || R.hl || [];
  return E;
}
const RATE_BANDS = [
  {k:'lt60', label:'Less than 60/min', lo:0, hi:59},
  {k:'n', label:'60–100/min', lo:60, hi:100},
  {k:'t1', label:'101–150/min', lo:101, hi:150},
  {k:'t2', label:'More than 150/min', lo:151, hi:9999}
];
function axisOf(E){
  const bs=E.beats.filter(b=>b.on>1.5&&b.off<8.5); const b=bs[Math.floor(bs.length/2)]||E.beats[0];
  let I=0, F=0; const i0=Math.round(b.on/DT)-10, i1=Math.round(b.off/DT)+10;
  for(let i=Math.max(0,i0);i<=Math.min(E.L.I.length-1,i1);i++){ I+=E.L.I[i]; F+=E.L.aVF[i]; }
  return Math.round(Math.atan2(F, I)*180/Math.PI);
}
function axisCats(d){
  const s=new Set(), m=8, inR=(lo,hi)=>d>=lo-m&&d<=hi+m;
  if(inR(-30,90)) s.add('normal'); if(inR(-90,-30)) s.add('lad'); if(inR(90,180)) s.add('rad'); if(inR(-180,-90)||d>=180-m) s.add('extreme');
  if(d<=-180+m) s.add('rad');
  return [...s];
}
function band(v, cuts){ // cuts: [[key,lo,hi],...] with 5% tolerance at the edges
  const s=new Set(); for(const c of cuts) if(v>=c[1]-c[3] && v<=c[2]+c[3]) s.add(c[0]); return [...s];
}
function computeTruth(E){
  const R=RH[E.id], bs=E.beats.filter(b=>b.t>=0&&b.t<=PAGE_S), sp=E.sp;
  let sum=0; for(let i=1;i<bs.length;i++) sum+=bs[i].t-bs[i-1].t;
  const vals=[60/(sum/(bs.length-1)), bs.length*6, E.rate], rate=new Set();
  for(const v of vals) for(const b of RATE_BANDS) if(v>=b.lo-4 && v<=b.hi+4) rate.add(b.k);
  const ax=axisOf(E), pr=(sp.pr+((sp.pace&&sp.pace.a)?sp.pace.lat:0))*1000, qrs=sp.qd*1000, qtc=sp.qtc*1000;
  const a=Object.assign({}, R.ans, E.ans);
  return {rate:[...rate], axis:axisCats(ax), pr:a.pr||band(pr,[['short',0,119,5],['normal',120,200,5],['long',201,999,5]]),
    qrs:band(qrs,[['normal',0,109,4],['ivcd',110,119,4],['wide',120,999,4]]), qtc:band(qtc,[['short',0,359,10],['normal',360,460,10],['long',461,999,10]]),
    chamb:a.chamb, stt:a.stt, loc:a.loc,
    m:{rate:Math.round(60/(sum/(bs.length-1))), axis:ax, pr:E.noPR?null:Math.round(pr/10)*10, qrs:Math.round(qrs/10)*10, qt:Math.round(sp.qtc*Math.sqrt(60/E.rate)*100)*10, qtc:Math.round(qtc/10)*10}};
}
