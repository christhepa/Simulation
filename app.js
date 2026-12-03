/* =========================================================================
   12-LEAD EKG ENGINE (built into app.js — no separate file to load)
   -------------------------------------------------------------------------
   The cardiac-vector model, morphology bank and artifact code below are
   copied verbatim from 12-Lead-Trainer.html (the section between
   "CONSTANTS" and "12-LEAD VIEW"). If you improve a pattern there, copy the
   same section into this block of app.js so both tools stay in step.

   Added for EMR-Sim:
     • a few extra patterns the EMR cases need (1st-degree AV block,
       Wenckebach, sinus brady/tachy, anterior T inversion, etc.)
     • a static renderer that draws a printed-style 12-lead (3 x 4 + lead II
       rhythm strip, 25 mm/s, 10 mm/mV) to an image
     • a tiny API on window.EKGEngine used by the EMR code further down

   A tracing is fully described by {pattern, rate, seed}: the same three
   values always redraw the same EKG, so nothing but those numbers is ever
   saved in the browser.
   ========================================================================= */
(function(){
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
   RANDOM + NOISE
   ===================================================================== */
function mulberry32(a){return function(){a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
function makeRng(seed){
  const f = mulberry32(seed>>>0);
  return { next:f, u:(a,b)=>a+(b-a)*f(), i:(a,b)=>Math.floor(a+(b-a+1)*f()), pick:arr=>arr[Math.floor(f()*arr.length)], chance:p=>f()<p };
}
function newSeed(){return Math.floor(Math.random()*2147483647)+1;}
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
    this.swap=false; this.caption=''; this.art={}; this.looseEl=null; this.sp=null;
  }
  g3(c,s,v,k){ if(k===0) return; this.g.push({c, s, v:(k==null?v:vs(v,k))}); }
  p3(on,off,r1,r2,v,k){ this.pl.push({on, off, r1, r2, v:(k==null?v:vs(v,k))}); }
  lg(lead,c,s,a){ if(a) this.loc.push({lead, c, s, a}); }
  lp(lead,on,off,r1,r2,a){ if(a) this.loc.push({lead, on, off, r1, r2, a, p:1}); }
  // One P-QRS-T complex. tOn = QRS onset.
  beat(tOn, sp, o){
    const odd = (o.i%2===1), qk = (sp.alt && odd) ? sp.alt : 1;
    const pOn = tOn - sp.pr;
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
    const b = {t:tOn+0.04, on:tOn, off:J, pOn:sp.p?pOn:null, pk, tEnd, qt:QT, rr:o.rr};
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
 crit:{axis:'Normal',int:'Normal (PR may be long)',p:'Normal',qrs:'RBBB-like terminal positivity in V1–V2',st:'Coved elevation ≥ 2 mm at the J point in V1–V2',t:'Inverted in V1–V2',leads:'V1–V2',key:'Sodium-channelopathy with sudden-death risk — ask about syncope and family history'}}
];
const RH = {}; RH_LIST.forEach(r=>{ RH[r.id]=r; r.dx=r.id; });
const DX_NAMES = {}; RH_LIST.forEach(r=>{ DX_NAMES[r.dx]=r.name; });
const GROUPS = ['Normal & Technical','Conduction','Chamber Enlargement','Ischemia & Infarction','Electrolytes & Drugs','Other'];

// Look-alike patterns used as quick-quiz distractors
const CONFUSE = {
  normal:['erepol','lafb','lareversal','hyperca'], erepol:['pericarditis','antstemi','normal','hyperk'], lareversal:['lpfb','normal','rvh','pe'],
  rbbb:['bifasc','brugada','rvh','wpw'], lbbb:['lvh','wpw','tca','antstemi'], lafb:['normal','bifasc','lpfb','oldinf'], lpfb:['rvh','pe','lareversal','lafb'],
  bifasc:['rbbb','lafb','lbbb','rvh'], wpw:['lbbb','rbbb','lvh','tca'],
  lvh:['lbbb','antstemi','lae','digoxin'], rvh:['rbbb','pe','lpfb','poststemi'], lae:['rae','normal','lvh','hypok'], rae:['lae','pe','rvh','normal'],
  antstemi:['antlat','wellens','erepol','dewinter'], antlat:['antstemi','latstemi','pericarditis','erepol'], latstemi:['antlat','infstemi','lvh','pericarditis'],
  infstemi:['infpost','pericarditis','oldinf','latstemi'], infpost:['infstemi','poststemi','avrisch','pe'], poststemi:['rvh','infpost','avrisch','wpw'],
  wellens:['pe','antstemi','lvh','dewinter'], dewinter:['hyperk','antstemi','avrisch','wellens'], avrisch:['digoxin','lvh','poststemi','pericarditis'], oldinf:['infstemi','lafb','pe','normal'],
  hyperk:['dewinter','erepol','antstemi','hypoca'], hypok:['digoxin','lqt','hypoca','avrisch'], hyperca:['digoxin','normal','hyperk','hypoca'], hypoca:['lqt','hypok','hyperca','normal'],
  lqt:['hypoca','hypok','hypothermia','tca'], digoxin:['avrisch','lvh','hypok','hyperca'], tca:['lbbb','rbbb','wpw','hyperk'],
  pericarditis:['erepol','infstemi','antlat','effusion'], effusion:['pericarditis','normal','pe','hypothermia'], pe:['rvh','wellens','rbbb','lpfb'],
  hypothermia:['erepol','lqt','hypoca','pericarditis'], brugada:['rbbb','antstemi','erepol','wellens']
};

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
  const ax=axisOf(E), pr=sp.pr*1000, qrs=sp.qd*1000, qtc=sp.qtc*1000;
  const a=Object.assign({}, R.ans, E.ans);
  return {rate:[...rate], axis:axisCats(ax), pr:band(pr,[['short',0,119,5],['normal',120,200,5],['long',201,999,5]]),
    qrs:band(qrs,[['normal',0,109,4],['ivcd',110,119,4],['wide',120,999,4]]), qtc:band(qtc,[['short',0,359,10],['normal',360,460,10],['long',461,999,10]]),
    chamb:a.chamb, stt:a.stt, loc:a.loc,
    m:{rate:Math.round(60/(sum/(bs.length-1))), axis:ax, pr:Math.round(pr/10)*10, qrs:Math.round(qrs/10)*10, qt:Math.round(sp.qtc*Math.sqrt(60/E.rate)*100)*10, qtc:Math.round(qtc/10)*10}};
}

/* Systematic answer options */
const OPT = {
  rate: RATE_BANDS.map(b=>[b.k,b.label]),
  axis: [['normal','Normal (−30° to +90°)'],['lad','Left axis deviation (−30° to −90°)'],['rad','Right axis deviation (+90° to +180°)'],['extreme','Extreme axis (−90° to ±180°)']],
  pr: [['normal','Normal (120–200 ms)'],['short','Short (< 120 ms)'],['long','Prolonged (> 200 ms)']],
  qrs: [['normal','Normal (< 110 ms)'],['ivcd','Borderline / incomplete (110–119 ms)'],['wide','Wide (≥ 120 ms)']],
  qtc: [['short','Short (< 360 ms)'],['normal','Normal (360–460 ms)'],['long','Prolonged (> 460 ms)']],
  chamb: [['none','No hypertrophy or atrial enlargement'],['lvh','Left ventricular hypertrophy'],['rvh','Right ventricular hypertrophy'],['lae','Left atrial enlargement'],['rae','Right atrial enlargement']],
  stt: [['none','No significant ST–T abnormality'],['regional','Regional ST elevation with reciprocal depression'],['diffuse','Diffuse concave ST elevation (± PR depression)'],['depression','ST depression (subendocardial pattern)'],['twi','T-wave inversion or biphasic T without ST elevation'],['dewinter','Upsloping J-point depression with tall symmetric T waves'],['secondary','Secondary (discordant) ST–T changes from abnormal depolarization'],['peaked','Tall, narrow, peaked T waves'],['flatU','Flattened T waves with prominent U waves'],['scooped','Scooped (sagging) ST depression'],['jwave','J-point notching or Osborn (J) waves'],['coved','Coved ST elevation with T inversion in V1–V2']],
  loc: [['none','Not applicable / not localized'],['anterior','Anterior / anteroseptal (V1–V4)'],['lateral','Lateral (I, aVL, V5–V6)'],['inferior','Inferior (II, III, aVF)'],['posterior','Posterior (ST depression V1–V3)'],['infpost','Inferior + posterior'],['antlat','Anterolateral (V1–V6, I, aVL)'],['diffuse','Diffuse (multiple territories)'],['avr','Diffuse ST depression with ST elevation in aVR']]
};
const STEPS=['rate','axis','pr','qrs','qtc','chamb','stt','loc'];
const STEP_NAMES = {rate:'Rate', axis:'Axis', pr:'PR interval', qrs:'QRS duration', qtc:'QTc', chamb:'Hypertrophy / enlargement', stt:'ST–T changes', loc:'Location', dx:'Interpretation'};
function optLabel(step, k){ const o=OPT[step].find(x=>x[0]===k); return o?o[1]:'—'; }


/* =====================================================================
   EMR-SIM ADDITIONS — extra patterns
   E.opt carries optional per-case settings (pr in seconds, ratio for
   Wenckebach) supplied by the EMR case definition.
   ===================================================================== */
function addPattern(p){ RH_LIST.push(p); RH[p.id]=p; p.dx=p.id; DX_NAMES[p.id]=p.name; }
addPattern({id:'sinusBrady', g:'Rhythm', name:'Sinus bradycardia', rate:[40,59],
  gen:(E,rt)=>sinus(E,rt,baseSpec(E.rng)), ans:N_ANS, crit:{key:'Sinus rhythm below 60/min'}});
addPattern({id:'sinusTach', g:'Rhythm', name:'Sinus tachycardia', rate:[101,145],
  gen:(E,rt)=>sinus(E,rt,baseSpec(E.rng,{pr:E.rng.u(0.12,0.16)})), ans:N_ANS, crit:{key:'Sinus rhythm above 100/min'}});
addPattern({id:'avb1', g:'Conduction', name:'First-degree AV block', rate:[50,95],
  gen:(E,rt)=>{ const r=E.rng; sinus(E,rt,baseSpec(r,{pr:(E.opt&&E.opt.pr)||r.u(0.22,0.27)})); }, ans:N_ANS, crit:{key:'PR > 200 ms with every P conducted'}});
addPattern({id:'wenckebach', g:'Conduction', name:'Second-degree AV block, Mobitz I (Wenckebach)', rate:[60,90],
  gen:(E,rt)=>{
    const r=E.rng, sp=baseSpec(r,{pr:r.u(0.18,0.21)}), PP=60/rt, n=(E.opt&&E.opt.ratio)||3, inc=[0,0.12,0.17,0.2,0.22];
    E.sp=sp; let t=E.t0+r.u(0,PP), k=0, i=0;
    while(t<E.t1){
      const pos=k%n;
      if(pos===n-1){ for(const c of sp.p) E.g3(t+c[0],c[1],c[2]); }      // non-conducted P
      else { const pr=sp.pr+inc[pos]; E.beat(t+pr, Object.assign({},sp,{pr}), {rr:PP*n/(n-1), i}); i++; }
      t+=PP*(1+r.u(-0.01,0.01)); k++;
    }
  }, ans:N_ANS, crit:{key:'Progressive PR prolongation until a P wave fails to conduct; grouped beating'}});
addPattern({id:'antTwi', g:'Ischemia & Infarction', name:'Anterior T-wave inversion (V2–V4)', rate:[60,100],
  gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r); sp.local=localT({V1:0.3,V2:1,V3:1,V4:0.9}, r.u(0.3,0.45)); sinus(E,rt,sp); },
  ans:{chamb:['none'],stt:['twi'],loc:['anterior']}, crit:{key:'Symmetric T inversion V2–V4 without ST elevation'}});
addPattern({id:'hyperkSevere', g:'Electrolytes & Drugs', name:'Hyperkalemia (advanced — P waves lost)', rate:[55,95],
  gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{qd:r.u(0.108,0.118), pa:0.06, pr:0.2}); sp.t={v:vs(vn(sp.t.v),r.u(1.0,1.25)), s:r.u(0.025,0.03), sym:true}; sinus(E,rt,sp); },
  ans:{chamb:['none'],stt:['peaked'],loc:['diffuse']}, crit:{key:'Peaked T waves, widening QRS, P waves flattened to absent'}});
addPattern({id:'lvhLaePeaked', g:'Chamber Enlargement', name:'LVH + left atrial enlargement with peaked T waves', rate:[60,100],
  gen:(E,rt)=>{ const r=E.rng, sp=baseSpec(r,{A:r.u(1.55,1.75), ax:[0,50], zb:r.u(0.85,0.95), qd:r.u(0.09,0.1)}); sp.p=LAE_P(r,r.u(0.95,1.1));
    sp.t={v:vs(vn(sp.t.v),r.u(0.8,1.0)), s:r.u(0.028,0.032), sym:true}; sinus(E,rt,sp); },
  ans:{chamb:['lvh','lae'],stt:['peaked'],loc:['none']}, crit:{key:'High precordial voltage, P mitrale, tall narrow T waves'}});

/* Let the normal pattern honour a case-specified PR interval (seconds). */
RH.normal.gen = (E,rt)=>sinus(E,rt,baseSpec(E.rng,{pr:(E.opt&&E.opt.pr)||undefined}));

/* Patterns where the generated intervals are meaningful for a written read */
const AUTO_READ = {normal:1, sinusBrady:1, sinusTach:1};

/* =====================================================================
   STATIC 12-LEAD RENDERER (printed-page style)
   ===================================================================== */
const PCOL = {bg:'#fff', small:'#f6caca', big:'#e59a9a', trace:'#111418', lab:'#3a1f1f', head:'#1a2530', sub:'#4d5a66'};
const HEAD_MM = 22, FOOT_MM = 7;
function drawPage(E, o){
  o = o || {};
  const p = o.ppm || 6, Wpx = Math.round(W_MM*p), Hpx = Math.round((HEAD_MM+H_MM+FOOT_MM)*p);
  const cv = document.createElement('canvas'); cv.width = Wpx; cv.height = Hpx;
  const c = cv.getContext('2d'); if(!c) return null;
  c.fillStyle='#fff'; c.fillRect(0,0,Wpx,Hpx);
  // header
  c.fillStyle=PCOL.head; c.textBaseline='alphabetic'; c.textAlign='left';
  c.font='700 '+Math.round(4.2*p)+'px Arial,Helvetica,sans-serif';
  c.fillText(o.title||'12-Lead EKG', 3*p, 7*p);
  c.font='400 '+Math.round(3.1*p)+'px Arial,Helvetica,sans-serif'; c.fillStyle=PCOL.sub;
  if(o.line1) c.fillText(o.line1, 3*p, 12.2*p);
  if(o.line2) c.fillText(o.line2, 3*p, 16.4*p);
  // machine-style measurements block (vent rate, PR, QRS, QT/QTc)
  if(o.meas){
    c.fillStyle=PCOL.head; c.font='700 '+Math.round(3.1*p)+'px Arial,Helvetica,sans-serif';
    o.meas.forEach(function(row,i){ const y=(5.6+i*4.2)*p;
      c.textAlign='left'; c.fillText(row[0], 112*p, y);
      c.textAlign='right'; c.fillText(row[1], 162*p, y); });
    c.font='400 '+Math.round(3.1*p)+'px Arial,Helvetica,sans-serif'; c.fillStyle=PCOL.sub;
  }
  c.textAlign='right';
  if(o.right1) c.fillText(o.right1, (W_MM-3)*p, 7*p);
  if(o.right2) c.fillText(o.right2, (W_MM-3)*p, 12.2*p);
  // grid
  const oy = HEAD_MM*p;
  c.save(); c.translate(0, oy);
  const gridSet=(big)=>{ c.beginPath();
    for(let i=0;i<=W_MM;i++){ if((i%5===0)!==big) continue; const x=Math.round(i*p)+0.5; c.moveTo(x,0); c.lineTo(x,H_MM*p); }
    for(let j=0;j<=H_MM;j++){ if((j%5===0)!==big) continue; const y=Math.round(j*p)+0.5; c.moveTo(0,y); c.lineTo(W_MM*p,y); }
    c.stroke(); };
  c.lineWidth=1; c.strokeStyle=PCOL.small; gridSet(false);
  c.lineWidth=Math.max(1,p/4); c.strokeStyle=PCOL.big; gridSet(true);
  // calibration pulses + column ticks + lead labels
  c.strokeStyle=PCOL.trace; c.lineWidth=Math.max(1.2,p*0.27);
  for(const yb of ROW_BASE){ const y0=yb*p, y1=(yb-10)*p; c.beginPath(); c.moveTo(1*p,y0); c.lineTo(3*p,y0); c.lineTo(3*p,y1); c.lineTo(8*p,y1); c.lineTo(8*p,y0); c.lineTo(9.5*p,y0); c.stroke(); }
  for(let r=0;r<3;r++) for(let k=1;k<4;k++){ const x=Math.round((LEFT_MM+k*COL_S*MM_PER_S)*p)+0.5; c.beginPath(); c.moveTo(x,(ROW_BASE[r]-4)*p); c.lineTo(x,(ROW_BASE[r]+4)*p); c.stroke(); }
  c.font='700 '+Math.round(3.4*p)+'px Arial,Helvetica,sans-serif'; c.fillStyle=PCOL.lab; c.textAlign='left';
  LAYOUT.forEach((row,ri)=>row.forEach((L,ci)=>{ c.fillText(L,(LEFT_MM+ci*COL_S*MM_PER_S+1.5)*p,(ROW_BASE[ri]-14)*p); }));
  c.fillText(RHY_LEAD,(LEFT_MM+1.5)*p,(ROW_BASE[3]-14)*p);
  // traces
  c.strokeStyle=PCOL.trace; c.lineWidth=Math.max(1.1,p*0.24); c.lineJoin='round';
  const Hd=H_MM*p;
  const trace=(L,row,a,b)=>{ const buf=E.L[L]; const i0=Math.max(0,Math.ceil(a/DT)), i1=Math.min(buf.length-1,Math.floor(b/DT)); if(i1<=i0) return;
    c.beginPath(); for(let i=i0;i<=i1;i++){ const x=(LEFT_MM+i*DT*MM_PER_S)*p; let y=(ROW_BASE[row]-buf[i]*MM_PER_MV)*p; y=Math.max(1,Math.min(Hd-1,y)); if(i===i0) c.moveTo(x,y); else c.lineTo(x,y); } c.stroke(); };
  LAYOUT.forEach((row,ri)=>row.forEach((L,ci)=>{ trace(L,ri,ci*COL_S,(ci+1)*COL_S); }));
  trace(RHY_LEAD,3,0,PAGE_S);
  c.restore();
  // footer
  c.font='400 '+Math.round(2.8*p)+'px Arial,Helvetica,sans-serif'; c.fillStyle=PCOL.sub; c.textAlign='left';
  c.fillText('25 mm/s   10 mm/mV   0.05–150 Hz   ·   Simulated tracing for education — not a patient recording', 3*p, (HEAD_MM+H_MM+5)*p);
  return cv;
}

/* =====================================================================
   PUBLIC API
   ===================================================================== */
function clampRate(id, rate){
  const R=RH[id]; if(!R) return 75;
  const v = Number(rate);
  if(!isFinite(v) || v<=0) return Math.round((R.rate[0]+R.rate[1])/2);
  return Math.round(Math.max(R.rate[0], Math.min(R.rate[1], v)));
}
function normSpec(spec){
  spec = spec || {};
  const id = RH[spec.pattern] ? spec.pattern : 'normal';
  // A misspelled pattern would otherwise quietly draw a normal EKG that contradicts the case's report.
  if (spec.pattern && !RH[spec.pattern]) console.warn('EKG: unknown tracing pattern "'+spec.pattern+'" — drawing a normal tracing instead. Valid patterns: '+Object.keys(RH).join(', '));
  if (RH[id] && spec.rate!=null && isFinite(Number(spec.rate)) && (Number(spec.rate)<RH[id].rate[0] || Number(spec.rate)>RH[id].rate[1]))
    console.warn('EKG: rate '+spec.rate+' is outside the '+id+' range ('+RH[id].rate[0]+'–'+RH[id].rate[1]+'); the tracing uses the nearest allowed rate.');
  return { pattern:id, rate:clampRate(id, spec.rate), seed:(spec.seed>>>0)||1, pr:spec.pr||null, ratio:spec.ratio||null };
}
function build(spec){
  const s = normSpec(spec), R=RH[s.pattern], rng=makeRng(s.seed);
  const E=new Ecg(rng, -3, PAGE_S+1.5); E.opt={pr:s.pr, ratio:s.ratio}; E.rate=s.rate;
  R.gen(E, s.rate); E.beats.sort((x,y)=>x.t-y.t);
  E.L=render(E, PAGE_S); E.D=PAGE_S; E.id=s.pattern; E.hl=R.hl||[];
  return E;
}
function axisWord(d){ if(d>=-30&&d<=90) return 'normal axis'; if(d<-30&&d>=-90) return 'left axis deviation'; if(d>90&&d<=180) return 'right axis deviation'; return 'extreme axis'; }
function measure(spec){ const E=build(spec); return computeTruth(E).m; }
/* Machine-style measurements printed on the tracing and listed in the report.
   Rate is the set (average) rate so it matches case reports exactly; for
   Wenckebach the conducted ventricular rate is measured from the beats. */
const PR_NOTE = {wenckebach:'variable', hyperkSevere:'not measurable'};
function measFromE(E, s){
  const t=computeTruth(E).m, sp=E.sp;
  const rate = s.pattern==='wenckebach' ? Math.round(s.rate*((s.ratio||3)-1)/(s.ratio||3)) : s.rate;
  return { rate:rate, pr: PR_NOTE[s.pattern] ? null : t.pr, prNote: PR_NOTE[s.pattern]||'', qrs:t.qrs,
           qt: Math.round(sp.qtc*Math.sqrt(60/rate)*100)*10, qtc: Math.round(sp.qtc*100)*10, axis:t.axis };
}
function measurements(spec){ const s=normSpec(spec); return measFromE(build(s), s); }
function measRows(m){
  return [['Vent. rate', m.rate+' BPM'], ['PR interval', m.pr!=null ? m.pr+' ms' : '\u2014 ('+m.prNote+')'],
          ['QRS duration', m.qrs+' ms'], ['QT/QTc', m.qt+'/'+m.qtc+' ms']];
}
function measurementLines(spec){
  const m=measurements(spec);
  return ['Ventricular rate: '+m.rate+' BPM', 'PR interval: '+(m.pr!=null ? m.pr+' ms' : '\u2014 ('+m.prNote+')'),
          'QRS duration: '+m.qrs+' ms', 'QT/QTc: '+m.qt+'/'+m.qtc+' ms'];
}
/* A plain-language read for the rhythm-only patterns (used when a case has
   no hand-written EKG report). Other patterns return null — their report
   text comes from the case or the facilitator. */
function autoRead(spec){
  const s=normSpec(spec); if(!AUTO_READ[s.pattern]) return null;
  const m=measurements(s), rate=m.rate;
  const rhythm = rate<60 ? 'Sinus bradycardia' : (rate>100 ? 'Sinus tachycardia' : 'Normal sinus rhythm');
  const ax=(m.axis>0?'+':'')+m.axis+'°';
  return {
    findings: rhythm+'. QRS axis '+ax+' ('+axisWord(m.axis)+'). No pathologic Q waves. No acute ST-segment or T-wave changes.',
    impression: rhythm+(rate>=60&&rate<=100 ? '; normal EKG.' : '; otherwise normal EKG.')
  };
}
const cache = {};
function toDataURL(spec, header){
  const s=normSpec(spec), h=header||{};
  const key=[s.pattern,s.rate,s.seed,s.pr,s.ratio,h.title,h.line1,h.line2,h.right1,h.right2].join('|');
  if(cache[key]) return cache[key];
  let url=null;
  try{ const E=build(s); const cv=drawPage(E, Object.assign({}, h, {meas: measRows(measFromE(E, s))})); url = cv ? cv.toDataURL('image/png') : null; }catch(e){ url=null; }
  cache[key]=url; return url;
}
function patternFor(rate){ return rate<60 ? 'sinusBrady' : (rate>100 ? 'sinusTach' : 'normal'); }

window.EKGEngine = {
  patterns: ()=>RH_LIST.map(r=>({id:r.id, name:r.name, group:r.g, rate:r.rate.slice()})),
  groups: ()=>{ const g=[]; RH_LIST.forEach(r=>{ if(g.indexOf(r.g)<0) g.push(r.g); }); return g; },
  has: id=>!!RH[id],
  name: id=>RH[id] ? RH[id].name : id,
  normSpec, measure, measurementLines, autoRead, toDataURL, patternFor, newSeed
};
})();

(function(){
  'use strict';
  /* =========================================================================
     PA Training EMR — application script
     Sections below: utilities, data (patients/labs/imaging/procedures),
     state + persistence, rendering, notes module, orders module, init.
  ========================================================================= */

  /* ---------------------------------------------------------------
     Utilities
  --------------------------------------------------------------- */
  function uid(prefix){ return prefix+'_'+Math.random().toString(36).slice(2,9)+Date.now().toString(36).slice(-4); }

  function calcAge(dobStr){
    const dob = new Date(dobStr+'T00:00:00');
    const now = new Date();
    let age = now.getFullYear()-dob.getFullYear();
    const m = now.getMonth()-dob.getMonth();
    if (m<0 || (m===0 && now.getDate()<dob.getDate())) age--;
    return age;
  }

  function fmtDateTime(ts){
    const d = new Date(ts);
    const mm = String(d.getMonth()+1).padStart(2,'0');
    const dd = String(d.getDate()).padStart(2,'0');
    const yy = d.getFullYear();
    let h = d.getHours();
    const min = String(d.getMinutes()).padStart(2,'0');
    const ap = h>=12 ? 'PM':'AM';
    h = h%12; if (h===0) h=12;
    return mm+'/'+dd+'/'+yy+' '+h+':'+min+' '+ap;
  }
  function fmtDate(ts){
    const d = new Date(ts);
    const mm = String(d.getMonth()+1).padStart(2,'0');
    const dd = String(d.getDate()).padStart(2,'0');
    return mm+'/'+dd+'/'+d.getFullYear();
  }
  function fmtTimeOnly(ts){
    const d = new Date(ts);
    let h = d.getHours();
    const ampm = h>=12 ? 'PM' : 'AM';
    h = h%12; if (h===0) h = 12;
    return h+':'+String(d.getMinutes()).padStart(2,'0')+' '+ampm;
  }
  function escapeHtml(s){
    if (s===undefined || s===null) return '';
    return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;').replace(/'/g,'&#39;');
  }
  function nl2br(s){ return escapeHtml(s).replace(/\n/g,'<br>'); }

  /* Simple localStorage wrapper with graceful fallback */
  const STORAGE_KEY = 'pa_training_emr_v1';
  function loadStoredState(){
    try{
      const raw = window.localStorage.getItem(STORAGE_KEY);
      if (!raw) return null;
      return JSON.parse(raw);
    }catch(e){ return null; }
  }
  function saveStoredState(){
    try{
      const payload = { notes: STATE.notes, orders: STATE.orders, clinicianName: STATE.clinicianName, customPatients: STATE.customPatients, labOverrides: STATE.labOverrides, patientOverrides: STATE.patientOverrides, deletedPatientIds: STATE.deletedPatientIds, vitals: STATE.vitals, io: STATE.io };
      window.localStorage.setItem(STORAGE_KEY, JSON.stringify(payload));
    }catch(e){ /* localStorage unavailable — training session continues in-memory only */ }
  }

  /* ---------------------------------------------------------------
     LAB LIBRARY
     Every orderable lab is a "panel" (even single-analyte tests, for a
     consistent data shape). Numeric components carry a normal reference
     range; a patient's labProfile can override any component's value by
     its component id. Values are fixed per patient (not randomized) so
     a given case is reproducible for every student who opens it.
  --------------------------------------------------------------- */
  /* Reference ranges follow the NCCPA Adult Laboratory Values sheet
     ("Normal values for healthy adults"). Where NCCPA gives separate male and
     female values the component carries rangeM / rangeF (and defM / defF for a
     normal default that sits inside each range); `range` / `def` are then only
     a fallback for a patient whose sex is not M or F. Components flagged
     nonNccpa:true are not on the NCCPA sheet and keep the simulator's own
     range until a source is chosen for them. */
  const BMP_COMPONENTS = [
    {id:'na',   label:'Sodium',      unit:'mEq/L',    range:[136,145], def:140, dec:0},
    {id:'k',    label:'Potassium',   unit:'mEq/L',    range:[3.5,5.0], def:4.2, dec:1, critLow:2.5, critHigh:6.5},
    {id:'cl',   label:'Chloride',    unit:'mEq/L',    range:[95,105],  def:102, dec:0},
    {id:'co2',  label:'CO2 (Bicarb)',unit:'mEq/L',    range:[22,28],   def:25, dec:0},
    {id:'bun',  label:'BUN',         unit:'mg/dL',    range:[7,18],    def:13, dec:0},
    {id:'cr',   label:'Creatinine',  unit:'mg/dL',    range:[0.6,1.2], def:0.9, dec:1},
    {id:'glu',  label:'Glucose',     unit:'mg/dL',    range:[70,99],   def:95, dec:0, rangeLabel:'70\u201399 (fasting)'}
  ];
  const LIVER_COMPONENTS = [
    {id:'ast',      label:'AST',        unit:'U/L',   range:[8,20],   def:15, dec:0},
    {id:'alt',      label:'ALT',        unit:'U/L',   range:[8,20],   def:14, dec:0},
    {id:'alkphos',  label:'Alk Phos',   unit:'U/L',   range:[20,70],  def:45, dec:0},
    {id:'tbili',    label:'Total Bili', unit:'mg/dL', range:[0.1,1.0],def:0.6, dec:1},
    {id:'albumin',  label:'Albumin',    unit:'g/dL',  range:[3.5,5.5],def:4.2, dec:1},
    {id:'tprotein', label:'Total Protein', unit:'g/dL', range:[6.0,7.8], def:7.0, dec:1}
  ];

  /* Calcium is shared by the CMP and the stand-alone Calcium panel so the
     two always agree (BMP_COMPONENTS stays at 7 analytes). */
  const CALCIUM_COMPONENT = {id:'ca', label:'Calcium', unit:'mg/dL', range:[8.4,10.2], def:9.3, dec:1};

  const LAB_PANELS = {
    cbc: { label:'CBC with Differential', category:'Hematology', kind:'numeric', components:[
      {id:'wbc',   label:'WBC',       unit:'x10^3/uL', range:[4.5,11.0], def:7.2,  dec:1, critHigh:30},
      {id:'rbc',   label:'RBC',       unit:'x10^6/uL', range:[3.5,5.9],  rangeM:[4.3,5.9],   rangeF:[3.5,5.5],   def:4.8,  defM:5.1,  defF:4.5,  dec:1},
      {id:'hgb',   label:'Hemoglobin',unit:'g/dL',     range:[12.0,17.5],rangeM:[13.5,17.5], rangeF:[12.0,16.0], def:13.5, defM:15.0, defF:13.5, dec:1, critLow:6.5},
      {id:'hct',   label:'Hematocrit',unit:'%',        range:[36,53],    rangeM:[41,53],     rangeF:[36,46],     def:40,   defM:46,   defF:40,   dec:0},
      {id:'mcv',   label:'MCV',       unit:'fL',       range:[80,100],   def:90,   dec:0},
      {id:'mch',   label:'MCH',       unit:'pg',       range:[25.4,34.6],def:30,   dec:1},
      {id:'mchc',  label:'MCHC',      unit:'g/dL',     range:[32,36],    def:34,   dec:1},
      {id:'rdw',   label:'RDW',       unit:'%',        range:[11.5,14.5],def:13.0, dec:1},
      {id:'plt',   label:'Platelets', unit:'x10^3/uL', range:[150,400],  def:250,  dec:0, critLow:20},
      {id:'segs',  label:'Segs (Neutrophils)', unit:'%', range:[54,62], def:59, dec:0},
      {id:'bands', label:'Bands',     unit:'%',        range:[3,5],      def:4,    dec:0},
      {id:'eos',   label:'Eosinophils',unit:'%',       range:[1,3],      def:2,    dec:0},
      {id:'baso',  label:'Basophils', unit:'%',        range:[0,0.75],   def:0.5,  dec:1},
      {id:'lymphs',label:'Lymphocytes',unit:'%',       range:[25,33],    def:29,   dec:0},
      {id:'monos', label:'Monocytes', unit:'%',        range:[3,7],      def:5,    dec:1}
    ]},
    bmp: { label:'Basic Metabolic Panel (BMP)', category:'Chemistry', kind:'numeric', components: BMP_COMPONENTS },
    cmp: { label:'Comprehensive Metabolic Panel (CMP)', category:'Chemistry', kind:'numeric', components: BMP_COMPONENTS.concat([CALCIUM_COMPONENT], LIVER_COMPONENTS) },
    magphos: { label:'Magnesium & Phosphorus', category:'Chemistry', kind:'numeric', components:[
      {id:'mg',   label:'Magnesium',  unit:'mEq/L', range:[1.5,2.0], def:1.8, dec:1},
      {id:'phos', label:'Phosphorus', unit:'mg/dL', range:[3.0,4.5], def:3.4, dec:1}
    ]},
    troponin: { label:'Troponin', category:'Cardiac', kind:'numeric', components:[
      {id:'troponin', label:'Troponin I', unit:'ng/mL', range:[0,0.04], def:0.01, dec:2, critHigh:0.5}
    ]},
    bnp: { label:'BNP', category:'Cardiac', kind:'numeric', components:[
      {id:'bnp', label:'BNP', unit:'pg/mL', range:[0,50], def:35, dec:0, rangeLabel:'<50'}
    ]},
    lactate: { label:'Lactate', category:'Chemistry', kind:'numeric', components:[
      {id:'lactate', label:'Lactate', unit:'mEq/L', range:[0.5,2.0], def:1.1, dec:1, critHigh:4}
    ]},
    lipase: { label:'Lipase', category:'Chemistry', kind:'numeric', components:[
      {id:'lipase', label:'Lipase', unit:'U/L', range:[0,160], def:45, dec:0}
    ]},
    coags: { label:'Coagulation Panel (PT/INR/PTT)', category:'Hematology', kind:'numeric', components:[
      {id:'pt',  label:'PT',  unit:'sec', range:[11,15],   def:12.2, dec:1},
      {id:'inr', label:'INR', unit:'',    range:[0.8,1.1], def:1.0, dec:1, nonNccpa:true},
      {id:'ptt', label:'PTT', unit:'sec', range:[25,40],   def:29, dec:0}
    ]},
    tsh: { label:'TSH', category:'Endocrine', kind:'numeric', components:[
      {id:'tsh', label:'TSH', unit:'\u00b5U/mL', range:[0.5,5.0], def:2.1, dec:1}
    ]},
    ft4: { label:'Free T4', category:'Endocrine', kind:'numeric', components:[
      {id:'ft4', label:'Free T4', unit:'ng/dL', range:[0.9,2.1], def:1.3, dec:1}
    ]},
    hba1c: { label:'Hemoglobin A1c', category:'Endocrine', kind:'numeric', components:[
      {id:'hba1c', label:'HbA1c', unit:'%', range:[0,5.7], def:5.3, dec:1, rangeLabel:'Up to 5.7'}
    ]},
    ddimer: { label:'D-dimer', category:'Hematology', kind:'numeric', components:[
      {id:'ddimer', label:'D-dimer', unit:'ug/mL FEU', range:[0,0.50], def:0.25, dec:2, nonNccpa:true}
    ]},
    abg: { label:'Arterial Blood Gas (ABG)', category:'Chemistry', kind:'numeric', components:[
      {id:'ph',   label:'pH',    unit:'',     range:[7.35,7.45], def:7.40, dec:2},
      {id:'pco2', label:'pCO2', unit:'mmHg', range:[33,45],     def:40, dec:0},
      {id:'po2',  label:'pO2',  unit:'mmHg', range:[75,105],    def:92, dec:0},
      {id:'hco3', label:'HCO3', unit:'mEq/L', range:[22,26],   def:24, dec:0}
    ]},
    lipid: { label:'Lipid Panel', category:'Chemistry', kind:'numeric', components:[
      {id:'ldl', label:'LDL',        unit:'mg/dL', range:[0,129], def:95, dec:0, rangeLabel:'Desirable <130'},
      {id:'hdl', label:'HDL',        unit:'mg/dL', range:[35,999],def:50, dec:0, rangeLabel:'Desirable >60; low <35'},
      {id:'tg',  label:'Triglycerides', unit:'mg/dL', range:[0,149], def:120, dec:0, rangeLabel:'Desirable <150'},
      {id:'totalchol', label:'Total Cholesterol', unit:'mg/dL', range:[0,199], def:180, dec:0, rangeLabel:'Desirable <200'}
    ]},
    ua: { label:'Urinalysis (UA)', category:'Urine', kind:'numeric', components:[
      {id:'uacolor',   label:'Color',    unit:'', range:[0,1], def:0, dec:0,
        labels:{0:'Yellow',1:'Pale yellow',2:'Amber',3:'Red',4:'Brown'}, rangeLabel:'Yellow'},
      {id:'uaclarity', label:'Clarity',  unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Clear',1:'Slightly cloudy',2:'Cloudy',3:'Turbid'}, rangeLabel:'Clear'},
      {id:'uasg',      label:'Specific Gravity', unit:'', range:[1.002,1.028], def:1.018, dec:3, rangeLabel:'1.002–1.028'},
      {id:'uaph',      label:'pH',       unit:'', range:[4.5,8.0], def:6.0, dec:1, rangeLabel:'4.5–8.0'},
      {id:'uaprotein', label:'Protein',  unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Trace',2:'1+',3:'2+',4:'3+',5:'4+'}, rangeLabel:'Negative'},
      {id:'uaglucose', label:'Glucose',  unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Trace',2:'1+',3:'2+',4:'3+',5:'4+'}, rangeLabel:'Negative'},
      {id:'uaketones', label:'Ketones',  unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Trace',2:'Small',3:'Moderate',4:'Large'}, rangeLabel:'Negative'},
      {id:'uablood',   label:'Blood',    unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Trace',2:'Small',3:'Moderate',4:'Large'}, rangeLabel:'Negative'},
      {id:'ualeukest', label:'Leukocyte Esterase', unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Trace',2:'Small',3:'Moderate',4:'Large'}, rangeLabel:'Negative'},
      {id:'uanitrites',label:'Nitrites', unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Positive'}, rangeLabel:'Negative'},
      {id:'uawbc',     label:'WBC',      unit:'/hpf', range:[0,5], def:2, dec:0},
      {id:'uarbc',     label:'RBC',      unit:'/hpf', range:[0,2], def:1, dec:0},
      {id:'uacasts',   label:'Casts',    unit:'', range:[0,2], def:0, dec:0,
        labels:{0:'None seen',1:'Occ. hyaline',2:'Hyaline',3:'Granular',4:'Waxy'}, rangeLabel:'None–hyaline'},
      {id:'uabacteria',label:'Bacteria', unit:'', range:[0,1], def:0, dec:0,
        labels:{0:'None',1:'Few',2:'Moderate',3:'Many'}, rangeLabel:'None–few'}
    ]},
    urinelytes: { label:'Urine Studies (Sodium, Creatinine, Osmolality, FENa)', category:'Urine', kind:'numeric', components:[
      {id:'urna',  label:'Urine Sodium',      unit:'mEq/L',   range:[20,110], def:60,  dec:0, nonNccpa:true},
      {id:'urcr',  label:'Urine Creatinine',  unit:'mg/dL',   range:[20,300], def:100, dec:0},
      {id:'urosm', label:'Urine Osmolality',  unit:'mOsm/kg', range:[500,850],def:600, dec:0, nonNccpa:true},
      {id:'fena',  label:'FENa',              unit:'%',       range:[1,2],    def:1.5, dec:2, nonNccpa:true}
    ]},
    uacr: { label:'Urine Albumin-to-Creatinine Ratio (UACR)', category:'Urine', kind:'numeric', components:[
      {id:'ualb',    label:'Urine Albumin',     unit:'mg/L', range:[0,30], def:10,  dec:0},
      {id:'urcr',    label:'Urine Creatinine',  unit:'mg/dL',range:[20,300],def:100,dec:0},
      {id:'uacrval', label:'UACR',              unit:'mg/g', range:[0,30], def:15,  dec:0}
    ]},
    urinecx: { label:'Urine Culture', category:'Microbiology', kind:'text',
      defaultText:'Pending — no growth at 24 hours. Final results (with sensitivities, if positive) available at 48–72 hours.' },
    bloodcx: { label:'Blood Cultures x2', category:'Microbiology', kind:'text',
      defaultText:'Pending — no growth to date on either bottle set. Final results in 5 days if no growth.' },
    typescreen: { label:'Type & Screen', category:'Blood Bank', kind:'text',
      defaultText:'Blood type O positive. Antibody screen: negative.' },
    ogtt: { label:'Oral Glucose Tolerance Test (OGTT)', category:'Endocrine', kind:'numeric', components:[
      {id:'glu',    label:'Fasting Glucose',   unit:'mg/dL', range:[70,99],  def:95,  dec:0},
      {id:'glu2hr', label:'2-Hour Glucose (post 75g load)', unit:'mg/dL', range:[0,139], def:110, dec:0, nonNccpa:true}
    ]},
    reproHormones: { label:'Reproductive Hormone Panel (Testosterone, DHEA-S, Prolactin)', category:'Endocrine', kind:'numeric', components:[
      {id:'freeT',    label:'Free Testosterone',  unit:'pg/mL', range:[0.1,210], rangeM:[50,210], rangeF:[0.1,4.2], def:1.5, defM:120, defF:1.5, dec:1, nonNccpa:true},
      {id:'totalT',   label:'Total Testosterone', unit:'ng/dL', range:[8,1000],  rangeM:[300,1000], rangeF:[8,60], def:35, defM:550, defF:35, dec:0, nonNccpa:true},
      {id:'dheas',    label:'DHEA-S',             unit:'µg/dL', range:[45,560], rangeM:[80,560], rangeF:[45,270], def:150, defM:300, defF:150, dec:0, nonNccpa:true},
      {id:'prolactin',label:'Prolactin',          unit:'ng/mL', range:[0,20],    def:10,  dec:1, rangeLabel:'<20'}
    ]},
    hcgQual: { label:'Urine/Serum Pregnancy Test (Qualitative hCG)', category:'Endocrine', kind:'numeric', components:[
      {id:'hcgqual', label:'hCG, Qualitative', unit:'', range:[0,0], def:0, dec:0,
        labels:{0:'Negative',1:'Positive'}, rangeLabel:'Negative' }
    ]},
    hcgQuant: { label:'Quantitative Serum Beta-hCG', category:'Endocrine', kind:'numeric', components:[
      {id:'hcgquant', label:'Beta-hCG, Quantitative', unit:'mIU/mL', range:[0,5], def:0, dec:0, rangeLabel:'<5 (non-pregnant)'}
    ]},
    inflamMarkers: { label:'Inflammatory Markers (ESR/CRP)', category:'Chemistry', kind:'numeric', components:[
      {id:'esr', label:'ESR', unit:'mm/hr', range:[0,20], rangeM:[0,15], rangeF:[0,20], def:10, defM:8, defF:10, dec:0},
      {id:'crp', label:'CRP', unit:'mg/L',  range:[0,5],  def:3,  dec:0, rangeLabel:'<5'}
    ]},
    arthritisSerology: { label:'Autoimmune/Infectious Arthritis Serologies (RF, ANA, Lyme Ab)', category:'Serology', kind:'numeric', components:[
      {id:'rf',     label:'Rheumatoid Factor', unit:'', range:[0,0], def:0, dec:0, labels:{0:'Negative',1:'Positive'}, rangeLabel:'Negative'},
      {id:'ana',    label:'ANA',               unit:'', range:[0,0], def:0, dec:0, labels:{0:'Negative',1:'Positive'}, rangeLabel:'Negative'},
      {id:'lymeab', label:'Lyme Antibody',     unit:'', range:[0,0], def:0, dec:0, labels:{0:'Negative',1:'Positive'}, rangeLabel:'Negative'}
    ]},
    stiNaat: { label:'Gonorrhea/Chlamydia NAAT (Endocervical/Urine)', category:'Microbiology', kind:'text',
      defaultText:'Neisseria gonorrhoeae NAAT: Negative. Chlamydia trachomatis NAAT: Negative.' },
    hivAgAb: { label:'HIV Ag/Ab Combo (4th Generation)', category:'Serology', kind:'text',
      defaultText:'Non-reactive.' },
    rpr: { label:'RPR (Syphilis Screen)', category:'Serology', kind:'text',
      defaultText:'Non-reactive.' },
    /* ---- Remaining NCCPA Adult Laboratory Values (added 2026-12-02) ----
       Normal defaults sit inside the NCCPA range for each sex. Where NCCPA
       lists only one sex (LH) or gives phase-specific ranges (FSH, LH), the
       flag range is the first listed range and the printed text lists them all. */
    calcium: { label:'Calcium', category:'Chemistry', kind:'numeric', components:[ CALCIUM_COMPONENT ]},
    ammonia: { label:'Ammonia', category:'Chemistry', kind:'numeric', components:[
      {id:'ammonia', label:'Ammonia', unit:'µg/dL', range:[10,80], def:35, dec:0}
    ]},
    amylase: { label:'Amylase', category:'Chemistry', kind:'numeric', components:[
      {id:'amylase', label:'Amylase', unit:'U/L', range:[25,125], def:70, dec:0}
    ]},
    bilirubin: { label:'Bilirubin (Total & Direct)', category:'Chemistry', kind:'numeric', components:[
      {id:'tbili', label:'Total Bili',  unit:'mg/dL', range:[0.1,1.0], def:0.6, dec:1},
      {id:'dbili', label:'Direct Bili', unit:'mg/dL', range:[0.0,0.3], def:0.1, dec:1}
    ]},
    ggt: { label:'Gamma-Glutamyl Transferase (GGT)', category:'Chemistry', kind:'numeric', components:[
      {id:'ggt', label:'GGT', unit:'U/L', range:[0,30], def:18, dec:0, rangeLabel:'<30'}
    ]},
    ck: { label:'Creatine Kinase (CK)', category:'Chemistry', kind:'numeric', components:[
      {id:'ck', label:'Creatine Kinase', unit:'U/L', range:[10,90], rangeM:[25,90], rangeF:[10,70], def:50, defM:60, defF:40, dec:0}
    ]},
    ldh: { label:'Lactate Dehydrogenase (LDH)', category:'Chemistry', kind:'numeric', components:[
      {id:'ldh', label:'LDH', unit:'U/L', range:[45,90], def:68, dec:0}
    ]},
    uricacid: { label:'Uric Acid', category:'Chemistry', kind:'numeric', components:[
      {id:'uricacid', label:'Uric Acid', unit:'mg/dL', range:[3.0,8.2], def:5.2, dec:1}
    ]},
    pth: { label:'Parathyroid Hormone (PTH)', category:'Endocrine', kind:'numeric', components:[
      {id:'pth', label:'PTH', unit:'pg/mL', range:[11,54], def:30, dec:0}
    ]},
    procalcitonin: { label:'Procalcitonin (PCT)', category:'Chemistry', kind:'numeric', components:[
      {id:'pct', label:'Procalcitonin', unit:'µg/L', range:[0,0.05], def:0.03, dec:2, rangeLabel:'<0.05'}
    ]},
    hscrp: { label:'C-Reactive Protein, High-Sensitivity (hs-CRP)', category:'Chemistry', kind:'numeric', components:[
      {id:'hscrp', label:'hs-CRP', unit:'mg/L', range:[0,3.0], def:0.8, dec:1, rangeLabel:'Low <1.0; Average 1.0–3.0; High >3.0'}
    ]},
    proteinpanel: { label:'Protein Panel (Total Protein, Albumin, Globulin)', category:'Chemistry', kind:'numeric', components:[
      {id:'tprotein', label:'Total Protein', unit:'g/dL', range:[6.0,7.8], def:7.0, dec:1},
      {id:'albumin',  label:'Albumin',       unit:'g/dL', range:[3.5,5.5], def:4.2, dec:1},
      {id:'globulin', label:'Globulin',      unit:'g/dL', range:[2.3,3.5], def:2.8, dec:1}
    ]},
    ironstudies: { label:'Iron Studies (Iron, TIBC, Ferritin)', category:'Hematology', kind:'numeric', components:[
      {id:'iron',     label:'Iron',     unit:'µg/dL', range:[50,170],  def:100, dec:0},
      {id:'tibc',     label:'TIBC',     unit:'µg/dL', range:[250,370], def:310, dec:0},
      {id:'ferritin', label:'Ferritin', unit:'ng/mL', range:[12,200], rangeM:[15,200], rangeF:[12,150], def:80, defM:100, defF:50, dec:0}
    ]},
    ferritin: { label:'Ferritin', category:'Hematology', kind:'numeric', components:[
      {id:'ferritin', label:'Ferritin', unit:'ng/mL', range:[12,200], rangeM:[15,200], rangeF:[12,150], def:80, defM:100, defF:50, dec:0}
    ]},
    vitb12: { label:'Vitamin B12', category:'Hematology', kind:'numeric', components:[
      {id:'b12', label:'Vitamin B12', unit:'pg/mL', range:[200,600], def:400, dec:0}
    ]},
    folate: { label:'Folate', category:'Hematology', kind:'numeric', components:[
      {id:'folate', label:'Folate', unit:'ng/mL', range:[3,20], def:10, dec:1}
    ]},
    fibrinogen: { label:'Fibrinogen', category:'Hematology', kind:'numeric', components:[
      {id:'fibrinogen', label:'Fibrinogen', unit:'mg/dL', range:[200,400], def:300, dec:0}
    ]},
    retic: { label:'Reticulocyte Count', category:'Hematology', kind:'numeric', components:[
      {id:'retic', label:'Reticulocytes', unit:'% of RBC', range:[0.5,1.5], def:1.0, dec:1}
    ]},
    thrombinTime: { label:'Thrombin Time', category:'Hematology', kind:'numeric', components:[
      {id:'tt', label:'Thrombin Time', unit:'sec', range:[7,12], def:9.5, dec:1}
    ]},
    glupp: { label:'Glucose, 2-Hour Postprandial', category:'Endocrine', kind:'numeric', components:[
      {id:'glupp', label:'Glucose, 2-h Postprandial', unit:'mg/dL', range:[0,120], def:105, dec:0, rangeLabel:'<120'}
    ]},
    sweatcl: { label:'Sweat Chloride', category:'Chemistry', kind:'numeric', components:[
      {id:'sweatcl', label:'Sweat Chloride', unit:'mmol/L', range:[0,35], def:20, dec:0}
    ]},
    troponinT: { label:'Troponin T (Conventional)', category:'Cardiac', kind:'numeric', components:[
      {id:'tnt', label:'Troponin T', unit:'ng/mL', range:[0,0.01], def:0.005, dec:3}
    ]},
    hsTnI: { label:'High-Sensitivity Troponin I', category:'Cardiac', kind:'numeric', components:[
      {id:'hstni', label:'hs-Troponin I', unit:'ng/L', range:[0,20], rangeM:[0,20], rangeF:[0,15], def:4, defM:5, defF:3, dec:0}
    ]},
    hsTnT: { label:'High-Sensitivity Troponin T', category:'Cardiac', kind:'numeric', components:[
      {id:'hstnt', label:'hs-Troponin T', unit:'ng/L', range:[0,14], def:6, dec:0}
    ]},
    fsh: { label:'Follicle-Stimulating Hormone (FSH)', category:'Endocrine', kind:'numeric', components:[
      {id:'fsh', label:'FSH', unit:'mIU/mL', range:[4,30], rangeM:[4,25], rangeF:[4,30], def:8, defM:8, defF:7, dec:0,
        rangeLabelF:'Premenopause 4–30; midcycle peak 10–90; postmenopause 40–250'}
    ]},
    lh: { label:'Luteinizing Hormone (LH)', category:'Endocrine', kind:'numeric', components:[
      {id:'lh', label:'LH', unit:'mU/mL', range:[1,18], rangeM:[1.7,8.6], rangeF:[1,18], def:6, defM:5, defF:6, dec:1, nonNccpaM:true,
        rangeLabelF:'Follicular 1–18; luteal 0.4–20; midcycle 24–105; postmenopausal 15–62'}
    ]},
    prolactin: { label:'Prolactin', category:'Endocrine', kind:'numeric', components:[
      {id:'prolactin', label:'Prolactin', unit:'ng/mL', range:[0,20], def:10, dec:1, rangeLabel:'<20'}
    ]},
    t4: { label:'Thyroxine (T4), Total', category:'Endocrine', kind:'numeric', components:[
      {id:'t4', label:'Total T4', unit:'µg/dL', range:[5,12], def:8, dec:1}
    ]},
    t3: { label:'Triiodothyronine (T3), Total', category:'Endocrine', kind:'numeric', components:[
      {id:'t3', label:'Total T3', unit:'ng/dL', range:[115,190], def:150, dec:0}
    ]},
    ft3: { label:'Free Triiodothyronine (Free T3)', category:'Endocrine', kind:'numeric', components:[
      {id:'ft3', label:'Free T3', unit:'pg/dL', range:[230,420], def:320, dec:0}
    ]},
    t3ru: { label:'T3 Resin Uptake', category:'Endocrine', kind:'numeric', components:[
      {id:'t3ru', label:'T3 Resin Uptake', unit:'%', range:[25,35], def:30, dec:0}
    ]},
    urine24: { label:'24-Hour Urine (Creatinine Clearance, Sodium, Protein)', category:'Urine', kind:'numeric', components:[
      {id:'crcl',    label:'Creatinine Clearance', unit:'mL/min',   range:[88,137], rangeM:[97,137], rangeF:[88,128], def:112, defM:117, defF:108, dec:0},
      {id:'urna24',  label:'Urine Sodium, 24-h',   unit:'mEq/24 hr', range:[60,260], def:140, dec:0},
      {id:'uprot24', label:'Urine Protein, 24-h',  unit:'mg/day',   range:[0,90],   rangeM:[0,60], rangeF:[0,90], def:40, defM:30, defF:40, dec:0}
    ]}
  };

  /* CSF panel is only produced via the Lumbar Puncture procedure, not
     directly orderable as a "lab" from the list — kept separate. */
  const CSF_COMPONENTS = [
    {id:'csfopening', label:'Opening Pressure', unit:'cmH2O', range:[7,18], def:14, dec:0},
    {id:'csfwbc',     label:'CSF WBC',   unit:'/uL',   range:[0,5],   def:2, dec:0},
    {id:'csfrbc',     label:'CSF RBC',   unit:'/uL',   range:[0,0],   def:0, dec:0, nonNccpa:true},
    {id:'csfprotein', label:'Protein',   unit:'mg/dL', range:[0,40],  def:30, dec:0, rangeLabel:'<40'},
    {id:'csfglucose', label:'Glucose',   unit:'mg/dL', range:[40,70], def:55, dec:0},
    {id:'csfcl',      label:'Chloride',  unit:'mEq/L', range:[118,132], def:125, dec:0},
    {id:'csfgamma',   label:'Gamma Globulin', unit:'% total protein', range:[3,12], def:7, dec:0}
  ];
  const CSF_DEFAULT_GRAM = 'No organisms seen on Gram stain.';

  /* Synovial fluid panel is only produced via the Arthrocentesis procedure,
     not directly orderable as a "lab" from the list — mirrors the CSF /
     Lumbar Puncture pattern above. */
  const SYNOVIAL_COMPONENTS = [
    {id:'synAppear', label:'Synovial Fluid Appearance', unit:'', range:[0,0], def:0, dec:0,
      labels:{0:'Clear, light yellow',1:'Yellow, slightly cloudy',2:'Cloudy',3:'Turbid / purulent',4:'Bloody'}, rangeLabel:'Clear, light yellow'},
    {id:'synViscosity', label:'Synovial Fluid Viscosity', unit:'', range:[1,1], def:1, dec:0,
      labels:{0:'Low',1:'High'}, rangeLabel:'High'},
    {id:'synWbc', label:'Synovial Fluid WBC',    unit:'/µL', range:[0,200], def:100, dec:0},
    {id:'synPmn', label:'Synovial Fluid % PMNs', unit:'%',   range:[0,25],  def:10,  dec:0},
    {id:'synRbc', label:'Synovial Fluid RBC',    unit:'/µL', range:[0,0],   def:0,   dec:0, rangeLabel:'0'},
    {id:'synGlucose', label:'Synovial Fluid Glucose', unit:'mg/dL', range:[70,110], def:90, dec:0, rangeLabel:'Nearly equal to serum'}
  ];
  const SYNOVIAL_DEFAULT_GRAM = 'No organisms seen on Gram stain.';

  function getActiveLabStage(patientId){
    const entry = STATE.labOverrides && STATE.labOverrides[patientId];
    if (!entry) return null;
    return entry.stages.find(function(s){ return s.id===entry.activeStageId; }) || null;
  }

  /* Shared line builder: given a component definition and a raw numeric value,
     apply the reference range / critical thresholds and return a display line.
     `compId` and `raw` are carried through so the Trends view can pivot on them.
     Some components (e.g. urinalysis dipstick fields) are semi-quantitative:
     the underlying value is still a plain ordinal number for range/flag/trend
     purposes, but comp.labels maps that number to the string a clinician
     actually expects to read (e.g. 2 -> '1+'). comp.rangeLabel similarly lets
     a component show a human reference like 'Negative' instead of the raw
     numeric bounds — both are optional and every existing numeric component
     is unaffected. */
  /* Sex-specific reference handling. A component may carry rangeM / rangeF
     (and defM / defF); the patient's sex ('M' or 'F') selects which one is
     used for flagging, the printed reference range and the normal default.
     Anything else falls back to the shared range / def. */
  function labRangeFor(comp, sex){
    if (sex==='M' && comp.rangeM) return comp.rangeM;
    if (sex==='F' && comp.rangeF) return comp.rangeF;
    return comp.range;
  }
  function labDefFor(comp, sex){
    if (sex==='M' && comp.defM!==undefined) return comp.defM;
    if (sex==='F' && comp.defF!==undefined) return comp.defF;
    return comp.def;
  }
  function labRefText(comp, sex){
    if (sex==='M' && comp.rangeLabelM) return comp.rangeLabelM;
    if (sex==='F' && comp.rangeLabelF) return comp.rangeLabelF;
    return comp.rangeLabel || labRangeFor(comp, sex).join('\u2013');
  }

  function buildLabLine(comp, val, sex){
    /* Values may arrive as numbers, numeric strings ("4.2"), or free text a
       case author typed (e.g. "TNTC", ">50"). Numeric strings are converted;
       free text is shown as written and kept out of trend graphs. Blank or
       broken values fall back to the normal default. */
    if (typeof val==='string' && val.trim()!=='' && isFinite(Number(val))) val = Number(val);
    if (typeof val!=='number' || !isFinite(val)){
      if (val===undefined || val===null || val==='' || typeof val==='number') val = labDefFor(comp, sex);
      else {
        const txt = String(val).trim();
        return { compId: comp.id, raw: null, value: txt, flag: /^(TNTC|too numerous|>)/i.test(txt) ? 'H' : '',
                 unit: comp.unit, label: comp.label, range: labRefText(comp, sex) };
      }
    }
    const rng = labRangeFor(comp, sex);
    let flag = '';
    if (comp.critHigh!==undefined && val>=comp.critHigh) flag='C';
    else if (comp.critLow!==undefined && val<=comp.critLow) flag='C';
    else if (val>rng[1]) flag='H';
    else if (val<rng[0]) flag='L';
    const displayValue = (comp.labels && comp.labels[val]!==undefined) ? comp.labels[val] : val.toFixed(comp.dec);
    const displayRange = labRefText(comp, sex);
    return { compId: comp.id, raw: val, value: displayValue, flag: flag,
             unit: comp.unit, label: comp.label, range: displayRange };
  }

  function findLabComponentById(id){
    const keys = Object.keys(LAB_PANELS);
    for (let i=0;i<keys.length;i++){
      const p = LAB_PANELS[keys[i]];
      if (p.kind!=='numeric') continue;
      for (let j=0;j<p.components.length;j++) if (p.components[j].id===id) return p.components[j];
    }
    return null;
  }

  function getLabComponentValue(patient, comp){
    const stage = getActiveLabStage(patient.id);
    const stageVal = (stage && stage.profile) ? stage.profile[comp.id] : undefined;
    const profile = patient.labProfile || {};
    const baseVal = profile[comp.id];
    const val = (stageVal!==undefined) ? stageVal : ((baseVal!==undefined) ? baseVal : labDefFor(comp, patient.sex));
    return buildLabLine(comp, val, patient.sex);
  }

  /* ---------------------------------------------------------------
     PRIOR / OUTSIDE RECORDS
     Historical results are frozen at authoring time rather than
     generated on demand: a lab drawn two years ago must not change
     when the facilitator advances a case stage. Values the author
     leaves blank fall back to this patient's baseline profile, then
     to the component default, so only the analytes that matter for
     the trend have to be entered.
  --------------------------------------------------------------- */
  function buildHistoricalLabResult(patient, panelId, values){
    const panel = LAB_PANELS[panelId];
    if (!panel) return null;
    const vals = values || {};
    if (panel.kind==='text'){
      const txt = (typeof vals.text==='string' && vals.text.trim()!=='')
        ? vals.text
        : ((patient.labTextProfile||{})[panelId] || panel.defaultText);
      return { kind:'text', text: txt, lines: null };
    }
    const profile = patient.labProfile || {};
    const lines = panel.components.map(function(comp){
      const entered = vals[comp.id];
      const val = (entered!==undefined && entered!==null && entered!=='')
        ? parseFloat(entered)
        : ((profile[comp.id]!==undefined) ? profile[comp.id] : labDefFor(comp, patient.sex));
      return buildLabLine(comp, isNaN(val) ? labDefFor(comp, patient.sex) : val, patient.sex);
    });
    return { kind:'numeric', lines: lines, text: null };
  }

  /* Accepts 'YYYY-MM-DD' or 'YYYY-MM-DDTHH:MM'. Parsed as local time so a
     date entered as 2023-04-12 does not display as 2023-04-11 west of UTC. */
  function parseHistoryDate(str){
    if (!str) return null;
    const m = String(str).match(/^(\d{4})-(\d{2})-(\d{2})(?:[T ](\d{2}):(\d{2}))?/);
    if (!m) { const d = new Date(str); return isNaN(d.getTime()) ? null : d.getTime(); }
    return new Date(+m[1], +m[2]-1, +m[3], m[4]?+m[4]:9, m[5]?+m[5]:0).getTime();
  }

  function buildPriorOrders(patient){
    const out = [];
    const src = patient.priorRecords || {};
    const defaultBy = 'Outside records';

    (src.labs||[]).forEach(function(e){
      const ts = parseHistoryDate(e.date);
      const panel = LAB_PANELS[e.panelId];
      if (ts===null || !panel) return;
      const result = buildHistoricalLabResult(patient, e.panelId, e.values);
      out.push({
        id: uid('ord'), category:'lab', itemId: e.panelId, label: panel.label,
        medData: null, historical: true,
        orderedBy: e.orderedBy || defaultBy, orderedAt: ts, resultAt: ts,
        status: 'resulted', result: result,
        critical: !!(result.lines && result.lines.some(function(l){ return l.flag==='C'; })),
        expanded: false
      });
    });

    (src.imaging||[]).forEach(function(e){
      const ts = parseHistoryDate(e.date);
      const t = IMAGING_TYPES[e.typeId];
      if (ts===null || !t) return;
      const findings = (e.findings && e.findings.trim()) ? e.findings : t.defFindings;
      const impression = (e.impression && e.impression.trim()) ? e.impression : t.defImpression;
      const text = 'EXAMINATION: '+t.exam+'\n'+
        'DATE OF SERVICE: '+fmtDate(ts)+'\n'+
        'SOURCE: '+(e.orderedBy || defaultBy)+'\n\n'+
        'FINDINGS:\n'+findings+'\n\nIMPRESSION:\n'+impression;
      const priorResult = { kind:'text', text: text };
      const priorRefs = (Array.isArray(e.images) ? e.images : []).map(function(id){ return { lib:id }; });
      if (e.typeId==='ekg' && !priorRefs.length && e.tracing && e.tracing.pattern && window.EKGEngine){
        priorRefs.push({ ekg: window.EKGEngine.normSpec({ pattern:e.tracing.pattern, rate:e.tracing.rate, pr:e.tracing.pr, ratio:e.tracing.ratio,
          seed: (Math.abs(String(e.date).split('').reduce(function(h,c){ return (h*31+c.charCodeAt(0))|0; }, 7))||1) }) });
      }
      if (priorRefs.length) priorResult.images = priorRefs;
      out.push({
        id: uid('ord'), category:'imaging', itemId: e.typeId, label: t.label,
        medData: null, historical: true,
        orderedBy: e.orderedBy || defaultBy, orderedAt: ts, resultAt: ts,
        status: 'resulted', result: priorResult,
        critical: false, expanded: false
      });
    });

    (src.procedures||[]).forEach(function(e){
      const ts = parseHistoryDate(e.date);
      const pr = PROCEDURES[e.procId];
      if (ts===null || !pr) return;
      const text = 'PROCEDURE: '+pr.label+'\n'+
        'DATE OF SERVICE: '+fmtDate(ts)+'\n'+
        'INDICATION: '+(e.indication || pr.indication)+'\n'+
        'SOURCE: '+(e.orderedBy || defaultBy)+'\n\n'+
        ((e.note && e.note.trim()) ? e.note : pr.note);
      out.push({
        id: uid('ord'), category:'procedure', itemId: e.procId, label: pr.label,
        medData: null, historical: true,
        orderedBy: e.orderedBy || defaultBy, orderedAt: ts, resultAt: ts,
        status: 'resulted', result: { kind:'text', text: text },
        critical: false, expanded: false
      });
    });

    (patient.activeMeds||[]).forEach(function(e){
      const ts = parseHistoryDate(e.startDate) ;
      const drug = (e.drug||'').trim();
      if (!drug) return;
      const startTs = (ts===null) ? patient.admitAt : ts;
      const label = [drug, e.dose, e.route, e.frequency].filter(function(x){ return x && String(x).trim(); }).join(' ');
      const allergyHit = patientHasAllergyMatch(patient, drug);
      let text = 'ACTIVE MEDICATION (continued from prior to admission): '+label+'\n'+
        'STARTED: '+fmtDate(startTs)+'\n'+
        'INDICATION: '+(e.indication || '\u2014')+'\n'+
        'SOURCE: '+(e.orderedBy || 'Home medication list / outside records')+'\n\n';
      if (allergyHit){
        text += '\u26A0 ALLERGY ALERT: This medication may conflict with this patient\u2019s documented allergies ('+patient.allergies.join(', ')+'). Verify before continuing.\n\n';
      }
      text += 'Reconciled on admission and continued.';
      out.push({
        id: uid('ord'), category:'medication', itemId: 'prior_'+uid('med'), label: label,
        medData: { drug:drug, dose:e.dose||'', route:e.route||'', frequency:e.frequency||'',
                   prn: /PRN/i.test(e.frequency||''), indication: e.indication||'', label: label },
        historical: true,
        orderedBy: e.orderedBy || 'Home medication list', orderedAt: startTs, resultAt: startTs,
        status: 'resulted', result: { kind:'text', text: text },
        critical: allergyHit, expanded: false
      });
    });

    return out;
  }

  function buildLabResultText(patient, panelId){
    const panel = LAB_PANELS[panelId];
    if (panel.kind==='text'){
      const stage = getActiveLabStage(patient.id);
      const stageText = (stage && stage.textProfile) ? stage.textProfile[panelId] : undefined;
      const override = (patient.labTextProfile||{})[panelId];
      return { lines: null, text: (stageText!==undefined && stageText!=='') ? stageText : (override || panel.defaultText) };
    }
    const lines = panel.components.map(function(comp){
      return getLabComponentValue(patient, comp);
    });
    return { lines: lines, text: null };
  }

  function buildCsfResultText(patient){
    const overrideGram = (patient.csfGram!==undefined) ? patient.csfGram : CSF_DEFAULT_GRAM;
    const lines = CSF_COMPONENTS.map(function(comp){
      const profile = patient.labProfile || {};
      return buildLabLine(comp, profile[comp.id], patient.sex);
    });
    return { lines: lines, gram: overrideGram };
  }

  function buildSynovialResultText(patient){
    const overrideGram = (patient.synovialGram!==undefined) ? patient.synovialGram : SYNOVIAL_DEFAULT_GRAM;
    const lines = SYNOVIAL_COMPONENTS.map(function(comp){
      const profile = patient.labProfile || {};
      return buildLabLine(comp, profile[comp.id], patient.sex);
    });
    return { lines: lines, gram: overrideGram };
  }

  /* ---------------------------------------------------------------
     Build the lab order picker groups directly from LAB_PANELS
  --------------------------------------------------------------- */
  function buildLabOrderGroups(){
    const groups = {};
    const order = [];
    Object.keys(LAB_PANELS).forEach(function(id){
      const p = LAB_PANELS[id];
      if (!groups[p.category]){ groups[p.category]=[]; order.push(p.category); }
      groups[p.category].push({ id:id, label:p.label });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  /* ---------------------------------------------------------------
     IMAGING LIBRARY — default (normal) report templates. A patient's
     imagingFindings[id] = {findings, impression} overrides the body of
     the report for that specific study on that specific patient.
  --------------------------------------------------------------- */
  const IMAGING_TYPES = {
    cxr: { label:'Chest X-ray (PA & lateral)', category:'Radiography', exam:'Chest radiograph, PA and lateral views.',
      defFindings:'Lungs are clear without focal consolidation, effusion, or pneumothorax. Cardiomediastinal silhouette is normal in size and contour. No acute osseous abnormality.',
      defImpression:'No acute cardiopulmonary process.' },
    ekg: { label:'12-Lead EKG', category:'Cardiology', exam:'12-lead electrocardiogram.',
      defFindings:'Normal sinus rhythm. Rate within normal limits. Normal axis and intervals. No acute ST-T wave changes.',
      defImpression:'Normal sinus rhythm; no acute changes.' },
    ctHead: { label:'CT Head without contrast', category:'CT', exam:'CT of the head without IV contrast.',
      defFindings:'No acute intracranial hemorrhage, mass effect, or midline shift. Gray-white differentiation is preserved. Ventricles and sulci are normal for age.',
      defImpression:'No acute intracranial abnormality.' },
    ctChestPE: { label:'CT Chest with contrast (PE protocol)', category:'CT', exam:'CT angiogram of the chest, pulmonary embolism protocol.',
      defFindings:'Pulmonary arteries opacify normally to the subsegmental level without filling defect. Lungs are clear. No effusion or pneumothorax.',
      defImpression:'No evidence of pulmonary embolism.' },
    ctAbdPelvis: { label:'CT Abdomen/Pelvis with contrast', category:'CT', exam:'CT of the abdomen and pelvis with IV contrast.',
      defFindings:'Liver, spleen, pancreas, adrenal glands, and kidneys are unremarkable. No free fluid or free air. Appendix is normal in caliber where visualized. No bowel obstruction.',
      defImpression:'No acute intra-abdominal process.' },
    usRuq: { label:'Right Upper Quadrant Ultrasound', category:'Ultrasound', exam:'Ultrasound of the right upper quadrant.',
      defFindings:'Gallbladder is normal in size with a thin wall and no stones or pericholecystic fluid. Common bile duct is normal in caliber. Liver parenchyma is homogeneous.',
      defImpression:'Normal right upper quadrant ultrasound.' },
    usAbd: { label:'Abdominal Ultrasound (general)', category:'Ultrasound', exam:'General abdominal ultrasound.',
      defFindings:'Liver, gallbladder, pancreas (as visualized), spleen, and kidneys are unremarkable. No ascites.',
      defImpression:'Unremarkable abdominal ultrasound.' },
    usRenal: { label:'Renal Ultrasound', category:'Ultrasound', exam:'Renal ultrasound, bilateral.',
      defFindings:'Kidneys are normal in size and echogenicity bilaterally. No hydronephrosis or calculus identified.',
      defImpression:'Normal renal ultrasound; no hydronephrosis.' },
    usDvt: { label:'Doppler Ultrasound, Lower Extremity (DVT study)', category:'Ultrasound', exam:'Venous duplex ultrasound of the lower extremity.',
      defFindings:'Common femoral, femoral, and popliteal veins are fully compressible with normal Doppler flow and augmentation. No echogenic thrombus identified.',
      defImpression:'No evidence of deep venous thrombosis.' },
    tte: { label:'Transthoracic Echocardiogram (TTE)', category:'Cardiology', exam:'Transthoracic echocardiogram.',
      defFindings:'Left ventricle is normal in size with an estimated ejection fraction of 60%. No significant valvular abnormality. No pericardial effusion.',
      defImpression:'Normal left ventricular systolic function; no significant structural abnormality.' },
    kub: { label:'KUB (Abdominal X-ray)', category:'Radiography', exam:'Abdominal radiograph (KUB).',
      defFindings:'Nonobstructive bowel gas pattern. No free air. No abnormal calcification.',
      defImpression:'Nonobstructive bowel gas pattern.' },
    mriBrain: { label:'MRI Brain', category:'MRI', exam:'MRI of the brain without and with contrast.',
      defFindings:'No acute infarct, hemorrhage, or enhancing lesion. Normal brain parenchyma for age.',
      defImpression:'No acute intracranial abnormality.' },
    xrExtremity: { label:'X-ray, Extremity', category:'Radiography', exam:'Radiograph of the affected extremity, multiple views.',
      defFindings:'No acute fracture or dislocation. Soft tissues are unremarkable. No osseous erosion or periosteal reaction.',
      defImpression:'No acute osseous abnormality.' },
    usPelvis: { label:'Pelvic Ultrasound (Transvaginal)', category:'Ultrasound', exam:'Transvaginal pelvic ultrasound.',
      defFindings:'Uterus is normal in size, shape, and echogenicity with a normal endometrial stripe. Both ovaries are normal in size and morphology without cystic or solid masses. No free fluid in the cul-de-sac.',
      defImpression:'Normal transvaginal pelvic ultrasound.' },
    usBreast: { label:'Breast Ultrasound', category:'Ultrasound', exam:'Targeted breast ultrasound.',
      defFindings:'No discrete solid or cystic mass. No skin thickening or architectural distortion. Normal breast parenchyma for the stated location.',
      defImpression:'No sonographic abnormality.' }
  };

  function buildImagingOrderGroups(){
    const groups = {};
    const order = [];
    Object.keys(IMAGING_TYPES).forEach(function(id){
      const t = IMAGING_TYPES[id];
      if (!groups[t.category]){ groups[t.category]=[]; order.push(t.category); }
      groups[t.category].push({ id:id, label:t.label });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  function buildImagingReportText(patient, imgId, clinicianName, plan){
    const t = IMAGING_TYPES[imgId];
    const custom = (patient.imagingFindings||{})[imgId] || {};
    plan = plan || {};
    const findings = plan.findings || custom.findings || t.defFindings;
    const impression = plan.impression || custom.impression || t.defImpression;
    const who = clinicianName ? ('Ordering provider: '+clinicianName) : 'Ordering provider: (not specified)';
    return 'EXAMINATION: '+t.exam+'\n'+
      'CLINICAL HISTORY: '+(patient.chiefComplaint||'—')+'\n'+who+'\n\n'+
      'FINDINGS:\n'+(plan.measureLines && plan.measureLines.length ? plan.measureLines.join('\n')+'\n\n' : '')+findings+'\n\n'+
      'IMPRESSION:\n'+impression;
  }


  /* ---------------------------------------------------------------
     IMAGING IMAGES (PACS-lite)
     Images live in images/ and are catalogued in imaging-library.js
     (window.IMAGING_LIBRARY / IMAGING_DEFAULTS / IMAGING_ASSIGNMENTS).
     EKGs are drawn by the EKG engine at the top of this file (window.EKGEngine) from a stored
     {pattern, rate, seed}. Only small references are ever saved to
     localStorage — never the pictures themselves.

     Which images a study gets is decided when it RESULTS (first match):
       1. active Facilitator stage  → stage.imaging[studyId]
       2. IMAGING_ASSIGNMENTS[patientId][studyId]
       3. patient.imagingFindings[studyId].images / .tracing
       4. IMAGING_DEFAULTS[studyId]
       5. EKG only: a normal / brady / tachy tracing at the admission HR,
          with a matching written read (only when the case has no
          hand-written EKG report).
     Already-resulted studies keep what they resulted with.
  --------------------------------------------------------------- */
  const IMG_LIB      = (window.IMAGING_LIBRARY && typeof window.IMAGING_LIBRARY==='object') ? window.IMAGING_LIBRARY : {};
  const IMG_DEFAULTS = (window.IMAGING_DEFAULTS && typeof window.IMAGING_DEFAULTS==='object') ? window.IMAGING_DEFAULTS : {};
  const IMG_ASSIGN   = (window.IMAGING_ASSIGNMENTS && typeof window.IMAGING_ASSIGNMENTS==='object') ? window.IMAGING_ASSIGNMENTS : {};
  const LOCAL_IMAGES = {};   // session-only images loaded from the facilitator's computer: id -> {src,label,tags}
  function ekgEngine(){ return window.EKGEngine || null; }
  function imgLookup(id){ return LOCAL_IMAGES[id] || IMG_LIB[id] || null; }
  function nonEmptyList(a){ return Array.isArray(a) && a.length ? a : null; }
  function normAssignment(a){
    if (!a) return {};
    if (Array.isArray(a)) return { images:a };
    return (typeof a==='object') ? a : {};
  }

  function resolveImagingPlan(patient, typeId){
    const custom = (patient.imagingFindings||{})[typeId] || {};
    const stg = getActiveLabStage(patient.id);
    const stage = (stg && stg.imaging && stg.imaging[typeId]) || {};
    const asg = normAssignment((IMG_ASSIGN[patient.id]||{})[typeId]);
    const plan = { images:[], tracing:null, findings:null, impression:null };

    plan.images = nonEmptyList(stage.images) || nonEmptyList(asg.images) || nonEmptyList(custom.images) ||
                  nonEmptyList(IMG_DEFAULTS[typeId]) || [];
    plan.images = plan.images.slice();

    // Report text: the most specific layer that supplied text wins.
    plan.findings   = stage.findings   || asg.findings   || null;
    plan.impression = stage.impression || asg.impression || null;

    if (typeId==='ekg' && !plan.images.length && ekgEngine()){
      const E = ekgEngine();
      const hr = parseFloat((patient.vitals||{}).hr) || 75;
      let tracing = null, layerHasText = false;
      if (stage.tracing && stage.tracing.pattern){ tracing = stage.tracing; layerHasText = !!(stage.findings||stage.impression); }
      else if (asg.tracing && asg.tracing.pattern){ tracing = asg.tracing; layerHasText = !!(asg.findings||asg.impression); }
      else if (custom.tracing && custom.tracing.pattern){ tracing = custom.tracing; layerHasText = true; }
      else if (!custom.findings){ tracing = { pattern: E.patternFor(hr), rate: hr }; layerHasText = false; }
      // A case with a hand-written EKG read but no tracing spec gets no picture
      // rather than a normal tracing that contradicts its report.
      if (tracing){
        const spec = E.normSpec({ pattern:tracing.pattern, rate: tracing.rate || hr, pr:tracing.pr, ratio:tracing.ratio, seed:E.newSeed() });
        plan.tracing = spec;
        try{ plan.measureLines = E.measurementLines(spec); }catch(err){ plan.measureLines = null; }
        if (!layerHasText && !plan.findings){
          const read = E.autoRead(spec);
          if (read){ plan.findings = read.findings; plan.impression = plan.impression || read.impression; }
          else {
            plan.findings = 'See tracing for full interpretation.';
            plan.impression = plan.impression || E.name(spec.pattern)+'.';
          }
        }
      }
    }
    return plan;
  }

  function planToRefs(plan){
    const refs = (plan.images||[]).map(function(id){ return { lib:id }; });
    if (plan.tracing) refs.push({ ekg: plan.tracing });
    return refs;
  }

  function ekgHeaderFor(patient, ts){
    return {
      title: '12-Lead EKG',
      line1: (patient.last||'').toUpperCase()+', '+(patient.first||'')+'    MRN '+(patient.mrn||'—')+'    DOB '+(patient.dob||'—'),
      line2: calcAge(patient.dob)+' y '+(patient.sex||'')+'    Room '+(patient.room||'—')+'    Ordering: '+(patient.attending||'—'),
      right1: ts ? fmtDateTime(ts) : '',
      right2: 'Training EMR'
    };
  }

  /* Resolve one stored image reference to something drawable. */
  function refInfo(ref, patient, order){
    if (ref && ref.ekg){
      const E = ekgEngine();
      const src = E ? E.toDataURL(ref.ekg, ekgHeaderFor(patient, order && (order.resultAt||order.orderedAt))) : null;
      return { src:src, label:'12-lead tracing', isEkg:true, missing: src ? null : 'EKG generator unavailable in this browser' };
    }
    const id = ref && ref.lib;
    const item = imgLookup(id);
    if (!item){
      return { src:null, label:id||'image', isEkg:false,
        missing: (id && id.indexOf('local-')===0) ? 'Session image no longer available (loaded from a computer in an earlier session)' : 'Not in imaging-library.js: '+id };
    }
    return { src:item.src, label:item.label||id, isEkg:false, missing:null, credit:item.credit||'' };
  }

  function imageThumbsHtml(order, patient){
    const refs = (order.result && order.result.images) || [];
    if (!refs.length) return '';
    return '<div class="img-thumbs">'+refs.map(function(ref, i){
      const info = refInfo(ref, patient, order);
      const inner = info.src
        ? '<img class="pacs-thumb-img" src="'+escapeHtml(info.src)+'" alt="'+escapeHtml(order.label+' — '+info.label)+'" loading="lazy">'
        : '<span class="img-missing">'+escapeHtml(info.missing||'Unavailable')+'</span>';
      return '<button type="button" class="img-thumb'+(info.isEkg?' is-ekg':'')+'" data-pacs-order="'+order.id+'" data-pacs-idx="'+i+'" title="Open in image viewer">'+
        '<span class="img-thumb-frame">'+inner+'</span><span class="img-thumb-label">'+escapeHtml(info.label)+'</span></button>';
    }).join('')+'</div>';
  }

  /* A file that fails to load (missing from images/, bad URL) shows a clear
     placeholder instead of a broken-image icon. */
  document.addEventListener('error', function(e){
    const t = e.target;
    if (!t || t.tagName!=='IMG') return;
    if (t.classList.contains('pacs-thumb-img') || t.classList.contains('facimg-img')){
      const span = document.createElement('span');
      span.className = 'img-missing';
      span.textContent = 'File not found: '+(t.getAttribute('src')||'');
      t.replaceWith(span);
    } else if (t.id==='pacsImg'){
      pacsShowMissing('File not found: '+(t.getAttribute('src')||''));
    }
  }, true);

  /* ---------- Viewer ---------- */
  const PACS = { open:false, patient:null, order:null, refs:[], idx:0, z:1, tx:0, ty:0, bright:100, contrast:100, invert:false, drag:null, reportOpen:true, stack:false, cine:null, wheelAcc:0, pre:{} };
  function pacsEl(id){ return document.getElementById(id); }

  function openPacsViewer(patientId, orderId, idx){
    const p = PATIENT_BY_ID[patientId];
    const order = (STATE.orders[patientId]||[]).find(function(o){ return o.id===orderId; });
    if (!p || !order || !pacsEl('pacsModal')) return;
    PACS.open = true; PACS.patient = p; PACS.order = order;
    PACS.refs = (order.result && order.result.images) || [];
    PACS.idx = Math.max(0, Math.min(PACS.refs.length-1, idx||0));
    pacsEl('pacsTitle').textContent = order.label;
    pacsEl('pacsSub').textContent = p.last+', '+p.first+'  ·  MRN '+p.mrn+'  ·  '+(order.historical ? 'Outside study '+fmtDate(order.resultAt) : 'Resulted '+fmtDateTime(order.resultAt));
    pacsEl('pacsReportText').textContent = (order.result && order.result.text) || 'No report on file.';
    pacsEl('pacsModal').classList.add('open');
    pacsEl('pacsModal').setAttribute('aria-hidden','false');
    // A study with 4+ pictures behaves like a CT/MRI stack: wheel scrolls slices.
    PACS.stack = PACS.refs.length>=4 && !PACS.refs.some(function(r){ return r && r.ekg; });
    PACS.pre = {}; PACS.wheelAcc = 0; pacsStopCine();
    pacsEl('pacsShell').classList.toggle('pacs-is-stack', PACS.stack);
    pacsEl('pacsShell').classList.toggle('pacs-no-series', PACS.stack && PACS.refs.length>12);
    const sl = pacsEl('pacsSlice'); sl.min = 1; sl.max = Math.max(1, PACS.refs.length); sl.value = PACS.idx+1;
    pacsRenderSeries();
    pacsShow(PACS.idx);
    pacsApplyReport();
    pacsEl('pacsClose').focus();
  }

  function closePacsViewer(){
    PACS.open = false; pacsStopCine();
    const m = pacsEl('pacsModal');
    if (m){ m.classList.remove('open'); m.setAttribute('aria-hidden','true'); }
    const img = pacsEl('pacsImg'); if (img) img.removeAttribute('src');
  }

  function pacsRenderSeries(){
    const host = pacsEl('pacsSeries');
    if (!PACS.refs.length){ host.innerHTML = '<div class="pacs-series-empty">No images</div>'; return; }
    if (PACS.stack && PACS.refs.length>12){ host.innerHTML = ''; return; }
    host.innerHTML = PACS.refs.map(function(ref, i){
      const info = refInfo(ref, PACS.patient, PACS.order);
      return '<button type="button" class="pacs-series-item'+(i===PACS.idx?' on':'')+'" data-series-idx="'+i+'">'+
        (info.src ? '<img src="'+escapeHtml(info.src)+'" alt="">' : '<span class="img-missing">Missing</span>')+
        '<span>'+(i+1)+'. '+escapeHtml(info.label)+'</span></button>';
    }).join('');
  }

  function pacsShowMissing(msg){
    const img = pacsEl('pacsImg'), miss = pacsEl('pacsMissing');
    img.style.display = 'none';
    miss.textContent = msg; miss.style.display = 'flex';
  }

  function pacsPreload(center){
    if (!PACS.stack) return;
    for (let k=-6; k<=6; k++){
      const j = center+k; if (j<0 || j>=PACS.refs.length || PACS.pre[j]) continue;
      const inf = refInfo(PACS.refs[j], PACS.patient, PACS.order);
      if (inf && inf.src){ const im = new Image(); im.src = inf.src; PACS.pre[j] = im; }
    }
  }

  function pacsStopCine(){
    if (PACS.cine){ clearInterval(PACS.cine); PACS.cine = null; }
    const b = document.getElementById('pacsPlay'); if (b){ b.classList.remove('on'); b.innerHTML = '&#9654; Cine'; }
  }

  function pacsStep(delta, wrap){
    const n = PACS.refs.length; if (n<2) return;
    let j = PACS.idx+delta;
    if (wrap) j = (j%n+n)%n; else j = Math.max(0, Math.min(n-1, j));
    if (j!==PACS.idx) pacsShow(j, true);
  }

  function pacsShow(i, keepView){
    PACS.idx = i;
    if (PACS.stack){
      pacsEl('pacsSlice').value = i+1;
      pacsEl('pacsSliceNum').textContent = (i+1)+' / '+PACS.refs.length;
      pacsPreload(i);
    }
    Array.prototype.forEach.call(document.querySelectorAll('.pacs-series-item'), function(b){
      b.classList.toggle('on', +b.getAttribute('data-series-idx')===i);
    });
    const img = pacsEl('pacsImg'), miss = pacsEl('pacsMissing');
    const multi = PACS.refs.length>1;
    pacsEl('pacsPrev').disabled = !multi; pacsEl('pacsNext').disabled = !multi;
    if (!PACS.refs.length){
      pacsShowMissing('No images are on file for this study. The report is shown at right.');
      pacsSetToolsEnabled(false); pacsCorner(null); return;
    }
    const info = refInfo(PACS.refs[i], PACS.patient, PACS.order);
    PACS.isEkg = info.isEkg;
    if (!(keepView && PACS.stack)) pacsResetView(true);
    if (!info.src){ pacsShowMissing(info.missing||'Image unavailable'); pacsSetToolsEnabled(false); pacsCorner(info); return; }
    miss.style.display = 'none';
    img.style.display = 'block';
    img.style.width = ''; img.style.height = '';
    img.onload = function(){ pacsFit(); pacsApply(); };
    img.src = info.src;
    if (img.complete && img.naturalWidth){ pacsFit(); pacsApply(); }
    pacsSetToolsEnabled(true);
    pacsCorner(info);
  }

  function pacsSetToolsEnabled(on){
    ['pacsZoomIn','pacsZoomOut','pacsFit','pacsReset'].forEach(function(id){ pacsEl(id).disabled = !on; });
    const wl = on && !PACS.isEkg;
    ['pacsBright','pacsContrast','pacsInvert'].forEach(function(id){ pacsEl(id).disabled = !wl; });
  }

  function pacsCorner(info){
    const c = pacsEl('pacsCorner');
    if (!info){ c.textContent=''; return; }
    c.innerHTML = escapeHtml(PACS.patient.last+', '+PACS.patient.first)+'<br>'+escapeHtml(PACS.order.label)+'<br>'+
      'Image '+(PACS.idx+1)+' of '+PACS.refs.length+' · '+escapeHtml(info.label)+'<br>'+
      'Zoom '+Math.round(PACS.z*100)+'%'+(info.credit ? '<br><span class="pacs-credit">'+escapeHtml(info.credit).replace(/(https:\/\/[^\s<]+)/g,'<a href="$1" target="_blank" rel="noopener noreferrer">$1</a>')+'</span>' : '');
  }

  function pacsFit(){
    const img = pacsEl('pacsImg'), vp = pacsEl('pacsViewport');
    const nw = img.naturalWidth, nh = img.naturalHeight;
    if (!nw || !nh) return;
    const vw = vp.clientWidth-24, vh = vp.clientHeight-24;
    const f = Math.min(vw/nw, vh/nh);
    img.style.width = Math.max(1, Math.round(nw*f))+'px';
    img.style.height = Math.max(1, Math.round(nh*f))+'px';
  }

  function pacsApply(){
    const img = pacsEl('pacsImg');
    img.style.transform = 'translate(-50%,-50%) translate('+PACS.tx+'px,'+PACS.ty+'px) scale('+PACS.z+')';
    img.style.filter = PACS.isEkg ? 'none' : 'brightness('+PACS.bright+'%) contrast('+PACS.contrast+'%)'+(PACS.invert?' invert(1)':'');
    pacsEl('pacsBright').value = PACS.bright;
    pacsEl('pacsContrast').value = PACS.contrast;
    pacsEl('pacsInvert').classList.toggle('on', PACS.invert);
    const c = pacsEl('pacsCorner');
    if (c && PACS.refs.length){ c.innerHTML = c.innerHTML.replace(/Zoom \d+%/, 'Zoom '+Math.round(PACS.z*100)+'%'); }
  }

  function pacsResetView(keepFilters){
    PACS.z = 1; PACS.tx = 0; PACS.ty = 0;
    if (!keepFilters){ PACS.bright = 100; PACS.contrast = 100; PACS.invert = false; }
  }

  function pacsZoom(k, cx, cy){
    const nz = Math.max(0.25, Math.min(8, PACS.z*k));
    const real = nz/PACS.z;
    if (cx!==undefined){ PACS.tx = cx-(cx-PACS.tx)*real; PACS.ty = cy-(cy-PACS.ty)*real; }
    else { PACS.tx *= real; PACS.ty *= real; }
    PACS.z = nz; pacsApply();
  }

  function pacsApplyReport(){
    pacsEl('pacsReport').classList.toggle('collapsed', !PACS.reportOpen);
    pacsEl('pacsReportBtn').classList.toggle('on', PACS.reportOpen);
    if (PACS.open && PACS.refs.length && pacsEl('pacsImg').naturalWidth){ pacsFit(); pacsApply(); }
  }

  function wirePacsViewer(){
    const modal = pacsEl('pacsModal');
    if (!modal) return;
    pacsEl('pacsClose').addEventListener('click', closePacsViewer);
    pacsEl('pacsPrev').addEventListener('click', function(){ if (PACS.refs.length>1){ pacsStopCine(); pacsShow((PACS.idx-1+PACS.refs.length)%PACS.refs.length, true); } });
    pacsEl('pacsNext').addEventListener('click', function(){ if (PACS.refs.length>1){ pacsStopCine(); pacsShow((PACS.idx+1)%PACS.refs.length, true); } });
    pacsEl('pacsSlice').addEventListener('input', function(){ pacsStopCine(); pacsShow(+this.value-1, true); });
    pacsEl('pacsPlay').addEventListener('click', function(){
      if (PACS.cine){ pacsStopCine(); return; }
      this.classList.add('on'); this.innerHTML = '&#10074;&#10074; Pause';
      PACS.cine = setInterval(function(){ pacsStep(1, true); }, 125);
    });
    pacsEl('pacsZoomIn').addEventListener('click', function(){ pacsZoom(1.25); });
    pacsEl('pacsZoomOut').addEventListener('click', function(){ pacsZoom(0.8); });
    pacsEl('pacsFit').addEventListener('click', function(){ PACS.z=1; PACS.tx=0; PACS.ty=0; pacsFit(); pacsApply(); });
    pacsEl('pacsReset').addEventListener('click', function(){ pacsResetView(false); pacsFit(); pacsApply(); });
    pacsEl('pacsInvert').addEventListener('click', function(){ PACS.invert = !PACS.invert; pacsApply(); });
    pacsEl('pacsBright').addEventListener('input', function(){ PACS.bright = +this.value; pacsApply(); });
    pacsEl('pacsContrast').addEventListener('input', function(){ PACS.contrast = +this.value; pacsApply(); });
    pacsEl('pacsReportBtn').addEventListener('click', function(){ PACS.reportOpen = !PACS.reportOpen; pacsApplyReport(); });
    pacsEl('pacsSeries').addEventListener('click', function(e){
      const b = e.target.closest('[data-series-idx]'); if (b) pacsShow(+b.getAttribute('data-series-idx'));
    });
    const vp = pacsEl('pacsViewport');
    vp.addEventListener('wheel', function(e){
      if (!PACS.refs.length) return;
      e.preventDefault();
      if (PACS.stack && !e.ctrlKey && !e.metaKey){
        // Scroll through slices: one mouse-wheel notch = one slice; trackpads accumulate.
        pacsStopCine();
        const dy = e.deltaMode===1 ? e.deltaY*40 : e.deltaY;
        if (Math.abs(dy)>=50){ PACS.wheelAcc = 0; pacsStep(dy>0 ? 1 : -1, false); return; }
        PACS.wheelAcc += dy;
        while (Math.abs(PACS.wheelAcc)>=40){ pacsStep(PACS.wheelAcc>0 ? 1 : -1, false); PACS.wheelAcc -= (PACS.wheelAcc>0 ? 40 : -40); }
        return;
      }
      const r = vp.getBoundingClientRect();
      pacsZoom(e.deltaY<0 ? 1.12 : 1/1.12, e.clientX-r.left-r.width/2, e.clientY-r.top-r.height/2);
    }, { passive:false });
    vp.addEventListener('pointerdown', function(e){
      if (!PACS.refs.length) return;
      PACS.drag = { x:e.clientX, y:e.clientY, tx:PACS.tx, ty:PACS.ty };
      vp.classList.add('dragging');
      if (vp.setPointerCapture) try{ vp.setPointerCapture(e.pointerId); }catch(err){}
    });
    vp.addEventListener('pointermove', function(e){
      if (!PACS.drag) return;
      PACS.tx = PACS.drag.tx + (e.clientX-PACS.drag.x);
      PACS.ty = PACS.drag.ty + (e.clientY-PACS.drag.y);
      pacsApply();
    });
    function endDrag(){ PACS.drag = null; vp.classList.remove('dragging'); }
    vp.addEventListener('pointerup', endDrag);
    vp.addEventListener('pointercancel', endDrag);
    vp.addEventListener('dblclick', function(){ PACS.z=1; PACS.tx=0; PACS.ty=0; pacsApply(); });
    document.addEventListener('keydown', function(e){
      if (!PACS.open) return;
      if (e.key==='Escape'){ closePacsViewer(); }
      else if (e.target && /INPUT|TEXTAREA|SELECT/.test(e.target.tagName)) return;
      else if (e.key==='ArrowRight'){ pacsEl('pacsNext').click(); }
      else if (e.key==='ArrowLeft'){ pacsEl('pacsPrev').click(); }
      else if (PACS.stack && (e.key==='ArrowDown' || e.key==='PageDown')){ e.preventDefault(); pacsStopCine(); pacsStep(1, false); }
      else if (PACS.stack && (e.key==='ArrowUp' || e.key==='PageUp')){ e.preventDefault(); pacsStopCine(); pacsStep(-1, false); }
      else if (PACS.stack && e.key==='Home'){ e.preventDefault(); pacsStopCine(); pacsShow(0, true); }
      else if (PACS.stack && e.key==='End'){ e.preventDefault(); pacsStopCine(); pacsShow(PACS.refs.length-1, true); }
      else if (e.key==='+' || e.key==='='){ pacsZoom(1.25); }
      else if (e.key==='-'){ pacsZoom(0.8); }
      else if (e.key==='0'){ pacsEl('pacsReset').click(); }
    });
    window.addEventListener('resize', function(){ if (PACS.open && PACS.refs.length){ pacsFit(); pacsApply(); } });
    // Any thumbnail, anywhere in the chart, opens the viewer.
    document.addEventListener('click', function(e){
      const t = e.target.closest && e.target.closest('[data-pacs-order]');
      if (!t || !STATE.currentPatientId) return;
      e.preventDefault(); e.stopPropagation();
      openPacsViewer(STATE.currentPatientId, t.getAttribute('data-pacs-order'), +(t.getAttribute('data-pacs-idx')||0));
    });
  }

  /* ---------------------------------------------------------------
     PROCEDURES LIBRARY — placed orders auto-complete into a brief
     procedure note. Lumbar puncture additionally attaches CSF results.
  --------------------------------------------------------------- */
  const PROCEDURES = {
    foley: { label:'Foley Catheter Placement', category:'Bedside', indication:'Accurate urine output monitoring / urinary retention.',
      note:'A 16 Fr Foley catheter was inserted into the bladder under sterile technique. Balloon inflated with 10 mL sterile water, good return of urine confirmed. Catheter secured. No resistance or complication during placement.' },
    ngt: { label:'Nasogastric (NG) Tube Placement', category:'Bedside', indication:'Gastric decompression / decompress obstruction.',
      note:'A 14 Fr nasogastric tube was passed through the nares to the stomach without resistance. Placement confirmed by auscultation of insufflated air and aspiration of gastric contents. Tube secured at the nose.' },
    ivPeripheral: { label:'Peripheral IV Placement', category:'Bedside', indication:'Vascular access for fluids/medications.',
      note:'An 18-gauge peripheral IV catheter was placed in the left forearm under sterile technique on the first attempt. Good blood return obtained; line flushes easily without infiltration.' },
    centralLine: { label:'Central Venous Line Placement', category:'Invasive', indication:'Central venous access.',
      note:'A triple-lumen central venous catheter was placed in the right internal jugular vein under ultrasound guidance and sterile technique using Seldinger technique. No arterial puncture. Post-procedure chest x-ray recommended to confirm tip position and rule out pneumothorax.' },
    lp: { label:'Lumbar Puncture', category:'Invasive', indication:'CSF analysis.',
      note:'With the patient positioned in the lateral decubitus position, the L4-L5 interspace was identified and prepped/draped in sterile fashion. A 20-gauge spinal needle was advanced to the subarachnoid space without complication; clear CSF was obtained and sent for cell count, protein, glucose, Gram stain, and culture. Needle removed, dressing applied.' },
    paracentesis: { label:'Paracentesis', category:'Invasive', indication:'Diagnostic/therapeutic drainage of ascites.',
      note:'Under ultrasound guidance and sterile technique, a paracentesis needle/catheter was inserted into the left lower quadrant. Straw-colored ascitic fluid was drained and sent for cell count, albumin, and culture. Procedure tolerated well without complication.' },
    thoracentesis: { label:'Thoracentesis', category:'Invasive', indication:'Diagnostic/therapeutic drainage of pleural effusion.',
      note:'Under ultrasound guidance and sterile technique, a thoracentesis catheter was placed in the posterior right chest at the site of maximal effusion. Fluid was drained and sent for cell count, protein, LDH, and culture. Post-procedure the patient remained without dyspnea or chest pain; no pneumothorax on subsequent imaging.' },
    arthrocentesis: { label:'Arthrocentesis (Joint Aspiration)', category:'Invasive', indication:'Diagnostic aspiration of synovial fluid for suspected septic or inflammatory arthritis.',
      note:'Under sterile technique, the affected joint was entered via a standard approach with a syringe and needle. Synovial fluid was aspirated without complication and sent for cell count with differential, Gram stain, culture, and crystal analysis. Needle withdrawn and a pressure dressing applied.' },
    iandd: { label:'Incision & Drainage', category:'Bedside', indication:'Drainage of a soft-tissue abscess.',
      note:'The area of fluctuance was prepped in sterile fashion and infiltrated with local anesthetic. An incision was made over the point of maximal fluctuance with expression of purulent material, sent for culture. The cavity was irrigated and loosely packed. Dressing applied.' },
    intubation: { label:'Endotracheal Intubation', category:'Invasive', indication:'Airway protection / respiratory failure.',
      note:'After preoxygenation and rapid sequence induction, direct/video laryngoscopy was performed with good glottic view. An endotracheal tube was passed through the cords without difficulty and secured at the lip. End-tidal CO2 and bilateral breath sounds confirmed placement. Post-procedure chest x-ray recommended to confirm tube position.' },
    egd: { label:'Upper Endoscopy (EGD)', category:'Invasive', indication:'Evaluation of suspected upper GI bleeding.',
      note:'Upper endoscopy was performed under sedation. The esophagus, stomach, and duodenum were examined in detail. Findings and any therapeutic intervention are documented in the endoscopy report; see attending gastroenterology note for full detail.' },
    pciStent: { label:'Percutaneous Coronary Intervention (PCI) with Stent Placement', category:'Invasive', indication:'Coronary revascularization for significant coronary artery stenosis (e.g., acute coronary syndrome or symptomatic obstructive CAD).',
      note:'Coronary angiography was performed via femoral/radial access, demonstrating a significant stenosis of the target coronary artery. Percutaneous coronary intervention was performed with successful stent deployment and restoration of TIMI 3 flow. Patient tolerated the procedure well without complication; access site hemostasis achieved.' },

    telemetryStd: { label:'Continuous Cardiac Telemetry — Standard', category:'Monitoring',
      indication:'Continuous cardiac rhythm monitoring for arrhythmia detection, rate assessment, or conduction abnormality surveillance.',
      note:'MONITORING ORDER: Continuous Cardiac Telemetry\n\nINDICATION: Continuous cardiac rhythm monitoring.\n\nLEAD CONFIGURATION: 5-lead telemetry (Lead II primary; V1 for P-wave morphology and bundle-branch differentiation). Confirm lead placement and adequate signal quality at initiation.\n\nALARM PARAMETERS (default — adjust per clinical status):\n  Heart Rate High: 120 bpm\n  Heart Rate Low: 50 bpm\n  Pause threshold: ≥3.0 seconds\n  ST deviation alert: ±2.0 mm from baseline\n\nNOTIFICATION: Nursing to notify provider for sustained HR >120 or <50, new-onset atrial fibrillation or flutter, ventricular ectopy (runs of ≥3 PVCs, sustained VT), any pause ≥3 seconds, or ST changes meeting alert threshold.\n\nDURATION: Continuous until clinical team discontinues. Reassess need daily per AHA telemetry appropriateness criteria.\n\nDOCUMENTATION: Rhythm strip to be printed and placed in the chart with each nursing assessment per unit protocol.' },

    telemetryHighAcuity: { label:'Continuous Cardiac Telemetry — High Acuity (ICU/Step-Down)', category:'Monitoring',
      indication:'High-acuity continuous cardiac and hemodynamic monitoring for patients requiring intensive arrhythmia surveillance, post-cardiac procedure monitoring, or hemodynamic instability.',
      note:'MONITORING ORDER: High-Acuity Continuous Cardiac Telemetry\n\nINDICATION: High-acuity cardiac monitoring — new/recurrent life-threatening arrhythmia, hemodynamic instability, or post-procedure surveillance.\n\nLEAD CONFIGURATION: Full 5-lead continuous display (Lead II and V1 simultaneous). 12-lead acquisition capability enabled for ST-segment events.\n\nALARM PARAMETERS (tighter thresholds for high-acuity setting):\n  Heart Rate High: 100 bpm\n  Heart Rate Low: 55 bpm\n  Pause threshold: ≥2.0 seconds\n  ST deviation alert: ±1.0 mm from baseline\n  SpO2 Low: 92%\n\nNOTIFICATION: Immediate nurse bedside response for: sustained VT or VF, complete heart block, HR <40 or >150, SpO2 <90, or any ST elevation ≥1 mm in ≥2 contiguous leads. Physician notification for all critical alarms.\n\nDURATION: Continuous; reassess need every 24 hours. Downgrade to standard telemetry when appropriate.\n\nDOCUMENTATION: Rhythm strip with every vital sign set; immediate 12-lead EKG for any ST alert.' },

    telemetryPostProcedure: { label:'Post-Procedure Cardiac Monitoring (24–48 h)', category:'Monitoring',
      indication:'Cardiac rhythm monitoring following cardioversion, ablation, cardiac catheterization, pacemaker/ICD implantation, or other cardiac procedure.',
      note:'MONITORING ORDER: Post-Procedure Cardiac Telemetry\n\nINDICATION: Post-procedure cardiac rhythm surveillance.\n\nLEAD CONFIGURATION: 5-lead telemetry. Review baseline rhythm strip immediately post-procedure and document in chart.\n\nALARM PARAMETERS:\n  Heart Rate High: 110 bpm\n  Heart Rate Low: 50 bpm\n  Pause threshold: ≥2.5 seconds\n  ST deviation alert: ±1.5 mm from baseline\n\nSPECIFIC POST-PROCEDURE CONCERNS:\n  Cardioversion / ablation: monitor for recurrence of treated arrhythmia, AV block, or ST changes.\n  Cardiac catheterization: monitor access-site hemostasis and for vasovagal events.\n  Pacemaker / ICD: confirm capture (paced spikes followed by QRS), appropriate sensing, and absence of oversensing. Obtain post-implant device check per electrophysiology protocol.\n\nDURATION: Minimum 24 hours post-procedure; extend to 48 hours or until discharge if clinically indicated.\n\nDISCONTINUATION: May discontinue per attending or cardiology order once monitoring period complete and patient remains in stable rhythm.' },

    telemetryArrhythmiaRule: { label:'Telemetry — Rule Out Arrhythmia Protocol (24–48 h)', category:'Monitoring',
      indication:'Evaluation for intermittent or paroxysmal arrhythmia in a patient presenting with palpitations, presyncope, syncope, or unexplained dyspnea.',
      note:'MONITORING ORDER: Arrhythmia Rule-Out Telemetry Protocol\n\nINDICATION: Evaluation for paroxysmal arrhythmia.\n\nLEAD CONFIGURATION: 5-lead telemetry; continuous rhythm recording enabled. Activate event-capture function if available on unit telemetry system.\n\nPATIENT INSTRUCTION: Patient educated to activate event marker (nurse-call or bedside button) at onset of any palpitations, dizziness, or chest discomfort so a contemporaneous rhythm strip can be captured and correlated with symptoms.\n\nALARM PARAMETERS:\n  Heart Rate High: 150 bpm\n  Heart Rate Low: 45 bpm\n  Pause threshold: ≥2.5 seconds\n\nNOTIFICATION: Nursing to notify provider for any alarm event, sustained SVT (>30 seconds), VT, high-degree AV block, or pause. Print and save rhythm strip for all events.\n\nDURATION: 24–48 hours, or longer if paroxysmal arrhythmia not yet documented and clinical suspicion remains high. If no arrhythmia captured and symptoms do not recur, discuss outpatient ambulatory monitoring (Holter or event monitor) at discharge.\n\nDOCUMENTATION: All captured events to be reviewed by ordering provider and documented in the medical record.' },

    pulseOxContinuous: { label:'Continuous Pulse Oximetry Monitoring', category:'Monitoring',
      indication:'Continuous non-invasive oxygen saturation monitoring.',
      note:'MONITORING ORDER: Continuous Pulse Oximetry\n\nINDICATION: Continuous non-invasive SpO2 monitoring.\n\nALARM PARAMETERS:\n  SpO2 Low: 92% (adjust to 88% for documented chronic hypoxemia / COPD if ordered separately)\n  Probe-off / poor signal alert: enabled\n\nNOTIFICATION: Nursing to notify provider for SpO2 <92% on supplemental oxygen, persistent probe-off alarm, or any acute change in respiratory status.\n\nNOTE ON LIMITATIONS: Pulse oximetry does not detect hypercapnia or hypercarbia. Patients at risk for CO2 retention (COPD, obesity hypoventilation, opioid use) may require end-tidal CO2 monitoring or ABG correlation in addition to SpO2.\n\nDURATION: Continuous until discontinued by provider order.' },

    capnographyContinuous: { label:'Continuous Capnography (EtCO2) Monitoring', category:'Monitoring',
      indication:'Continuous end-tidal CO2 monitoring for patients on opioids, procedural sedation, or with risk of hypoventilation.',
      note:'MONITORING ORDER: Continuous Capnography (End-Tidal CO2)\n\nINDICATION: Continuous ventilatory monitoring to detect hypoventilation and CO2 retention.\n\nALARM PARAMETERS:\n  EtCO2 High: 50 mmHg\n  EtCO2 Low: 20 mmHg\n  Respiratory Rate Low: 8 breaths/min\n  No-breath alarm: ≥30 seconds of apnea\n\nNOTIFICATION: Immediate nursing response and provider notification for EtCO2 >50 mmHg, apnea alarm, or respiratory rate <8/min.\n\nCOMMON INDICATIONS: Post-procedure sedation recovery, patient-controlled analgesia (PCA) with opioids, obesity hypoventilation, procedural monitoring.\n\nDURATION: Continuous; reassess need every 24 hours or when clinical condition changes.' }
  };

  function buildProcedureOrderGroups(){
    const groups = {};
    const order = [];
    Object.keys(PROCEDURES).forEach(function(id){
      const p = PROCEDURES[id];
      if (!groups[p.category]){ groups[p.category]=[]; order.push(p.category); }
      groups[p.category].push({ id:id, label:p.label });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  function buildProcedureNoteText(patient, procId, clinicianName){
    const p = PROCEDURES[procId];
    const custom = (patient.procedureNotes||{})[procId];
    const who = clinicianName || '(clinician name not entered)';
    const isMonitoring = p.category === 'Monitoring';
    let text = (isMonitoring ? 'ORDER TYPE: Continuous Monitoring\n' : 'PROCEDURE: ')+
      (isMonitoring ? '' : p.label+'\n')+
      'INDICATION: '+p.indication+'\n'+
      (isMonitoring ? '' : 'PERFORMED BY: '+who+'\n')+
      '\n'+(custom || p.note);
    if (!isMonitoring) text += '\n\nComplications: none.';
    if (procId==='lp'){
      const csf = buildCsfResultText(patient);
      text += '\n\nCSF RESULTS:\n';
      csf.lines.forEach(function(l){
        text += l.label+': '+l.value+' '+l.unit+(l.flag? ' ['+l.flag+']':'')+' (ref '+l.range+')\n';
      });
      text += 'Gram stain: '+csf.gram;
    } else if (procId==='arthrocentesis'){
      const syn = buildSynovialResultText(patient);
      text += '\n\nSYNOVIAL FLUID RESULTS:\n';
      syn.lines.forEach(function(l){
        text += l.label+': '+l.value+' '+l.unit+(l.flag? ' ['+l.flag+']':'')+' (ref '+l.range+')\n';
      });
      text += 'Gram stain: '+syn.gram+'\nCulture: pending.';
    }
    return text;
  }

  /* ---------------------------------------------------------------
     MEDICATION LIBRARY — common inpatient orders grouped by class.
     Each entry already encodes a standard dose/route/frequency so the
     dropdown catalog mirrors a realistic order set. `allergyFlag` (when
     present) is matched, case-insensitively and as a substring, against
     the patient's allergy list to generate a teaching-oriented allergy
     alert — this is NOT a real drug-interaction/allergy database.
  --------------------------------------------------------------- */
  const MEDICATIONS = {
    acetaminophen: { label:'Acetaminophen 650 mg PO q6h PRN pain/fever', category:'Analgesia', class:'Antipyretic / non-opioid analgesic', indication:'Mild pain or fever.', prn:true },
    ibuprofen: { label:'Ibuprofen 400 mg PO q6h PRN pain', category:'Analgesia', class:'NSAID', indication:'Mild-moderate pain or inflammation.', allergyFlag:'NSAID', prn:true },
    ketorolac: { label:'Ketorolac 15 mg IV q6h PRN pain (max 5 days)', category:'Analgesia', class:'NSAID', indication:'Moderate pain, short-course parenteral use.', allergyFlag:'NSAID', prn:true },
    morphine: { label:'Morphine 2–4 mg IV q3h PRN severe pain', category:'Analgesia', class:'Opioid analgesic', indication:'Moderate-severe pain.', allergyFlag:'Opioid', prn:true },
    oxycodone: { label:'Oxycodone 5 mg PO q4h PRN pain', category:'Analgesia', class:'Opioid analgesic', indication:'Moderate pain.', allergyFlag:'Opioid', prn:true },

    ceftriaxone: { label:'Ceftriaxone 1 g IV q24h', category:'Antibiotics', class:'3rd-generation cephalosporin', indication:'Empiric community-acquired / gram-negative infection coverage.', allergyFlag:'Cephalosporin' },
    cephalexin: { label:'Cephalexin 500 mg PO QID', category:'Antibiotics', class:'1st-generation cephalosporin', indication:'Mild skin/soft-tissue or urinary infection.', allergyFlag:'Cephalosporin' },
    piperacillinTazo: { label:'Piperacillin-Tazobactam 3.375 g IV q6h', category:'Antibiotics', class:'Beta-lactam / beta-lactamase inhibitor', indication:'Broad-spectrum coverage, healthcare-associated or intra-abdominal infection.', allergyFlag:'Penicillin' },
    vancomycin: { label:'Vancomycin 15–20 mg/kg IV q12h (trough-guided)', category:'Antibiotics', class:'Glycopeptide', indication:'MRSA or severe gram-positive coverage.' },
    azithromycin: { label:'Azithromycin 500 mg PO/IV daily', category:'Antibiotics', class:'Macrolide', indication:'Atypical respiratory pathogen coverage.' },
    metronidazole: { label:'Metronidazole 500 mg IV/PO q8h', category:'Antibiotics', class:'Nitroimidazole (anaerobic coverage)', indication:'Anaerobic or C. difficile coverage.' },
    sulfaTrim: { label:'Sulfamethoxazole-Trimethoprim DS 1 tab PO BID', category:'Antibiotics', class:'Sulfonamide', indication:'Uncomplicated UTI or PCP prophylaxis/treatment.', allergyFlag:'Sulfa' },

    metoprolol: { label:'Metoprolol Tartrate 25 mg PO BID', category:'Cardiovascular', class:'Beta-1 selective blocker', indication:'Rate control, hypertension, or cardioprotection.' },
    lisinopril: { label:'Lisinopril 10 mg PO daily', category:'Cardiovascular', class:'ACE inhibitor', indication:'Hypertension, heart failure with reduced EF.' },
    amlodipine: { label:'Amlodipine 5 mg PO daily', category:'Cardiovascular', class:'Dihydropyridine calcium channel blocker', indication:'Hypertension.' },
    furosemideIv: { label:'Furosemide 40 mg IV BID', category:'Cardiovascular', class:'Loop diuretic', indication:'Volume overload / decompensated heart failure.' },
    aspirin: { label:'Aspirin 81 mg PO daily', category:'Cardiovascular', class:'Antiplatelet', indication:'Cardiovascular risk reduction.' },

    heparinDrip: { label:'Heparin IV infusion per weight-based protocol', category:'Anticoagulation', class:'Unfractionated heparin', indication:'Acute VTE, ACS, or bridging anticoagulation.' },
    enoxaparinPpx: { label:'Enoxaparin 40 mg SC daily (VTE prophylaxis)', category:'Anticoagulation', class:'Low molecular weight heparin', indication:'Inpatient VTE prophylaxis.' },
    enoxaparinTx: { label:'Enoxaparin 1 mg/kg SC q12h (treatment dose)', category:'Anticoagulation', class:'Low molecular weight heparin', indication:'Treatment of acute VTE.' },
    apixaban: { label:'Apixaban 5 mg PO BID', category:'Anticoagulation', class:'Direct oral anticoagulant (factor Xa inhibitor)', indication:'Atrial fibrillation or VTE treatment.' },

    insulinSliding: { label:'Insulin Regular per sliding scale, SC before meals and at bedtime', category:'Endocrine', class:'Rapid-acting insulin', indication:'Inpatient glycemic control.' },
    insulinGlargine: { label:'Insulin Glargine 20 units SC at bedtime', category:'Endocrine', class:'Long-acting insulin', indication:'Basal glycemic control.' },
    levothyroxine: { label:'Levothyroxine 75 mcg PO daily (empty stomach)', category:'Endocrine', class:'Thyroid hormone replacement', indication:'Hypothyroidism.' },

    pantoprazole: { label:'Pantoprazole 40 mg IV/PO daily', category:'Gastrointestinal', class:'Proton pump inhibitor', indication:'GI bleed / stress ulcer prophylaxis / GERD.' },
    ondansetron: { label:'Ondansetron 4 mg IV q6h PRN nausea', category:'Gastrointestinal', class:'5-HT3 antagonist (antiemetic)', indication:'Nausea/vomiting.', prn:true },
    lactulose: { label:'Lactulose 30 mL PO TID, titrate to 3 soft stools/day', category:'Gastrointestinal', class:'Osmotic laxative', indication:'Hepatic encephalopathy / constipation.' },

    albuterolNeb: { label:'Albuterol 2.5 mg nebulized q4h PRN wheeze/dyspnea', category:'Respiratory', class:'Short-acting beta-2 agonist', indication:'Bronchospasm.', prn:true },
    ipratropiumNeb: { label:'Ipratropium 0.5 mg nebulized q6h', category:'Respiratory', class:'Anticholinergic bronchodilator', indication:'COPD exacerbation.' },
    prednisone: { label:'Prednisone 40 mg PO daily x5 days', category:'Respiratory', class:'Corticosteroid', indication:'COPD or asthma exacerbation.' },

    nsBolus: { label:'Normal Saline 1 L IV bolus', category:'IV Fluids & Electrolytes', class:'Isotonic crystalloid', indication:'Volume resuscitation.' },
    nsMaintenance: { label:'0.9% Sodium Chloride IV at 100 mL/hr (maintenance)', category:'IV Fluids & Electrolytes', class:'Isotonic crystalloid', indication:'Maintenance fluids / NPO status.' },
    potassiumReplete: { label:'Potassium Chloride 20 mEq PO/IV once (repletion)', category:'IV Fluids & Electrolytes', class:'Electrolyte replacement', indication:'Hypokalemia.' },
    magnesiumReplete: { label:'Magnesium Sulfate 2 g IV once (repletion)', category:'IV Fluids & Electrolytes', class:'Electrolyte replacement', indication:'Hypomagnesemia.' },

    lorazepam: { label:'Lorazepam 1 mg IV/PO q6h PRN anxiety/agitation', category:'Psychiatric / Sedation', class:'Benzodiazepine', indication:'Anxiety, agitation, alcohol withdrawal.', prn:true },
    haloperidol: { label:'Haloperidol 2 mg IV/IM/PO q6h PRN agitation', category:'Psychiatric / Sedation', class:'Typical antipsychotic', indication:'Acute agitation/delirium.', prn:true }
  };

  function buildMedicationOrderGroups(){
    const groups = {};
    const order = [];
    Object.keys(MEDICATIONS).forEach(function(id){
      const m = MEDICATIONS[id];
      if (!groups[m.category]){ groups[m.category]=[]; order.push(m.category); }
      groups[m.category].push({ id:id, label:m.label });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  /* ---------------------------------------------------------------
     DIET ORDER LIBRARY — common inpatient diet and nutrition orders.
     These are placed as their own order category ('diet') and are
     displayed on the Medications tab alongside active drug orders.
  --------------------------------------------------------------- */
  const DIET_ORDERS = {
    npo:        { label:'NPO (nothing by mouth)', category:'Diet & Nutrition', note:'Patient is NPO. Ensure IV access is maintained for medications and fluids.' },
    npoMidnight:{ label:'NPO after midnight', category:'Diet & Nutrition', note:'Patient may have oral intake until midnight; NPO thereafter. Typically ordered before procedures or surgeries.' },
    clearLiquid:{ label:'Clear liquid diet', category:'Diet & Nutrition', note:'Clear liquids only: water, broth, gelatin, apple juice, tea/coffee without milk. No solid food.' },
    fullLiquid: { label:'Full liquid diet', category:'Diet & Nutrition', note:'All liquids including dairy, smooth soups, juice, ice cream. Used as step-up from clear liquids or post-procedure.' },
    softMech:   { label:'Soft / mechanical soft diet', category:'Diet & Nutrition', note:'Soft, easy-to-chew foods. Appropriate for dysphagia or post-oral/dental procedures.' },
    cardiac:    { label:'Cardiac diet (low saturated fat, low cholesterol)', category:'Diet & Nutrition', note:'Reduced saturated fat (<7% of calories), low cholesterol (<200 mg/day), emphasis on fruits, vegetables, and whole grains.' },
    lowSodium:  { label:'Low-sodium diet (2 g sodium/day)', category:'Diet & Nutrition', note:'Sodium restriction to 2 g/day. Indicated for hypertension, heart failure, cirrhosis with ascites, and chronic kidney disease.' },
    diabetic:   { label:'Consistent carbohydrate diet (diabetic, 45 g CHO per meal)', category:'Diet & Nutrition', note:'Carbohydrate-controlled diet with consistent CHO intake at each meal. Supports glycemic management in type 1 and type 2 diabetes.' },
    renalDiet:  { label:'Renal diet (low potassium, low phosphorus, fluid restriction)', category:'Diet & Nutrition', note:'Restricts potassium, phosphorus, and sodium; may include fluid restriction depending on dialysis status and residual renal function.' },
    lowFat:     { label:'Low-fat diet (<30% calories from fat)', category:'Diet & Nutrition', note:'Indicated for pancreatitis, cholecystitis, and malabsorption syndromes.' },
    lowFiber:   { label:'Low-fiber / low-residue diet', category:'Diet & Nutrition', note:'Minimizes undigested material in the colon. Used for IBD flares, bowel obstruction, or pre-colonoscopy bowel rest.' },
    highFiber:  { label:'High-fiber diet (>25 g fiber/day)', category:'Diet & Nutrition', note:'Encouraged for constipation, hyperlipidemia, and type 2 diabetes.' },
    regularDiet:{ label:'Regular diet (no restrictions)', category:'Diet & Nutrition', note:'No dietary restrictions. Patient may eat from the general hospital menu.' },
    tupFeeds:   { label:'Tube feeds — per nutrition consult', category:'Enteral / Parenteral Nutrition', note:'Initiate enteral nutrition per registered dietitian / nutrition team recommendations. Document tube type and position verification.' },
    tpn:        { label:'Total Parenteral Nutrition (TPN) — per nutrition consult', category:'Enteral / Parenteral Nutrition', note:'Initiate TPN per nutrition consult. Requires central venous access. Monitor glucose, electrolytes, and liver function.' },
    nutritionConsult:{ label:'Nutrition consult', category:'Enteral / Parenteral Nutrition', note:'Referral placed to registered dietitian for formal nutritional assessment and diet recommendations.' }
  };

  function buildDietOrderGroups(){
    const groups = {}, order = [];
    Object.keys(DIET_ORDERS).forEach(function(id){
      const d = DIET_ORDERS[id];
      if (!groups[d.category]){ groups[d.category]=[]; order.push(d.category); }
      groups[d.category].push({ id:id, label:d.label });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  function buildDietOrderText(dietId, clinicianName){
    const d = DIET_ORDERS[dietId];
    const who = clinicianName || '(ordering provider not specified)';
    return 'DIET ORDER: '+d.label+'\nORDERING PROVIDER: '+who+'\n\n'+d.note;
  }

  function patientHasAllergyMatch(patient, needle){
    if (!needle) return false;
    const list = (patient.allergies||[]).filter(function(a){ return a!=='NKDA'; });
    const n = needle.toLowerCase();
    return list.some(function(a){
      const al = a.toLowerCase();
      return al.indexOf(n)>-1 || n.indexOf(al)>-1;
    });
  }

  function buildMedicationOrderText(patient, medId, clinicianName){
    const m = MEDICATIONS[medId];
    const who = clinicianName || '(ordering provider not specified)';
    const allergyHit = patientHasAllergyMatch(patient, m.allergyFlag);
    let text = 'ORDER: '+m.label+'\nCLASS: '+m.class+'\nINDICATION: '+(m.indication||'—')+'\nORDERING PROVIDER: '+who+'\n\n';
    if (allergyHit){
      text += '\u26A0 ALLERGY ALERT: This order falls in a class ('+m.allergyFlag+') that may conflict with this patient\u2019s documented allergies ('+patient.allergies.join(', ')+'). Verify before administration.\n\n';
    }
    text += 'Order reviewed and verified by pharmacy. '+(m.prn ? 'Available for administration per the PRN parameters above.' : 'Added to the active medication administration record (MAR).');
    return { text: text, critical: allergyHit };
  }

  function buildCustomMedicationOrderText(patient, medData, clinicianName){
    const who = clinicianName || '(ordering provider not specified)';
    const allergyHit = patientHasAllergyMatch(patient, medData.drug);
    let text = 'ORDER (custom-entered): '+medData.label+'\nORDERING PROVIDER: '+who+'\n\n';
    if (allergyHit){
      text += '\u26A0 ALLERGY ALERT: Compare this medication name against the patient\u2019s documented allergies ('+patient.allergies.join(', ')+') before administration.\n\n';
    }
    text += 'Order reviewed and verified by pharmacy. '+(medData.prn ? 'Available for administration per the PRN parameters above.' : 'Added to the active medication administration record (MAR).');
    return { text: text, critical: allergyHit };
  }

  /* ---------------------------------------------------------------
     PATIENT PANEL — 20 fictional inpatient cases spanning core PA
     rotation content. Every value here is invented for teaching
     purposes. Admission dates are computed relative to "today" so
     the board always looks current.
  --------------------------------------------------------------- */
  function daysAgo(n){ return Date.now() - n*86400000; }
  /* ---------------------------------------------------------------
     PATIENT DATA
     The built-in roster lives only in PATIENTS_FALLBACK below (plain JS,
     so admitAt can use daysAgo(N) and stay relative to today). There is
     no separate patient JSON file.
  --------------------------------------------------------------- */
  let PATIENTS = [];

  const PATIENTS_FALLBACK = [
  { id:'p01', last:'Whitfield', first:'Eleanor', mrn:'TR-100234', dob:'1948-03-22', sex:'F', room:'4102',
    admitAt:daysAgo(2), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Worsening shortness of breath and leg swelling x5 days',
    allergies:['NKDA'], problemList:['HFrEF (EF ~30%)','Paroxysmal atrial fibrillation','Hypertension','CKD stage 3'],
    homeMeds:['Furosemide 40 mg PO daily','Metoprolol succinate 50 mg PO daily','Lisinopril 10 mg PO daily','Apixaban 5 mg PO BID'],
    vitals:{temp:98.2,hr:96,bp:'148/88',rr:24,spo2:91,pain:1},
    labProfile:{bnp:1450, na:129, cr:1.5, bun:32, troponin:0.06, wbc:8.1},
    imagingFindings:{ cxr:{findings:'Cardiomegaly with bilateral perihilar haziness, interstitial edema, and small bilateral pleural effusions.', impression:'Findings consistent with acute pulmonary edema / decompensated heart failure.'},
      tte:{findings:'Left ventricle is moderately to severely dilated with an estimated ejection fraction of 30%. Global hypokinesis. Mild functional mitral regurgitation.', impression:'Reduced left ventricular ejection fraction (~30%), unchanged from a prior study.'} },
    seedHP:{ cc:'Worsening dyspnea and bilateral leg swelling for 5 days.',
      hpi:'78-year-old woman with HFrEF (EF 30%), atrial fibrillation, and hypertension presents with progressive dyspnea on exertion, orthopnea, and bilateral lower-extremity edema over 5 days. Reports missing several furosemide doses and a high-sodium meal at a family gathering. Denies chest pain, fever, or cough.',
      pmh:'HFrEF (EF 30%); paroxysmal atrial fibrillation on apixaban; hypertension; CKD stage 3 (baseline Cr ~1.3).',
      psh:'Cholecystectomy (2005).',
      meds:'Furosemide 40 mg daily; metoprolol succinate 50 mg daily; lisinopril 10 mg daily; apixaban 5 mg BID.',
      allergies:'NKDA.', fhx:'Father — MI at age 70. Mother — hypertension.',
      shx:'Lives with spouse, independent with ADLs. Former smoker, quit 20 years ago (30 pack-year history). No alcohol or illicit drug use.',
      ros:'Positive for dyspnea, orthopnea, leg swelling, ~4 lb weight gain. Negative for chest pain, fever, cough, or palpitations.',
      pe:'SpO2 91% RA, improved to 95% on 2L NC. JVD to the angle of the jaw. Bibasilar crackles halfway up posteriorly. Irregularly irregular rhythm, no murmur. 2+ pitting edema to the knees bilaterally. Abdomen soft, nontender.',
      studies:'BNP 1450, Na 129, Cr 1.5 (baseline 1.3), troponin 0.06 (flat on trend). CXR with pulmonary edema and small effusions. TTE with EF ~30%, unchanged from prior.',
      assessment:'1) Acute decompensated HFrEF, likely dietary indiscretion and medication nonadherence. 2) Hyponatremia, dilutional/hypervolemic. 3) Acute-on-chronic kidney disease, likely cardiorenal. 4) Paroxysmal AF, rate-controlled, anticoagulated.',
      plan:'1) IV diuresis with strict I/Os and daily weights, transition to oral once euvolemic. 2) Sodium/fluid restriction. 3) Daily BMP; hold lisinopril while creatinine elevated. 4) Continue metoprolol and apixaban. 5) Telemetry. 6) Cardiology following. 7) Heart-failure self-management education before discharge.' } },

  { id:'p02', last:'Boykin', first:'Harold', mrn:'TR-100241', dob:'1960-07-09', sex:'M', room:'4104',
    admitAt:daysAgo(1), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Increased shortness of breath and productive cough x3 days',
    allergies:['NKDA'], problemList:['COPD (GOLD stage III)','Hypertension','20 pack-year former smoker'],
    homeMeds:['Tiotropium inhaler daily','Albuterol/ipratropium nebulizer PRN','Amlodipine 5 mg PO daily'],
    vitals:{temp:99.1,hr:104,bp:'138/84',rr:26,spo2:88,pain:0},
    labProfile:{wbc:11.8, ph:7.32, pco2:58, po2:68, hco3:30},
    imagingFindings:{ cxr:{findings:'Hyperinflated lungs with flattened diaphragms and increased retrosternal air space. No focal consolidation or effusion.', impression:'Findings consistent with COPD; no acute infiltrate.'} },
    seedHP:{ cc:'Increased dyspnea, cough, and sputum production for 3 days.',
      hpi:'66-year-old man with severe COPD presents with a 3-day increase in dyspnea, cough, and thicker/darker sputum, similar to prior exacerbations. Using rescue inhaler every 2 hours without relief. No fever, chest pain, or hemoptysis. No sick contacts.',
      pmh:'COPD GOLD stage III (baseline home O2 not required); hypertension.', psh:'None.',
      meds:'Tiotropium daily; albuterol/ipratropium nebulizer PRN; amlodipine 5 mg daily.',
      allergies:'NKDA.', fhx:'Father died of lung cancer.', shx:'40 pack-year smoking history, quit 5 years ago. Works as a retired machinist. Denies alcohol/drug use.',
      ros:'Positive for dyspnea, cough, increased sputum. Negative for fever, chest pain, hemoptysis, leg swelling.',
      pe:'Using accessory muscles of respiration, speaking in short sentences. Diffuse expiratory wheezes and prolonged expiratory phase bilaterally. No focal crackles. No peripheral edema.',
      studies:'ABG: pH 7.32, pCO2 58, pO2 68 on room air, HCO3 30 (chronic compensation with acute worsening). WBC mildly elevated at 11.8. CXR with hyperinflation, no infiltrate.',
      assessment:'1) Acute COPD exacerbation with acute-on-chronic hypercapnic respiratory failure. 2) Hypertension, stable.',
      plan:'1) Supplemental O2 titrated to SpO2 88–92%. 2) Scheduled nebulized albuterol/ipratropium. 3) Systemic corticosteroids (prednisone taper). 4) Empiric azithromycin given change in sputum character. 5) Repeat ABG after initial treatment; consider BiPAP if worsening. 6) Continue home antihypertensive. 7) Smoking-cessation counseling reinforced, pulmonary rehab referral at discharge.' } },

  { id:'p03', last:'Ferreira', first:'Marisol', mrn:'TR-100255', dob:'1972-11-02', sex:'F', room:'4108',
    admitAt:daysAgo(1), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Fever, productive cough, and pleuritic chest pain x4 days',
    allergies:['Sulfa — hives'], problemList:['Type 2 diabetes mellitus','Obesity'],
    homeMeds:['Metformin 1000 mg PO BID','Empagliflozin 10 mg PO daily'],
    vitals:{temp:102.4,hr:112,bp:'104/68',rr:24,spo2:90,pain:5},
    labProfile:{wbc:15.4, lactate:1.8, glu:188},
    labTextProfile:{ bloodcx:'Pending — no growth to date on either bottle set. Final results in 5 days if no growth.' },
    imagingFindings:{ cxr:{findings:'Dense right lower lobe consolidation with air bronchograms. No effusion.', impression:'Right lower lobe pneumonia.'} },
    seedHP:{ cc:'Fever, cough, and right-sided pleuritic chest pain for 4 days.',
      hpi:'54-year-old woman with type 2 diabetes presents with 4 days of fever, productive cough with rust-colored sputum, and right-sided pleuritic chest pain, now with worsening dyspnea. No recent travel or sick contacts.',
      pmh:'Type 2 diabetes mellitus; obesity.', psh:'C-section x2.',
      meds:'Metformin 1000 mg BID; empagliflozin 10 mg daily.', allergies:'Sulfa drugs — hives.',
      fhx:'Mother — type 2 diabetes.', shx:'Works as a school administrator, lives with family. Never smoker, occasional alcohol use.',
      ros:'Positive for fever, chills, productive cough, pleuritic chest pain, dyspnea. Negative for hemoptysis, leg swelling, sick contacts.',
      pe:'Febrile to 102.4F, tachycardic, tachypneic, SpO2 90% RA. Dullness to percussion and bronchial breath sounds with crackles at the right base. No accessory muscle use at rest.',
      studies:'WBC 15.4 with left shift. Lactate mildly elevated at 1.8. CXR with right lower lobe consolidation. Blood cultures pending.',
      assessment:'1) Community-acquired pneumonia, right lower lobe, moderate severity. 2) Type 2 diabetes, hyperglycemic in the setting of acute illness.',
      plan:'1) Empiric ceftriaxone plus azithromycin (avoiding sulfa-based agents given allergy); narrow per culture data. 2) Supplemental O2 to maintain SpO2 >92%. 3) IV fluids as needed. 4) Continue home metformin/empagliflozin once tolerating oral intake and renal function confirmed stable; hold if hypoxic/hypotensive per SGLT2 sick-day guidance. 5) Blood cultures and sputum culture pending, trend WBC/lactate. 6) Incentive spirometry, early mobilization.' } },

  { id:'p04', last:'Brooks', first:'Tyler', mrn:'TR-100262', dob:'2004-01-30', sex:'M', room:'4210',
    admitAt:daysAgo(1), attending:'Dr. Samuel Okafor', team:'Surgery', codeStatus:'Full Code',
    chiefComplaint:'Periumbilical pain migrating to the right lower quadrant x1 day',
    allergies:['NKDA'], problemList:[], homeMeds:[],
    vitals:{temp:100.6,hr:98,bp:'126/78',rr:18,spo2:98,pain:7},
    labProfile:{wbc:13.9},
    imagingFindings:{ ctAbdPelvis:{findings:'The appendix is dilated to 11 mm with wall thickening, surrounding fat stranding, and a small appendicolith at its base. No free air or drainable abscess.', impression:'Findings consistent with acute appendicitis.'} },
    seedHP:{ cc:'Abdominal pain migrating to the right lower quadrant, 1 day.',
      hpi:'22-year-old man presents with 24 hours of periumbilical pain that migrated to the right lower quadrant, associated with anorexia, nausea, and one episode of emesis. Denies diarrhea, dysuria, or fever until this morning.',
      pmh:'None.', psh:'None.', meds:'None.', allergies:'NKDA.', fhx:'Noncontributory.',
      shx:'College student, lives in a dorm. No tobacco, occasional alcohol, no illicit drug use.',
      ros:'Positive for abdominal pain, anorexia, nausea, subjective fever. Negative for diarrhea, dysuria, hematuria.',
      pe:'Low-grade fever. Abdomen with focal tenderness and guarding at McBurney point, positive rebound tenderness, positive psoas sign. No peritonitis. Normal external genitalia exam, no hernia.',
      studies:'WBC 13.9 with neutrophil predominance. CT abdomen/pelvis with dilated, thickened appendix and appendicolith, consistent with acute appendicitis.',
      assessment:'1) Acute, uncomplicated appendicitis.',
      plan:'1) NPO, IV fluids. 2) Preoperative antibiotics (ceftriaxone/metronidazole). 3) Consent for laparoscopic appendectomy, surgery to proceed today. 4) Analgesia and antiemetics as needed. 5) Postoperative diet advancement and discharge planning once tolerating oral intake with adequate pain control.' } },

  { id:'p05', last:'Nguyen', first:'Ashley', mrn:'TR-100270', dob:'2007-05-14', sex:'F', room:'4212',
    admitAt:daysAgo(1), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Nausea, vomiting, and abdominal pain x2 days with known type 1 diabetes',
    allergies:['NKDA'], problemList:['Type 1 diabetes mellitus'],
    homeMeds:['Insulin glargine 18 units nightly','Insulin lispro sliding scale with meals'],
    vitals:{temp:99.0,hr:118,bp:'102/64',rr:26,spo2:97,pain:6},
    labProfile:{glu:512, k:5.6, hco3:11, ph:7.18, pco2:22, na:133, uasg:1.030, uaketones:4, uaglucose:5, uablood:0, uaprotein:0, ualeukest:0, uanitrites:0},
    seedHP:{ cc:'Nausea, vomiting, and diffuse abdominal pain for 2 days.',
      hpi:'19-year-old woman with type 1 diabetes presents with 2 days of nausea, vomiting, and diffuse abdominal pain. Ran out of insulin glargine 3 days ago and has not been able to refill it. Reports polyuria and polydipsia. No fever, diarrhea, or sick contacts.',
      pmh:'Type 1 diabetes mellitus, diagnosed age 12.', psh:'None.',
      meds:'Insulin glargine 18 units nightly (lapsed x3 days); insulin lispro sliding scale.', allergies:'NKDA.',
      fhx:'Mother — type 1 diabetes.', shx:'College student, lives with roommates. No tobacco, alcohol, or illicit drug use.',
      ros:'Positive for polyuria, polydipsia, nausea, vomiting, abdominal pain, fatigue. Negative for fever, diarrhea, dysuria.',
      pe:'Tachycardic, tachypneic with deep Kussmaul respirations, fruity breath odor. Mucous membranes dry. Diffuse mild abdominal tenderness without rebound or guarding. Alert and oriented x4.',
      studies:'Glucose 512, K 5.6, HCO3 11, VBG pH 7.18/pCO2 22 (with anion gap markedly elevated). UA with large ketones and glucosuria.',
      assessment:'1) Diabetic ketoacidosis, precipitated by insulin nonadherence (lapsed prescription). 2) Type 1 diabetes mellitus.',
      plan:'1) IV isotonic fluids per DKA protocol. 2) IV insulin infusion with hourly glucose checks and q2-4h BMP until anion gap closes. 3) Potassium repletion once K trends toward normal range with insulin therapy; monitor closely given initial hyperkalemia from acidosis/insulin deficiency. 4) Transition to subcutaneous insulin once anion gap closed and tolerating oral intake, with overlap dosing. 5) Diabetes education and prescription-access/social work referral prior to discharge to prevent recurrence. 6) Monitor for cerebral edema symptoms given age.' } },

  { id:'p06', last:'Ruiz', first:'Constance', mrn:'TR-100281', dob:'1953-09-18', sex:'F', room:'4110',
    admitAt:daysAgo(2), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Fever, chills, and flank pain x2 days',
    allergies:['NKDA'], problemList:['Hypertension','Baseline CKD stage 2'],
    homeMeds:['Amlodipine 10 mg PO daily'],
    vitals:{temp:102.9,hr:114,bp:'96/58',rr:22,spo2:96,pain:6},
    labProfile:{wbc:16.2, cr:1.4, lactate:2.4, uacolor:2, uaclarity:2, ualeukest:3, uanitrites:1, uawbc:100, uarbc:3, uabacteria:2},
    labTextProfile:{ urinecx:'Preliminary at 24h: >100,000 CFU/mL Gram-negative rods, growth consistent with E. coli; final identification and sensitivities pending.',
      bloodcx:'Preliminary at 12h: Gram-negative rods in 2 of 2 bottle sets, pending final speciation and sensitivities.' },
    imagingFindings:{ ctAbdPelvis:{findings:'Mild right-sided hydronephrosis with perinephric fat stranding. No discrete renal or perinephric abscess. No obstructing calculus identified.', impression:'Findings consistent with acute pyelonephritis; no abscess or obstructing stone.'} },
    seedHP:{ cc:'Fever, chills, and right flank pain for 2 days.',
      hpi:'71-year-old woman presents with 2 days of fever, rigors, right flank pain, and dysuria. Now with lightheadedness and decreased oral intake. No prior similar episodes.',
      pmh:'Hypertension; CKD stage 2 (baseline Cr ~1.1).', psh:'Total abdominal hysterectomy.',
      meds:'Amlodipine 10 mg daily.', allergies:'NKDA.', fhx:'Noncontributory.',
      shx:'Lives alone, independent with ADLs. Never smoker, no alcohol use.',
      ros:'Positive for fever, chills, flank pain, dysuria, urinary frequency. Negative for vaginal discharge, hematuria, abdominal pain.',
      pe:'Febrile, tachycardic, hypotensive to 96/58. Right costovertebral angle tenderness. Abdomen soft, mild suprapubic tenderness. No peritoneal signs.',
      studies:'WBC 16.2, creatinine 1.4 (above baseline), lactate 2.4. UA grossly infected. CT abdomen/pelvis with right hydronephrosis and perinephric stranding, no abscess. Urine and blood cultures pending, preliminary growth of Gram-negative rods.',
      assessment:'1) Acute pyelonephritis with sepsis (SIRS criteria met, likely urinary source). 2) Acute kidney injury, likely pre-renal/septic. 3) Hypertension.',
      plan:'1) IV isotonic fluid resuscitation. 2) Empiric IV ceftriaxone, narrow once culture/sensitivities finalize. 3) Serial lactate and vitals to assess response, escalate to ICU if hemodynamic instability persists. 4) Trend renal function; hold amlodipine while hypotensive. 5) Repeat imaging if not clinically improving to rule out abscess. 6) Urology referral if obstruction develops.' } },

  { id:'p07', last:'Delgado', first:'Rosa', mrn:'TR-100290', dob:'1980-02-11', sex:'F', room:'4214',
    admitAt:daysAgo(1), attending:'Dr. Samuel Okafor', team:'Surgery', codeStatus:'Full Code',
    chiefComplaint:'Right upper quadrant abdominal pain after meals x2 days, worse today',
    allergies:['NKDA'], problemList:['Obesity'], homeMeds:[],
    vitals:{temp:100.8,hr:102,bp:'132/80',rr:18,spo2:98,pain:7},
    labProfile:{wbc:12.5, alkphos:165, tbili:1.4, ast:58, alt:64},
    imagingFindings:{ usRuq:{findings:'Gallbladder wall is thickened to 5 mm with pericholecystic fluid and multiple mobile echogenic gallstones. Sonographic Murphy sign positive. Common bile duct is normal in caliber at 4 mm.', impression:'Findings consistent with acute cholecystitis; no evidence of choledocholithiasis.'} },
    seedHP:{ cc:'Right upper quadrant pain, worsening over 2 days.',
      hpi:'45-year-old woman with a history of recurrent postprandial right upper quadrant pain presents with 2 days of constant, worsening right upper quadrant pain radiating to the right shoulder blade, now with fever and one episode of vomiting. Pain no longer resolves as it has in the past.',
      pmh:'Obesity; recurrent biliary colic (not previously worked up).', psh:'None.', meds:'None.', allergies:'NKDA.',
      fhx:'Mother — gallstones, cholecystectomy.', shx:'Works as a nurse. No tobacco, occasional alcohol use.',
      ros:'Positive for right upper quadrant pain, fever, nausea, vomiting. Negative for jaundice, dark urine, pale stools, diarrhea.',
      pe:'Low-grade fever, tachycardic. Right upper quadrant tenderness with a positive Murphy sign, voluntary guarding. No jaundice. No palpable mass.',
      studies:'WBC 12.5, mild transaminitis, alkaline phosphatase 165, total bilirubin 1.4. RUQ ultrasound with gallbladder wall thickening, pericholecystic fluid, and stones; positive sonographic Murphy sign; no CBD dilation.',
      assessment:'1) Acute cholecystitis. 2) Mild transaminitis, likely reactive to acute cholecystitis rather than choledocholithiasis given normal CBD caliber.',
      plan:'1) NPO, IV fluids, analgesia, and antiemetics. 2) IV antibiotics (ceftriaxone/metronidazole). 3) Surgery consulted for laparoscopic cholecystectomy, likely within 24–72 hours. 4) Trend liver enzymes and bilirubin; repeat imaging/MRCP if rising or CBD dilation develops. 5) Postoperative diet advancement and discharge planning.' } },

  { id:'p08', last:'Simmons', first:'Walter', mrn:'TR-100305', dob:'1965-06-27', sex:'M', room:'4118',
    admitAt:daysAgo(1), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Vomiting blood x1 episode this morning',
    allergies:['NKDA'], problemList:['Cirrhosis (alcohol-associated)','Esophageal varices (known, prior banding)'],
    homeMeds:['Propranolol 20 mg PO BID','Spironolactone 100 mg PO daily','Lactulose 30 mL PO TID'],
    vitals:{temp:98.4,hr:110,bp:'92/58',rr:20,spo2:97,pain:2},
    labProfile:{hgb:7.8, plt:88, inr:1.6, albumin:2.6, tbili:2.8, ast:96, alt:58, bun:28},
    procedureNotes:{ egd:'Upper endoscopy revealed grade II esophageal varices in the distal esophagus with stigmata of recent bleeding (adherent clot); no active spurting at the time of exam. Endoscopic band ligation was performed on 4 varices with good hemostasis. Stomach and duodenum were otherwise unremarkable.' },
    seedHP:{ cc:'One episode of hematemesis this morning.',
      hpi:'61-year-old man with known alcohol-associated cirrhosis and prior variceal banding presents after one large-volume episode of bright red hematemesis this morning, associated with lightheadedness. Reports 2 days of dark, tarry stools preceding this episode. Denies recent NSAID use; admits to ongoing alcohol use.',
      pmh:'Cirrhosis (alcohol-associated), Child-Pugh class B; known esophageal varices, prior banding 1 year ago; ascites (intermittent).', psh:'None.',
      meds:'Propranolol 20 mg BID; spironolactone 100 mg daily; lactulose 30 mL TID.', allergies:'NKDA.',
      fhx:'Noncontributory.', shx:'Ongoing heavy alcohol use (~6 drinks/day); denies illicit drug use; former smoker.',
      ros:'Positive for hematemesis, melena, lightheadedness. Negative for abdominal pain, fever.',
      pe:'Tachycardic, borderline hypotensive, orthostatic. Scleral icterus. Spider angiomata on chest. Abdomen mildly distended with shifting dullness, nontender. No asterixis. Guaiac-positive dark stool on rectal exam.',
      studies:'Hgb 7.8 (down from a prior baseline ~11), platelets 88, INR 1.6, albumin 2.6, total bilirubin 2.8, transaminases mildly elevated. Type & screen sent.',
      assessment:'1) Upper gastrointestinal bleeding, most consistent with variceal hemorrhage given known cirrhosis and varices. 2) Cirrhosis with portal hypertension, decompensated (variceal bleed). 3) Coagulopathy of liver disease.',
      plan:'1) Two large-bore IVs, type & crossmatch, transfuse packed red cells to a goal Hgb ~7–8. 2) IV octreotide infusion and IV ceftriaxone for SBP prophylaxis. 3) Urgent GI consultation for EGD with likely band ligation. 4) Correct coagulopathy per GI/hepatology recommendation. 5) Continue lactulose, monitor for hepatic encephalopathy. 6) Alcohol use counseling and social work involvement; consider addiction medicine consult.' } },

  { id:'p09', last:'Oduya', first:'James', mrn:'TR-100311', dob:'1956-12-05', sex:'M', room:'4220',
    admitAt:daysAgo(1), attending:'Dr. Renata Kowalski', team:'Neurology', codeStatus:'Full Code',
    chiefComplaint:'Sudden right-sided weakness and slurred speech, onset 2 hours ago',
    allergies:['NKDA'], problemList:['Hypertension','Hyperlipidemia'],
    homeMeds:['Amlodipine 5 mg PO daily','Atorvastatin 40 mg PO daily'],
    vitals:{temp:98.6,hr:88,bp:'176/98',rr:16,spo2:97,pain:0},
    labProfile:{hba1c:6.8, glu:110},
    imagingFindings:{ ctHead:{findings:'No acute hemorrhage. Subtle loss of gray-white differentiation and effacement of sulci in the left MCA territory, without established infarct or mass effect.', impression:'Subtle early ischemic changes in the left MCA territory; no hemorrhage. Findings are consistent with hyperacute ischemic stroke — clinical correlation and follow-up imaging recommended.'} },
    seedHP:{ cc:'Sudden right-sided weakness and slurred speech, onset 2 hours prior to arrival.',
      hpi:'70-year-old man with hypertension and hyperlipidemia was last known well 2 hours prior to arrival, then found by his spouse with right facial droop, right arm and leg weakness, and slurred speech. No witnessed trauma or seizure activity. Brought in immediately by EMS; within the thrombolytic window on arrival.',
      pmh:'Hypertension; hyperlipidemia.', psh:'None.', meds:'Amlodipine 5 mg daily; atorvastatin 40 mg daily.', allergies:'NKDA.',
      fhx:'Father — stroke at age 75.', shx:'Retired, lives with spouse. Former smoker (quit 15 years ago), occasional alcohol use.',
      ros:'Unable to fully assess given expressive difficulty; positive for weakness and speech change per collateral history. Negative for headache, seizure, trauma per bystander report.',
      pe:'NIHSS assessed at bedside: right facial droop, right arm drift, right leg drift, dysarthria, mild expressive aphasia (composite score in the moderate range). Pupils equal and reactive. No neglect.',
      studies:'Glucose 110, HbA1c 6.8 (previously undiagnosed prediabetes/early diabetes). CT head without acute hemorrhage; subtle early ischemic changes in the left MCA territory.',
      assessment:'1) Acute ischemic stroke, left MCA territory, within the thrombolytic and thrombectomy window. 2) Hypertension, permissively elevated in the acute stroke setting. 3) Newly identified impaired glucose tolerance (HbA1c 6.8).',
      plan:'1) IV thrombolysis per protocol given time-of-onset and imaging eligibility, after confirming no contraindications. 2) CT angiogram to assess for large-vessel occlusion and thrombectomy candidacy. 3) Permissive hypertension per acute stroke parameters; avoid aggressive BP lowering acutely. 4) Neuro checks and NIHSS q1h initially. 5) Swallow evaluation before oral intake. 6) Start statin/antiplatelet per neurology once post-tPA window has passed; outpatient diabetes workup.' } },

  { id:'p10', last:'Park', first:'Linda', mrn:'TR-100322', dob:'1968-04-19', sex:'F', room:'4106',
    admitAt:daysAgo(1), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Substernal chest pressure x3 hours, radiating to the left arm',
    allergies:['NKDA'], problemList:['Hyperlipidemia','Type 2 diabetes mellitus'],
    homeMeds:['Metformin 1000 mg PO BID','Rosuvastatin 20 mg PO daily'],
    vitals:{temp:98.0,hr:92,bp:'146/90',rr:18,spo2:97,pain:6},
    labProfile:{troponin:0.85, bnp:210, ldl:142, hdl:38, tg:210},
    imagingFindings:{ ekg:{tracing:{pattern:'antTwi'}, findings:'Normal sinus rhythm. T-wave inversions in leads V2–V4, no ST-segment elevation. No prior EKG available for comparison.', impression:'T-wave inversions in the anterior leads without ST elevation; correlate with troponin trend, concerning for NSTEMI.'} },
    seedHP:{ cc:'Substernal chest pressure radiating to the left arm, 3 hours.',
      hpi:'58-year-old woman with hyperlipidemia and type 2 diabetes presents with 3 hours of substernal chest pressure radiating to the left arm, associated with diaphoresis and nausea, that began at rest while watching television. No relief with rest.',
      pmh:'Hyperlipidemia; type 2 diabetes mellitus.', psh:'None.', meds:'Metformin 1000 mg BID; rosuvastatin 20 mg daily.', allergies:'NKDA.',
      fhx:'Father — MI at age 60. Sister — coronary stent at age 55.', shx:'Works as an accountant. Never smoker, no alcohol use.',
      ros:'Positive for chest pressure, diaphoresis, nausea. Negative for shortness of breath at rest, palpitations, syncope.',
      pe:'Diaphoretic, uncomfortable-appearing. Cardiac exam regular rate and rhythm, no murmur, no rub. Lungs clear. No peripheral edema.',
      studies:'Troponin 0.85 and trending upward on repeat, no prior baseline available. BNP mildly elevated at 210. LDL 142. EKG with anterior T-wave inversions, no ST elevation.',
      assessment:'1) NSTEMI (Non-ST-elevation myocardial infarction). 2) Hyperlipidemia, poorly controlled (LDL 142). 3) Type 2 diabetes mellitus.',
      plan:'1) Dual antiplatelet therapy (aspirin plus a P2Y12 inhibitor), anticoagulation per ACS protocol. 2) High-intensity statin, continue home rosuvastatin (uptitrate). 3) Beta-blocker if no contraindication. 4) Cardiology consulted for risk stratification and likely coronary angiography. 5) Serial troponins and EKGs. 6) Hold metformin pending possible contrast administration; monitor glucose. 7) Telemetry monitoring.' } },

  { id:'p11', last:'Webb', first:'Marcus', mrn:'TR-100330', dob:'1990-08-08', sex:'M', room:'4216',
    admitAt:daysAgo(2), attending:'Dr. Samuel Okafor', team:'Medicine B', codeStatus:'Full Code',
    chiefComplaint:'Redness and swelling of the left foot, worsening x4 days',
    allergies:['NKDA'], problemList:['Type 2 diabetes mellitus, poorly controlled'],
    homeMeds:['Metformin 1000 mg PO BID','Glipizide 10 mg PO daily'],
    vitals:{temp:100.9,hr:98,bp:'134/82',rr:18,spo2:98,pain:5},
    labProfile:{wbc:13.1, glu:240, hba1c:9.8},
    imagingFindings:{ xrExtremity:{findings:'Diffuse soft tissue swelling of the dorsal and plantar foot without periosteal reaction, cortical destruction, or gas within the soft tissues.', impression:'Soft tissue swelling consistent with cellulitis; no radiographic evidence of osteomyelitis at this time.'} },
    seedHP:{ cc:'Redness, warmth, and swelling of the left foot for 4 days.',
      hpi:'34-year-old man with poorly controlled type 2 diabetes presents with 4 days of progressive redness, warmth, and swelling of the left foot beginning at a small blister on the plantar surface. Now with fever and increasing pain. No penetrating trauma recalled.',
      pmh:'Type 2 diabetes mellitus, poorly controlled (last known HbA1c >9).', psh:'None.', meds:'Metformin 1000 mg BID; glipizide 10 mg daily.', allergies:'NKDA.',
      fhx:'Father — type 2 diabetes, below-knee amputation.', shx:'Works in a warehouse. Never smoker, occasional alcohol use.',
      ros:'Positive for foot redness, swelling, fever, pain. Negative for numbness (though reports baseline decreased sensation), red streaking above the ankle, chills.',
      pe:'Febrile. Left foot with well-demarcated erythema and warmth over the dorsum extending to the mid-foot, mild induration, small plantar ulceration with serous drainage, no fluctuance or crepitus. Decreased monofilament sensation bilaterally. Palpable dorsalis pedis pulse.',
      studies:'WBC 13.1, glucose 240, HbA1c 9.8. Foot x-ray with soft tissue swelling, no osteomyelitis or gas.',
      assessment:'1) Cellulitis of the left foot in the setting of diabetic neuropathy and a plantar ulcer, no current radiographic evidence of osteomyelitis. 2) Type 2 diabetes mellitus, poorly controlled.',
      plan:'1) IV antibiotics with coverage for skin/soft-tissue flora (e.g., vancomycin plus piperacillin-tazobactam given diabetic foot infection risk), narrow based on wound culture. 2) Wound care and podiatry/surgery consultation to assess for debridement. 3) Elevate extremity, offload pressure. 4) Improve glycemic control (basal-bolus insulin during admission), diabetes education. 5) Monitor for escalation (repeat imaging or MRI if concern for osteomyelitis develops). 6) Vascular assessment given neuropathy and infection risk.' } },

  { id:'p12', last:'Carter', first:'Destiny', mrn:'TR-100341', dob:'2002-10-25', sex:'F', room:'4108B',
    admitAt:daysAgo(1), attending:'Dr. Renata Kowalski', team:'Medicine B', codeStatus:'Full Code',
    chiefComplaint:'Shortness of breath and wheezing x1 day',
    allergies:['NKDA'], problemList:['Asthma, moderate persistent'],
    homeMeds:['Fluticasone/salmeterol inhaler BID','Albuterol inhaler PRN'],
    vitals:{temp:98.7,hr:108,bp:'118/72',rr:26,spo2:93,pain:0},
    labProfile:{ph:7.46, pco2:30, po2:88, wbc:8.4},
    imagingFindings:{ cxr:{findings:'Hyperinflated lungs without focal consolidation, effusion, or pneumothorax.', impression:'Findings consistent with asthma exacerbation; no acute infiltrate.'} },
    seedHP:{ cc:'Progressive shortness of breath and wheezing, 1 day.',
      hpi:'24-year-old woman with moderate persistent asthma presents with 1 day of worsening shortness of breath, wheeze, and chest tightness following an upper respiratory illness. Using albuterol every 2 hours with only brief relief. No fever.',
      pmh:'Moderate persistent asthma, prior one hospitalization 3 years ago, no prior intubation.', psh:'None.',
      meds:'Fluticasone/salmeterol BID; albuterol PRN.', allergies:'NKDA.', fhx:'Mother — asthma. Brother — eczema.',
      shx:'Works as a barista. Never smoker, occasional alcohol use, denies illicit drugs. Cat at home.',
      ros:'Positive for dyspnea, wheeze, chest tightness, recent congestion/sore throat. Negative for fever, hemoptysis, leg swelling.',
      pe:'Tachypneic, using mild accessory muscles. Diffuse expiratory wheezing bilaterally with a prolonged expiratory phase; moves air adequately without silent chest. Speaking in full sentences with effort.',
      studies:'VBG with mild respiratory alkalosis (pH 7.46, pCO2 30), pO2 88. CXR with hyperinflation, no infiltrate.',
      assessment:'1) Acute moderate asthma exacerbation, likely viral trigger.',
      plan:'1) Continuous then scheduled nebulized albuterol/ipratropium. 2) Systemic corticosteroids (oral prednisone). 3) Supplemental oxygen to maintain SpO2 >92%. 4) Monitor peak flow and work of breathing closely; escalate to ICU/consider BiPAP if fatigue or rising pCO2. 5) Continue home controller inhaler, reinforce inhaler technique and asthma action plan before discharge. 6) Consider allergy/pulmonology follow-up.' } },

  { id:'p13', last:"O'Malley", first:'Kevin', mrn:'TR-100352', dob:'1979-01-17', sex:'M', room:'4218',
    admitAt:daysAgo(1), attending:'Dr. Samuel Okafor', team:'Surgery', codeStatus:'Full Code',
    chiefComplaint:'Severe epigastric pain radiating to the back x1 day',
    allergies:['NKDA'], problemList:['Gallstones (known, asymptomatic)'], homeMeds:[],
    vitals:{temp:100.3,hr:108,bp:'128/78',rr:20,spo2:97,pain:8},
    labProfile:{lipase:1250, ast:78, alt:92, tbili:1.8, wbc:12.9, glu:142},
    imagingFindings:{ usRuq:{findings:'Multiple gallstones present within a non-distended gallbladder without wall thickening. Common bile duct is normal in caliber. Pancreas is not well visualized due to overlying bowel gas.', impression:'Cholelithiasis without evidence of acute cholecystitis or ductal dilation.'},
      ctAbdPelvis:{findings:'Peripancreatic fat stranding and mild pancreatic edema without discrete fluid collection, necrosis, or abscess.', impression:'Findings consistent with acute interstitial pancreatitis; no evidence of necrotizing pancreatitis.'} },
    seedHP:{ cc:'Severe epigastric pain radiating to the back, 1 day.',
      hpi:'47-year-old man with known asymptomatic gallstones presents with 1 day of severe, constant epigastric pain radiating straight through to the back, associated with nausea and repeated vomiting, worse after a large fatty meal yesterday. Denies significant alcohol use.',
      pmh:'Cholelithiasis (known, previously asymptomatic).', psh:'None.', meds:'None.', allergies:'NKDA.',
      fhx:'Mother — gallstones.', shx:'Works in construction. Occasional alcohol use (~2 drinks/week), denies heavy use. Never smoker.',
      ros:'Positive for epigastric pain, back radiation, nausea, vomiting. Negative for fever until today, jaundice, dark urine, hematemesis.',
      pe:'Low-grade fever, tachycardic. Epigastric tenderness to palpation without rebound or guarding; abdomen mildly distended, hypoactive bowel sounds. No jaundice.',
      studies:'Lipase markedly elevated at 1250. Mild transaminitis, total bilirubin 1.8. WBC 12.9. RUQ ultrasound with gallstones, no CBD dilation. CT abdomen/pelvis with peripancreatic stranding, no necrosis.',
      assessment:'1) Acute gallstone (biliary) pancreatitis, interstitial (non-necrotizing) by imaging, mild-to-moderate severity.',
      plan:'1) Aggressive IV isotonic fluid resuscitation. 2) NPO initially, advance diet as tolerated once pain and nausea improve. 3) Analgesia and antiemetics. 4) Surgery to evaluate for cholecystectomy during this admission once pancreatitis clinically improving, given gallstone etiology. 5) Trend lipase, liver enzymes, and inflammatory markers; monitor for signs of necrotizing pancreatitis or organ dysfunction. 6) Alcohol history reviewed and noncontributory to this episode.' } },

  { id:'p14', last:'Thompson', first:'Grace', mrn:'TR-100363', dob:'1963-03-02', sex:'F', room:'4112',
    admitAt:daysAgo(1), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Sudden shortness of breath and right calf pain x1 day',
    allergies:['NKDA'], problemList:['Recent right knee arthroplasty (3 weeks ago)'], homeMeds:['Acetaminophen PRN'],
    vitals:{temp:99.3,hr:118,bp:'108/68',rr:28,spo2:89,pain:4},
    labProfile:{ddimer:3.2, troponin:0.05, bnp:180, po2:65, pco2:32},
    imagingFindings:{ ctChestPE:{findings:'Filling defect within the right main pulmonary artery extending into the right lower lobe segmental branches.', impression:'Acute pulmonary embolism involving the right main and segmental pulmonary arteries.'},
      usDvt:{findings:'Noncompressible, echogenic thrombus within the left popliteal vein with absent Doppler flow. Femoral and common femoral veins are compressible.', impression:'Acute deep venous thrombosis of the left popliteal vein.'} },
    seedHP:{ cc:'Sudden-onset shortness of breath and right calf pain, 1 day.',
      hpi:'63-year-old woman, 3 weeks status post right knee arthroplasty, presents with acute-onset dyspnea and pleuritic chest discomfort that began this morning, along with several days of left calf swelling and pain that she attributed to post-surgical recovery. No hemoptysis.',
      pmh:'Osteoarthritis, status post right total knee arthroplasty 3 weeks ago.', psh:'Right total knee arthroplasty.',
      meds:'Acetaminophen PRN (was not on post-op anticoagulation per report).', allergies:'NKDA.', fhx:'Sister — history of blood clot after pregnancy.',
      shx:'Retired teacher, been largely sedentary since surgery. Never smoker, no alcohol use.',
      ros:'Positive for acute dyspnea, pleuritic chest discomfort, left leg swelling/pain. Negative for hemoptysis, syncope, fever.',
      pe:'Tachycardic, tachypneic, hypoxic (SpO2 89% RA). Right heart strain findings not grossly apparent on exam. Left calf with swelling, warmth, and tenderness, positive Homans sign. Lungs clear to auscultation.',
      studies:'D-dimer markedly elevated at 3.2. Troponin borderline at 0.05, BNP mildly elevated at 180 (suggesting right heart strain). CT chest with acute PE in the right pulmonary artery and segmental branches. Lower extremity Doppler with acute left popliteal DVT.',
      assessment:'1) Acute pulmonary embolism, submassive given mild troponin/BNP elevation without hypotension, provoked by recent orthopedic surgery and immobility. 2) Acute left popliteal DVT, same provoking factor.',
      plan:'1) Therapeutic anticoagulation (heparin drip, transition to a DOAC once stable). 2) Supplemental oxygen. 3) Close monitoring for hemodynamic decompensation given submassive features; discuss with cardiology/pulmonology regarding thrombolysis threshold if the patient deteriorates. 4) Continuous telemetry and serial troponin/BNP. 5) Early mobilization as tolerated once anticoagulated. 6) Extended-duration anticoagulation planning at discharge (minimum 3 months given provoked event) with follow-up.' } },

  { id:'p15', last:'Yang', first:'Robert', mrn:'TR-100374', dob:'1954-05-30', sex:'M', room:'4114',
    admitAt:daysAgo(1), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Fainting episode this morning while standing up',
    allergies:['NKDA'], problemList:['Hypertension','Benign prostatic hyperplasia'],
    homeMeds:['Hydrochlorothiazide 25 mg PO daily','Tamsulosin 0.4 mg PO daily'],
    vitals:{temp:98.1,hr:64,bp:'128/76',rr:16,spo2:98,pain:0},
    labProfile:{troponin:0.01},
    imagingFindings:{ ekg:{tracing:{pattern:'avb1', pr:0.24}, findings:'First-degree AV block (PR interval 240 ms). Normal axis. No ST-T wave abnormality.', impression:'First-degree AV block; otherwise unremarkable EKG.'},
      tte:{findings:'Mild concentric left ventricular hypertrophy. Ejection fraction estimated at 55%. No significant valvular stenosis or regurgitation.', impression:'Mild LVH with preserved ejection fraction; no significant structural abnormality to explain syncope.'} },
    seedHP:{ cc:'Syncopal episode this morning.',
      hpi:'72-year-old man with hypertension and BPH presents after a witnessed syncopal episode this morning while standing up quickly from bed, with rapid return to baseline mental status, no seizure activity, tongue biting, or incontinence. Reports feeling lightheaded briefly beforehand. No chest pain or palpitations preceding the event.',
      pmh:'Hypertension; benign prostatic hyperplasia.', psh:'None.', meds:'Hydrochlorothiazide 25 mg daily; tamsulosin 0.4 mg daily.', allergies:'NKDA.',
      fhx:'Father — pacemaker in his 80s.', shx:'Retired engineer, lives with spouse. Never smoker, occasional alcohol use.',
      ros:'Positive for one syncopal episode, brief presyncope. Negative for chest pain, palpitations, seizure activity, incontinence, head trauma.',
      pe:'Orthostatic vital signs positive (systolic drop >20 mmHg with standing, symptomatic). Cardiac exam regular rate and rhythm, no murmur. Neurologic exam nonfocal.',
      studies:'Troponin normal. EKG with first-degree AV block, otherwise unremarkable. TTE with mild LVH, EF 55%, no significant valvular disease.',
      assessment:'1) Syncope, most consistent with orthostatic hypotension in the setting of hydrochlorothiazide and tamsulosin, low-risk features on initial cardiac workup. 2) First-degree AV block, likely incidental/age-related. 3) Hypertension.',
      plan:'1) Telemetry monitoring overnight to further evaluate for arrhythmia given first-degree AV block. 2) Hold hydrochlorothiazide and reassess blood pressure regimen; consider holding or timing tamsulosin differently. 3) Orthostatic vital sign monitoring, fall-precaution measures. 4) Cardiology to review telemetry and echocardiogram. 5) Outpatient primary care follow-up for blood pressure regimen adjustment.' } },

  { id:'p16', last:'Petrovic', first:'Frank', mrn:'TR-100388', dob:'1975-09-12', sex:'M', room:'4222',
    admitAt:daysAgo(1), attending:'Dr. Renata Kowalski', team:'Medicine B', codeStatus:'Full Code',
    chiefComplaint:'Tremors, anxiety, and one witnessed seizure after stopping alcohol use 2 days ago',
    allergies:['NKDA'], problemList:['Alcohol use disorder'], homeMeds:[],
    vitals:{temp:99.6,hr:118,bp:'156/96',rr:20,spo2:98,pain:2},
    labProfile:{mg:1.4, phos:2.1, plt:68, ast:110, alt:64, tprotein:6.1, albumin:3.0},
    seedHP:{ cc:'Tremor, anxiety, and one witnessed seizure since stopping alcohol 2 days ago.',
      hpi:'51-year-old man with alcohol use disorder (reports drinking approximately 12 beers daily for many years) presents 2 days after his last drink with escalating tremor, anxiety, insomnia, and diaphoresis, followed by one witnessed generalized tonic-clonic seizure at home this morning per his brother. No prior withdrawal seizures reported previously.',
      pmh:'Alcohol use disorder, long-standing; history of alcohol-related fatty liver on prior imaging.', psh:'None.', meds:'None.', allergies:'NKDA.',
      fhx:'Father — alcohol use disorder.', shx:'Currently unemployed, lives with his brother. Heavy daily alcohol use as above; smokes about half a pack of cigarettes per day; denies other illicit drug use.',
      ros:'Positive for tremor, anxiety, insomnia, diaphoresis, one seizure. Negative for fever, focal weakness, head trauma reported by collateral.',
      pe:'Tachycardic, hypertensive, diaphoretic, coarse tremor of the outstretched hands. Anxious and mildly agitated but oriented x4 currently. No focal neurologic deficit. No stigmata of acute head trauma.',
      studies:'Magnesium 1.4, phosphorus 2.1 (both low). Platelets 68 (thrombocytopenia). Mild transaminitis, low albumin and total protein consistent with chronic liver disease.',
      assessment:'1) Alcohol withdrawal syndrome, complicated by a withdrawal seizure — high risk for further complications including delirium tremens. 2) Alcohol use disorder. 3) Electrolyte derangements (hypomagnesemia, hypophosphatemia) and thrombocytopenia consistent with chronic alcohol use/early liver disease.',
      plan:'1) Symptom-triggered benzodiazepine dosing per CIWA-Ar protocol, with scheduled dosing given the seizure history and high-risk features. 2) IV thiamine before any dextrose-containing fluids, folate, and a multivitamin. 3) Electrolyte repletion (magnesium, phosphorus). 4) Seizure precautions, frequent neuro checks. 5) Continuous monitoring for escalation to delirium tremens (autonomic instability, hallucinations); low threshold for ICU-level care if uncontrolled. 6) Social work and addiction medicine consultation for outpatient treatment planning at discharge.' } },

  { id:'p17', last:'Rahman', first:'Aisha', mrn:'TR-100395', dob:'1997-06-21', sex:'F', room:'4224',
    admitAt:daysAgo(1), attending:'Dr. Renata Kowalski', team:'Neurology', codeStatus:'Full Code',
    chiefComplaint:'Fever, severe headache, and neck stiffness x1 day, now confused',
    allergies:['NKDA'], problemList:[], homeMeds:[],
    vitals:{temp:103.2,hr:122,bp:'104/64',rr:20,spo2:97,pain:9},
    labProfile:{wbc:17.5, csfwbc:1850, csfprotein:210, csfglucose:28, csfopening:32, csfcl:112, glu:95},
    csfGram:'Gram-positive diplococci identified on Gram stain, morphology consistent with Streptococcus pneumoniae.',
    labTextProfile:{ bloodcx:'Preliminary at 10h: Gram-positive cocci in pairs (diplococci) in 2 of 2 bottle sets, pending final speciation.' },
    imagingFindings:{ ctHead:{findings:'No mass effect, midline shift, or hydrocephalus. No acute hemorrhage.', impression:'No contraindication to lumbar puncture; no acute intracranial abnormality.'} },
    seedHP:{ cc:'Fever, severe headache, and neck stiffness for 1 day, now with confusion.',
      hpi:'29-year-old previously healthy woman presents with 1 day of high fever, severe headache, photophobia, and neck stiffness, with new confusion noted by her partner over the last few hours. No recent travel, no known sick contacts, up to date on childhood vaccinations per report though adult vaccination history unclear.',
      pmh:'None.', psh:'None.', meds:'None.', allergies:'NKDA.', fhx:'Noncontributory.',
      shx:'Works as a graphic designer, lives with partner. Never smoker, occasional alcohol use.',
      ros:'Positive for fever, headache, photophobia, neck stiffness, confusion. Negative for focal weakness, rash per exam, recent head trauma.',
      pe:'Febrile to 103.2F, tachycardic. Confused, oriented to person only. Nuchal rigidity present, positive Kernig and Brudzinski signs. No focal motor deficit. No petechial rash noted.',
      studies:'WBC 17.5. CT head without mass effect or hemorrhage, safe to proceed to lumbar puncture. CSF (post-LP) markedly abnormal with WBC 1850, protein 210, glucose 28 (low relative to serum), opening pressure 32; Gram stain with gram-positive diplococci. Blood cultures preliminarily growing gram-positive diplococci as well.',
      assessment:'1) Acute bacterial meningitis, Gram stain and preliminary blood culture morphology consistent with Streptococcus pneumoniae. 2) Altered mental status secondary to meningitis.',
      plan:'1) Empiric IV ceftriaxone plus vancomycin, plus dexamethasone (given prior to or with the first antibiotic dose) for suspected pneumococcal meningitis; narrow once final speciation/sensitivities available. 2) Droplet precautions until 24 hours of effective antibiotics completed; close contacts to be evaluated for prophylaxis per public health guidance. 3) Frequent neurologic checks; low threshold for repeat head imaging if mental status worsens or new focal deficits develop. 4) ICU-level monitoring given altered mental status. 5) Infectious disease consultation. 6) Once stable, catch-up vaccination counseling (pneumococcal, meningococcal) prior to discharge.' } },

  { id:'p18', last:'Coleman', first:'Bettye', mrn:'TR-100402', dob:'1958-02-04', sex:'F', room:'4116',
    admitAt:daysAgo(1), attending:'Dr. Patricia Alvarez', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Generalized weakness and nausea x2 days; missed last two dialysis sessions',
    allergies:['NKDA'], problemList:['End-stage renal disease on hemodialysis','Hypertension'],
    homeMeds:['Sevelamer 800 mg PO with meals','Amlodipine 10 mg PO daily'],
    vitals:{temp:97.9,hr:58,bp:'168/94',rr:22,spo2:95,pain:2},
    labProfile:{k:6.8, cr:6.4, bun:88, hco3:16, na:134},
    imagingFindings:{ ekg:{tracing:{pattern:'hyperkSevere'}, findings:'Peaked T waves in the precordial leads with mild QRS widening; no clear P waves visible.', impression:'EKG changes consistent with significant hyperkalemia.'} },
    seedHP:{ cc:'Generalized weakness and nausea for 2 days, missed the last two hemodialysis sessions.',
      hpi:'68-year-old woman with end-stage renal disease on hemodialysis (usual schedule Monday/Wednesday/Friday) presents with 2 days of generalized weakness, nausea, and decreased appetite. Missed her last two scheduled dialysis sessions due to transportation problems. No chest pain, though reports occasional palpitations today.',
      pmh:'End-stage renal disease on hemodialysis (3x/week, AV fistula, left arm); hypertension.', psh:'AV fistula creation, left arm.',
      meds:'Sevelamer 800 mg with meals; amlodipine 10 mg daily.', allergies:'NKDA.', fhx:'Mother — hypertension, dialysis-dependent in her final years.',
      shx:'Lives alone, uses medical transport for dialysis. Never smoker, no alcohol use.',
      ros:'Positive for weakness, nausea, decreased appetite, palpitations. Negative for chest pain, shortness of breath at rest, fever.',
      pe:'Bradycardic relative to baseline, hypertensive. Fistula with palpable thrill, no bruit concern. Mild bilateral lower extremity edema. No acute distress at rest but appears fatigued. Neurologic exam nonfocal aside from generalized weakness.',
      studies:'Potassium critically elevated at 6.8, creatinine 6.4, BUN 88, bicarbonate 16 (all consistent with missed dialysis). EKG with peaked T waves and QRS widening consistent with significant hyperkalemia.',
      assessment:'1) Severe hyperkalemia with EKG changes, in the setting of missed hemodialysis sessions — medical emergency. 2) End-stage renal disease on hemodialysis, non-adherent to schedule due to transportation barriers. 3) Metabolic acidosis.',
      plan:'1) Emergent treatment for hyperkalemia: IV calcium gluconate for cardiac membrane stabilization, insulin/dextrose and nebulized albuterol to shift potassium intracellularly, while arranging emergent hemodialysis. 2) Continuous cardiac monitoring until potassium and EKG normalize. 3) Emergent nephrology consultation for urgent dialysis. 4) Social work involvement to address transportation barriers preventing dialysis attendance. 5) Reinforce dietary potassium restriction and dialysis adherence education. 6) Hold amlodipine while hemodynamics are being reassessed.' } },

  { id:'p19', last:'Cross', first:'Nathaniel', mrn:'TR-100418', dob:'1970-11-11', sex:'M', room:'4226',
    admitAt:daysAgo(1), attending:'Dr. Samuel Okafor', team:'Surgery', codeStatus:'Full Code',
    chiefComplaint:'Crampy abdominal pain, distension, and no bowel movement x3 days',
    allergies:['NKDA'], problemList:['Prior exploratory laparotomy for trauma (age 30)'], homeMeds:[],
    vitals:{temp:99.4,hr:104,bp:'122/76',rr:20,spo2:97,pain:7},
    labProfile:{wbc:11.0, lactate:2.0, k:3.2, cl:90},
    imagingFindings:{ kub:{findings:'Multiple dilated loops of small bowel with air-fluid levels on upright imaging. Paucity of gas in the colon and rectum.', impression:'Findings consistent with small bowel obstruction.'},
      ctAbdPelvis:{findings:'Dilated proximal small bowel loops up to 4.5 cm with a discrete transition point in the mid ileum, likely related to adhesions from prior surgery. Distal bowel is decompressed. No free air, and bowel wall enhancement is preserved without evidence of ischemia.', impression:'Small bowel obstruction with a transition point in the mid ileum, likely adhesive; no evidence of ischemia or perforation at this time.'} },
    seedHP:{ cc:'Crampy abdominal pain, distension, nausea, and no bowel movement for 3 days.',
      hpi:'55-year-old man with a history of exploratory laparotomy for trauma 25 years ago presents with 3 days of progressively worsening crampy, colicky abdominal pain, distension, nausea with several episodes of vomiting, and no bowel movement or flatus for 2 days.',
      pmh:'None active.', psh:'Exploratory laparotomy for blunt abdominal trauma (age 30).', meds:'None.', allergies:'NKDA.',
      fhx:'Noncontributory.', shx:'Works as a truck driver. Former smoker, quit 10 years ago. Occasional alcohol use.',
      ros:'Positive for abdominal pain, distension, nausea, vomiting, obstipation. Negative for fever, hematochezia, melena.',
      pe:'Abdomen distended and tympanitic, diffusely tender without rebound or guarding, high-pitched bowel sounds on auscultation. Well-healed midline surgical scar. No palpable hernia. Rectal vault empty, no gross blood.',
      studies:'WBC 11.0, lactate 2.0, mild hypokalemia and hypochloremia consistent with vomiting losses. KUB with dilated small bowel loops and air-fluid levels. CT abdomen/pelvis with a transition point in the mid ileum, likely adhesive, no ischemia.',
      assessment:'1) Small bowel obstruction, likely adhesive given prior laparotomy, without current imaging evidence of ischemia or perforation. 2) Hypokalemia and hypochloremic metabolic derangement from vomiting/NG losses.',
      plan:'1) NPO, nasogastric tube placement for decompression. 2) IV isotonic fluids with electrolyte repletion (potassium, chloride). 3) Serial abdominal exams and labs (WBC, lactate) to monitor for signs of ischemia or perforation; low threshold for surgery if these develop or if the patient fails to improve with conservative management. 4) Surgery following closely; if obstruction fails to resolve with 48–72 hours of conservative management, proceed to operative exploration and adhesiolysis. 5) Analgesia, antiemetics.' } },

  { id:'p20', last:'Malone', first:'Doris', mrn:'TR-100429', dob:'1941-04-08', sex:'F', room:'4120',
    admitAt:daysAgo(1), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'DNR/DNI',
    chiefComplaint:'Fever and generalized weakness x2 days, sent from a skilled nursing facility',
    allergies:['NKDA'], problemList:['Dementia (mild-moderate)','Hypertension','Osteoarthritis'],
    homeMeds:['Donepezil 10 mg PO daily','Amlodipine 5 mg PO daily','Acetaminophen scheduled TID'],
    vitals:{temp:101.6,hr:108,bp:'98/60',rr:22,spo2:94,pain:3},
    labProfile:{wbc:18.9, lactate:3.4, cr:1.8, bun:34},
    labTextProfile:{ bloodcx:'Pending — no growth to date on either bottle set. Final results in 5 days if no growth.' },
    imagingFindings:{ cxr:{findings:'Lungs are clear without focal consolidation or effusion.', impression:'No radiographic evidence of pneumonia as a source of infection.'} },
    seedHP:{ cc:'Fever and generalized weakness for 2 days, sent from a skilled nursing facility for evaluation.',
      hpi:'84-year-old woman with mild-moderate dementia, residing at a skilled nursing facility, was sent in for 2 days of fever and generalized weakness noted by nursing staff, with decreased oral intake and increased confusion from her baseline. No clearly localizing symptoms reported by facility staff; no documented cough, dysuria, or focal pain.',
      pmh:'Mild-moderate dementia; hypertension; osteoarthritis.', psh:'Total hip arthroplasty (right).',
      meds:'Donepezil 10 mg daily; amlodipine 5 mg daily; scheduled acetaminophen.', allergies:'NKDA.', fhx:'Not obtainable — patient is a poor historian; no family contact available at this visit.',
      shx:'Resides at a skilled nursing facility, requires assistance with ADLs at baseline. Nonsmoker.',
      ros:'Limited by cognitive impairment; positive for fever and reported weakness/decreased intake per facility staff. No clearly localizing complaints obtainable from the patient.',
      pe:'Febrile, tachycardic, borderline hypotensive. Confused, at her reported cognitive baseline per facility report but facility unable to confirm details today. No nuchal rigidity. Lungs clear. No costovertebral angle tenderness. No skin breakdown noted on exam. Abdomen soft, nondistended.',
      studies:'WBC 18.9 with reported bandemia on differential, lactate 3.4, creatinine 1.8 (above documented baseline of 1.0). UA unremarkable. CXR without infiltrate. Blood cultures pending.',
      assessment:'1) Sepsis of unclear source, meeting SIRS/qSOFA criteria, with a currently negative initial urinary and pulmonary workup. 2) Acute kidney injury, likely pre-renal in the setting of sepsis/poor intake. 3) Dementia, acute worsening of confusion likely related to acute illness (delirium superimposed on baseline dementia).',
      plan:'1) IV isotonic fluid resuscitation, reassess volume status given age and cardiac history unknown. 2) Empiric broad-spectrum antibiotics (e.g., vancomycin plus piperacillin-tazobactam) pending source identification, given inability to localize infection on initial workup. 3) Further source workup: skin/pressure-injury exam, consider abdominal imaging if no improvement, review facility records for additional history. 4) Trend lactate and renal function to assess response to treatment. 5) Delirium precautions, reorientation strategies, minimize deliriogenic medications. 6) Goals-of-care discussion given DNR/DNI status and dementia — involve facility-documented healthcare proxy/family as available.' } },

  { id:'p21', last:'Malone', first:'Kevin', mrn:'TR-100440', dob:'1957-11-14', sex:'M', room:'4228',
    admitAt:daysAgo(0), attending:'Dr. Vivian Cho', team:'Cardiology', codeStatus:'Full Code',
    chiefComplaint:'Dizziness and near-syncope x2 weeks, transferred from outpatient clinic for new high-grade AV block',
    allergies:['NKDA'],
    problemList:['Second-degree AV block, Type I (Wenckebach) — new','Coronary artery disease, s/p RCA stenting','Hypertension','Osteoarthritis'],
    homeMeds:['Metoprolol succinate 50 mg PO daily','Lisinopril 10 mg PO daily','Aspirin 81 mg PO daily','Atorvastatin 40 mg PO daily','Acetaminophen 500 mg PO PRN joint pain'],
    vitals:{temp:98.4,hr:45,bp:'118/72',rr:14,spo2:98,pain:0},
    labProfile:{ wbc:6, hgb:16, hct:40, plt:400,
      na:140, k:3.5, cl:99, co2:25, bun:20, cr:1.5, glu:90,
      ast:12, alt:15, alkphos:52, tbili:0.5, albumin:3.8, tprotein:6.0,
      troponin:0.02, bnp:25, tsh:3.0, ft4:1.2, mg:1.7 },
    imagingFindings:{
      ekg:{ tracing:{pattern:'wenckebach', rate:72, ratio:3}, findings:'Progressive prolongation of the PR interval over several consecutive beats, culminating in a nonconducted P wave (dropped QRS) in a repeating group-beating pattern, best appreciated on the lead II rhythm strip. Underlying atrial rate approximately 75/min; ventricular rate slower and irregular, averaging in the 40s. QRS complexes are narrow (<120 ms) when conducted. No acute ST-segment or T-wave changes.',
        impression:'Second-degree AV block, Mobitz Type I (Wenckebach). No evidence of acute ischemia.' },
      tte:{ findings:'Left ventricle is normal in size with mildly reduced systolic function, estimated LVEF 50%. Mild akinesis of the basal and mid-inferior walls and inferomedial segments. Right ventricle is mildly dilated with mild hypokinesis, suggestive of prior infarct. Mitral valve demonstrates mild-to-moderate regurgitation. No pericardial effusion.',
        impression:'Mildly reduced LVEF (50%) with a regional wall motion abnormality in the inferior distribution, consistent with prior inferior myocardial infarction (RCA territory). Mild-to-moderate mitral regurgitation.' }
    },
    priorRecords:{
      procedures:[
        { date:'2023-05-20', procId:'pciStent',
          indication:'ST-elevation/non-ST-elevation myocardial infarction involving the right coronary artery territory.',
          note:'Coronary angiography demonstrated a significant stenosis of the right coronary artery (RCA). Percutaneous coronary intervention was performed with successful stent deployment and restoration of TIMI 3 flow. Patient tolerated the procedure well without complication.',
          orderedBy:'Outside cardiology records' }
      ]
    },
    seedHP:{ cc:'Dizziness and lightheadedness, "like I\u2019m going to pass out."',
      hpi:'68-year-old man with hypertension, coronary artery disease (s/p RCA stenting 3 years ago), and osteoarthritis presents to the outpatient office with dizziness and near-syncope, now transferred for further evaluation. He describes 2 weeks of episodic lightheadedness accompanied by a distinct "skipped heartbeat" or sudden pauses in his pulse, along with a mild, non-painful "thumping" sensation in his neck during these spells. Episodes last seconds to minutes, are aggravated by climbing stairs or standing up quickly, and are partially relieved by sitting down, resting, or leaning forward. They occur predictably with exertion, rated 7/10 for impairment due to the sensation of near-syncope. He also reports a month of generalized fatigue and decreased exercise tolerance. He denies true syncope, chest pain, shortness of breath, orthopnea, focal weakness, numbness, or speech changes.',
      pmh:'Essential hypertension. Coronary artery disease (see PSH — RCA stenting). Osteoarthritis.',
      psh:'Percutaneous coronary intervention with stent to the right coronary artery (RCA), 3 years ago. Left total knee arthroplasty, 2021.',
      meds:'Metoprolol succinate 50 mg PO daily; lisinopril 10 mg PO daily; aspirin 81 mg PO daily; atorvastatin 40 mg PO daily; acetaminophen 500 mg PO PRN joint pain.',
      allergies:'NKDA.',
      fhx:'Mother — deceased age 82, vascular dementia and hypertension. Father — deceased age 64, coronary artery disease and type 2 diabetes.',
      shx:'Married, lives at home with wife; retired high school teacher. Denies tobacco or recreational drug use. Endorses 1\u20132 glasses of red wine on weekends. Normal diet. Vaccinations up to date.',
      ros:'Positive for generalized fatigue, episodic lightheadedness/near-syncope, palpitations, and an occasionally slow pulse. Negative for fever, chills, night sweats, weight change, true syncope, chest pain, dyspnea, orthopnea, PND, peripheral edema, focal weakness, numbness, tingling, or tremor.',
      pe:'BP 118/72, HR 45, RR 14, SpO2 98% RA, Temp 98.4\u00b0F. Alert, mildly fatigued, no acute distress at rest. Carotid pulses 2+ bilaterally, notable for an irregular rhythm with occasional pauses; no bruits. Cardiovascular exam with a variable, irregularly irregular bradycardia; normal S1/S2; no murmurs. Lungs clear bilaterally. Peripheral pulses normal, capillary refill <3 sec, no edema. Abdomen benign. Normal strength and grossly intact cranial nerves; stable but cautious gait. A&Ox3, cooperative, normal mood/affect.',
      studies:'12-lead EKG obtained in the office is concerning for a high-grade AV conduction abnormality (see Orders & Results once resulted). Echocardiogram, head CT, and a full laboratory workup (BMP, CBC, troponin, BNP, magnesium, TSH, free T4) are pending on transfer to the ED — order and result each from Orders & Results to review the findings that support the working diagnosis.',
      assessment:'1) Second-degree AV block, Type I (Wenckebach), new \u2014 favored to be multifactorial: age-related conduction system disease, a possible sequela of prior inferior myocardial infarction (the RCA supplies the AV node in the majority of individuals), and a contributory negative dromotropic effect from home metoprolol succinate. 2) Coronary artery disease, stable, s/p RCA stenting. 3) Hypertension, currently well controlled. Differential considered: higher-grade or complete heart block, sick sinus syndrome, acute coronary syndrome, drug-induced sinus/AV-nodal bradycardia, hypothyroidism, hyperkalemia, vasovagal syncope, micturition syncope, and myocarditis.',
      plan:'1) Transfer to the emergency department for further evaluation and monitoring. 2) 12-lead EKG. 3) Transthoracic echocardiogram to establish baseline LVEF prior to possible pacemaker evaluation. 4) Continuous cardiac telemetry monitoring. 5) Hold home metoprolol succinate; reassess conduction after an adequate washout period (metoprolol succinate half-life 3\u20137 hours; ~48-hour washout is a common practice). 6) BMP for electrolytes, CBC (anemia/infection), troponin, BNP, magnesium, TSH, and free T4 to evaluate for reversible or contributing causes. 7) Strict bed rest; ambulate with assistance only, given fall risk. 8) Orthostatic vital signs. 9) Cardiology consult. 10) Head CT given near-syncope and fall risk. 11) NPO in anticipation of a possible procedure (permanent pacemaker), pending cardiology evaluation and metoprolol washout.' } },

  { id:'p22', last:'Dunder', first:'Robert', mrn:'TR-100398', dob:'1952-03-10', sex:'M', room:'4110',
    admitAt:daysAgo(0), attending:'Dr. Marcus Ihejirika', team:'Medicine A', codeStatus:'Full Code',
    chiefComplaint:'Markedly decreased urine output and bilateral lower extremity edema x3 days',
    allergies:['NKDA'],
    problemList:['Acute Kidney Injury, Stage 3 (NSAID-induced, hemodynamic)','Type 2 Diabetes Mellitus, newly diagnosed','Essential Hypertension with end-organ damage','Dyslipidemia with high cardiovascular risk','Obesity'],
    homeMeds:['Ibuprofen 600 mg PO TID (self-directed, past 2 weeks)'],
    vitals:{temp:98.6,hr:92,bp:'168/98',rr:18,spo2:96,pain:0},
    labProfile:{na:134, k:5.6, cl:100, co2:19, bun:88, cr:3.8, glu:348, ast:15, alt:18, alkphos:55, tbili:0.6, albumin:3.2, tprotein:6.8, mg:1.8, phos:5.2, hba1c:10.2, ldl:158, hdl:34, tg:268, totalchol:242,
      wbc:9.8, rbc:4.8, hgb:13.8, hct:42, mcv:88, mch:28.7, mchc:32.8, rdw:13.2, plt:245, segs:62, bands:3, eos:2, baso:0.5, lymphs:28, monos:4.5,
      uasg:1.028, uaph:5.5, uaprotein:3, uaglucose:4, uaketones:1, uablood:0, ualeukest:0, uanitrites:0, uawbc:1, uarbc:0, uacasts:2, uabacteria:0,
      urna:8, urcr:148, urosm:580, fena:0.15, ualb:185, uacrval:125},
    imagingFindings:{
      cxr:{findings:'Mild pulmonary vascular congestion. No focal consolidation or pleural effusion. Heart size mildly enlarged, cardiothoracic ratio 0.55. No pneumothorax.', impression:'Mild pulmonary vascular congestion with mild cardiomegaly, consistent with volume overload.'},
      ekg:{tracing:{pattern:'lvhLaePeaked', rate:92}, findings:'Normal sinus rhythm at 92 bpm. Left ventricular hypertrophy (Sokolow-Lyon criteria: 38 mm). Left atrial enlargement. Normal intervals. Peaked precordial T waves. No ST-segment or T-wave changes suggestive of acute ischemia.', impression:'Left ventricular hypertrophy and left atrial enlargement consistent with chronic hypertension; peaked T waves concerning for hyperkalemia. No acute ischemic changes.'},
      usRenal:{findings:'Bilateral kidneys normal in size (right 11.2 cm, left 11.5 cm) with increased cortical echogenicity bilaterally, suggesting chronic parenchymal disease consistent with diabetic and/or hypertensive nephropathy. No hydronephrosis or hydroureter. No renal calculi identified. Bladder decompressed with Foley catheter in place.', impression:'No evidence of obstructive uropathy. Increased cortical echogenicity suggests underlying chronic medical renal disease; excludes obstruction as a contributing cause of AKI.'}
    },
    seedHP:{ cc:'Markedly decreased urine output and bilateral leg swelling for 3 days.',
      hpi:'74-year-old male with no prior medical history presents to the outpatient office with a 3-day history of progressive bilateral lower extremity edema, markedly decreased urine output, and generalized fatigue. Ankle swelling began 2 days ago and has extended to the mid-shins, with an estimated 8-lb weight gain over the past 3 days. He estimates 2\u20133 voids in the past 24 hours with very small volumes each time. He endorses increasing fatigue, mild nausea without vomiting, and dull bilateral flank discomfort over the past 48 hours. He also reports persistent thirst, frequent urination, and nocturia (3\u20134 times nightly) over the past several months \u2014 which he attributed to drinking large amounts of sweet tea \u2014 and an unintentional 15-lb weight loss over the past 6 months despite no change in diet. He has taken OTC ibuprofen 600 mg PO TID for the past 2 weeks for chronic low back pain. He has not seen a healthcare provider in over 5 years and takes no prescription medications. Denies fever, hematuria, dysuria, chest pain, or shortness of breath at rest.',
      pmh:'None known. Has not seen a healthcare provider in over 5 years.',
      psh:'Right inguinal hernia repair (age 32).',
      meds:'Ibuprofen 600 mg PO TID (self-directed, past 2 weeks).',
      allergies:'NKDA.',
      fhx:'Mother: deceased, type 2 diabetes mellitus. Father: deceased, premature coronary artery disease (MI at age 58).',
      shx:'Retired and sedentary. Diet consists mainly of fast food and processed meals; drinks 3\u20134 cans regular soda and 2\u20133 glasses sweet tea daily. Former smoker (1 pack/day \u00d7 15 years, quit 5 years ago). Drinks 2\u20133 beers on weekends. Denies illicit drug use. Lives alone. Vaccinations up to date.',
      ros:'Positive: fatigue, malaise, unintentional 15-lb weight loss over 6 months, mild nausea, decreased appetite (3 days), mild dyspnea on exertion (climbing stairs), bilateral lower extremity edema with ~8-lb weight gain over 3 days, chronic nocturia (3\u20134\u00d7/night for months), polyuria/polydipsia (months), mild intermittent tingling in bilateral feet. Negative: fevers, chills, night sweats, rashes, headaches, vision changes, sore throat, cough, wheezing, chest pain, palpitations, orthopnea, vomiting, diarrhea, constipation, dysuria, hematuria, focal weakness, numbness, easy bruising, bleeding, lymphadenopathy.',
      pe:'BP 168/98, HR 92, RR 18, SpO2 96% RA, Temp 98.6\u00b0F. Height 5\'10\', Weight 228 lbs, BMI 32.7 kg/m\u00b2. Obese male appearing fatigued but in no acute distress; alert and cooperative. Skin warm, dry, intact; acanthosis nigricans at posterior neck and bilateral axillae. Fundoscopic exam: scattered dot-and-blot hemorrhages and hard exudates bilaterally. Oropharynx moist, no lesions. Diminished breath sounds at bilateral bases; mild bibasilar crackles. Regular rate and rhythm, normal S1/S2, S4 appreciated at the apex, no murmurs or rubs; peripheral pulses difficult to palpate due to edema. Abdomen soft, obese, nontender; no hepatosplenomegaly or masses. Mild bilateral costovertebral angle tenderness; no suprapubic tenderness. 2+ pitting edema bilaterally, feet to mid-shins; no joint deformity or warmth. Neurologic: A&Ox3; cranial nerves II\u2013XII intact; motor 5/5 upper and lower extremities; decreased sensation to monofilament testing in bilateral feet in a stocking distribution; DTRs 1+ at ankles, 2+ at knees and upper extremities. Appropriate affect, cooperative.',
      studies:'Basic metabolic panel, CBC with differential, HbA1c, magnesium/phosphorus, lipid panel, and urinalysis have resulted and are notable for markedly abnormal renal function, an elevated potassium with corresponding ECG changes, significant new-range hyperglycemia, and marked dyslipidemia \u2014 order and review each panel from Orders & Results for the exact values. Urine studies (sodium, creatinine, osmolality, FENa) and a urine albumin-to-creatinine ratio have also resulted and support a hemodynamic (\u201cpseudo-prerenal\u201d) mechanism rather than acute tubular necrosis, plus pre-existing albuminuria \u2014 order both from Orders & Results for the exact values. Chest X-ray, 12-lead EKG, and renal ultrasound have also resulted \u2014 review each study under Orders & Results to see the actual findings and impressions.',
      assessment:'1) Acute Kidney Injury, Stage 3 \u2014 an estimated 3\u20134-fold rise in creatinine from baseline (see BMP in Orders & Results for the exact value). Multifactorial etiology: (a) NSAID-induced afferent arteriolar vasoconstriction superimposed on (b) chronic volume depletion from unrecognized hyperglycemic osmotic diuresis (a hemodynamically mediated \u201cpseudo-prerenal\u201d pattern), layered on (c) pre-existing subclinical diabetic and hypertensive nephropathy. Urine studies (FENa, urine sodium, urine osmolality, and the BUN:creatinine ratio \u2014 see BMP and the Urine Studies panel) support a hemodynamic mechanism rather than ATN; hyaline casts on urinalysis are nonspecific. Proteinuria and an elevated UACR (see the UACR panel) reflect pre-existing diabetic nephropathy rather than acute injury. Findings on chest imaging indicate volume overload requiring diuresis, not aggressive crystalloid resuscitation. Renal ultrasound excludes obstruction. 2) Essential Hypertension with end-organ damage \u2014 S4 gallop, left ventricular hypertrophy and left atrial enlargement on EKG, nonproliferative diabetic retinopathy, and contribution to nephrosclerosis. 3) Type 2 Diabetes Mellitus, newly diagnosed, with nonproliferative retinopathy and peripheral neuropathy \u2014 classic triad of polyuria, polydipsia, and unintentional weight loss, with markedly elevated random glucose and HbA1c (see labs for exact values); acanthosis nigricans, dot-and-blot hemorrhages/hard exudates, and stocking-distribution sensory loss support chronic undiagnosed hyperglycemia. 4) Dyslipidemia with high cardiovascular risk \u2014 a significantly abnormal lipid panel (see Orders & Results) requiring statin therapy given diabetes, hypertension, obesity, and family history of premature CAD. 5) Hyperkalemia with peaked T waves on EKG \u2014 see BMP and EKG results for details.',
      plan:'TRANSFER TO ED OR ADMIT DIRECTLY IF ADMITTING PRIVILEGES AVAILABLE. AKI management: (1) Discontinue ibuprofen/all NSAIDs immediately. (2) Fluid restriction to 1 L/day; aggressive crystalloid bolus contraindicated. (3) Furosemide 40\u201380 mg IV push now, then titrate to UOP 0.3\u20130.5 mL/kg/hr once euvolemia approached \u2014 goal is decongestion, not forced diuresis. (4) Foley catheter for accurate UOP; reassess volume status frequently. (5) Serial BMP, CBC, phosphorus, magnesium, UA with microscopy, urine electrolytes/FENa, urine osmolality. (6) Renal ultrasound to exclude obstruction \u2014 completed, no obstruction. (7) 12-lead EKG for hyperkalemia changes \u2014 completed. (8) CXR for pulmonary edema/cardiomegaly \u2014 completed. Hyperkalemia management: (9) Calcium gluconate 1 g IV over 2\u20135 min now for cardiac membrane stabilization; repeat if EKG changes persist after 5 min. (10) Insulin 10 units IV + dextrose 25 g IV (D50W 50 mL) to shift potassium intracellularly (onset 10\u201320 min, lasts 4\u20136 hr); monitor glucose closely. (11) Albuterol 10\u201320 mg nebulized (or 0.5 mg IV) for additional potassium shift. Glucose/diabetes management: (12) Hold insulin infusions until oral intake improves. (13) Conservative SQ regimen: basal 10 units daily + rapid-acting 4\u20136 units with meals once tolerating diet. (14) Target fasting glucose 140\u2013180 mg/dL, random <250 mg/dL during acute illness; capillary glucose q4h until stable, then premeal/bedtime; check electrolytes/renal function before insulin dose changes. Hypertension/renoprotection: (15) Withhold ACE-I/ARB during acute AKI. (16) Amlodipine 5 mg PO daily for BP control (safe in AKI). (17) Once AKI resolves, initiate lisinopril or losartan for renoprotection; target BP <130/80 mmHg; recheck BMP 1\u20132 weeks after initiation. Lipid management: (18) Atorvastatin 40 mg PO daily for primary ASCVD prevention; continue despite AKI. Avoid nephrotoxins: (19) Avoid NSAIDs, aminoglycosides, IV contrast, high-dose calcineurin inhibitors until renal function recovers. Patient education: (20) New T2DM diagnosis, lifestyle modification (diet, weight loss, activity). (21) Medication adherence to prevent complications. (22) Complete avoidance of NSAIDs/OTC meds without consulting a provider; mechanism of NSAID-induced kidney injury. (23) Relationship between uncontrolled HTN, diabetes, and progressive kidney disease. (24) Refer to DSMES program and registered dietitian. Emergency return precautions: seek immediate care for anuria, worsening SOB, chest pain, palpitations/irregular heartbeat, confusion/lethargy, or rapidly worsening swelling. Follow-up: (25) Serial BMP q12\u201324h during hospitalization. (26) Transition to outpatient management once AKI resolving. (27) Outpatient PCP follow-up in 1 week; initiate ACE-I/ARB once creatinine stabilizes. (28) Nephrology referral if renal function does not improve within 3\u20137 days or proteinuria persists. (29) Ophthalmology consult for diabetic retinopathy. (30) Cardiology evaluation if LV dysfunction develops.' } },

  {
    id: "p23",
    last: "Martinez",
    first: "Sophia",
    mrn: "TR-100425",
    dob: "1998-03-14",
    sex: "F",
    room: "",
    admitAt: daysAgo(0),
    attending: "Dr. Rachel Chen",
    team: "Gynecology",
    codeStatus: "Full Code",
    chiefComplaint: "Irregular periods and facial hair x3 years",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "Polycystic ovarian syndrome",
      "Acne vulgaris",
      "Obesity",
      "Stage 1 hypertension"
    ],
    homeMeds: [],
    vitals: {
      temp: 98.6,
      hr: 84,
      bp: "138/84",
      rr: 16,
      spo2: 98,
      pain: 0
    },
    labProfile: {
      wbc: 7.2,
      hgb: 13.8,
      hct: 41.5,
      plt: 268,
      na: 138,
      k: 4.1,
      cl: 102,
      co2: 24,
      bun: 16,
      cr: 0.85,
      glu: 101,
      ast: 24,
      alt: 22,
      tsh: 1.8,
      ft4: 1.1,
      totalchol: 218,
      ldl: 145,
      hdl: 38,
      tg: 162,
      glu2hr: 158,
      freeT: 6.8,
      totalT: 58,
      dheas: 185,
      prolactin: 8.2
    },
    imagingFindings: {
      usPelvis: {
        findings: "Right ovary: Volume 12.5 cm³, containing 24 follicles measuring 2–9 mm in diameter, distributed throughout the ovarian stroma. No dominant follicle. Left ovary: Volume 11.8 cm³, containing 22 follicles measuring 2–9 mm, distributed throughout. Bilateral ovarian morphology consistent with polycystic appearance. Endometrium: Measures 8 mm in thickness (normal, not thickened, and no hyperplasia). Uterus: Normal size and echogenicity. No adnexal masses or free fluid.",
        impression: "Bilateral polycystic ovarian morphology. Endometrial thickness and uterine anatomy normal. No evidence of ovarian or adrenal tumor. Findings support diagnosis of PCOS."
      }
    },
    priorRecords: {
      labs: [
        {
          date: "2024-08-27",
          panelId: "cbc",
          values: {
            wbc: 7,
            hgb: 13.5,
            hct: 40.5,
            plt: 265
          }
        },
        {
          date: "2024-08-27",
          panelId: "bmp",
          values: {
            bun: 15,
            cr: 0.84,
            glu: 98
          }
        },
        {
          date: "2024-08-27",
          panelId: "tsh",
          values: {
            tsh: 1.9
          }
        },
        {
          date: "2024-08-27",
          panelId: "ft4",
          values: {
            ft4: 1
          }
        },
        {
          date: "2025-08-27",
          panelId: "cbc",
          values: {
            wbc: 7.1,
            hgb: 13.7,
            hct: 41.2,
            plt: 266
          }
        },
        {
          date: "2025-08-27",
          panelId: "bmp",
          values: {
            bun: 16,
            cr: 0.85,
            glu: 99
          }
        },
        {
          date: "2025-08-27",
          panelId: "tsh",
          values: {
            tsh: 1.8
          }
        },
        {
          date: "2025-08-27",
          panelId: "ft4",
          values: {
            ft4: 1.1
          }
        }
      ]
    },
    seedHP: {
      cc: "Irregular periods and facial hair x3 years",
      hpi: "28-year-old woman presenting to clinic with 3-year history of progressively worsening amenorrhea and hirsutism. Reports menarche age 12 with initially regular 28-day cycles. At age 25, cycles became irregular (40–90 days), progressing to complete amenorrhea for 4–6 month stretches interrupted by heavy vaginal bleeding. Concurrent progressive facial hair (upper lip, chin, lower abdomen), acne resistant to OTC treatments, weight gain ~35 lbs over 3 years despite stable diet/activity. Denies galactorrhea, temperature intolerance. Reports fatigue. Concerned about fertility. Prior TSH and prolactin normal 2 years ago. No OCPs or androgenic agents.",
      pmh: "No significant PMH. Denies diabetes, hypertension, thyroid disease.",
      psh: "None.",
      meds: "None. OTC acne treatments (benzoyl peroxide) without sustained benefit.",
      allergies: "NKDA.",
      fhx: "Mother: Type 2 diabetes, hypertension (diagnosed age 52). Father: Hypertension. Sister: No significant medical history.",
      shx: "Office manager, lives with partner. Exercises 2–3x/week, 30 min. Western diet, occasional fast food. Denies tobacco, illicit drugs. Occasional alcohol (2–3 drinks/week). Vaccinations up to date.",
      ros: "General: Fatigue, occasional mood swings; denies night sweats or unintentional weight loss. Skin: Progressive acne face/upper back, dark coarse hair upper lip/chin/lower abdomen (hirsutism). HEENT: No visual changes, headaches, or galactorrhea. Respiratory: No dyspnea, cough, wheezing. Cardiovascular: No chest pain, palpitations, syncope; BP occasionally elevated at home (140s/80s systolic). GI: No nausea, vomiting, diarrhea, abdominal pain. GU: Irregular menses and amenorrhea as noted; no dysuria, hematuria, polyuria. MSK: No joint pain/swelling. Neuro: No tremor, vertigo, focal deficits. Psych: Occasional mood swings related to menstrual dysfunction; denies suicidal ideation. Endocrine: Fatigue; no temperature intolerance, hyperreflexia, hypothermia. Heme/Lymph: No easy bruising, lymphadenopathy.",
      pe: "Vitals: BP 138/84, HR 84, RR 16, Temp 98.6°F. Ht 5'6\", Wt 195 lbs (BMI 31.5—obese). General: Alert, well-developed woman, no acute distress, mild central obesity. Skin: Multiple comedones/inflammatory papules face/upper back (acne); dark coarse hair upper lip (fine moustache), chin, lower abdomen (male-pattern distribution); no skin tags, acanthosis nigricans. HEENT: Normocephalic, atraumatic, symmetric; no galactorrhea on breast exam. Respiratory: Lungs clear bilaterally. Cardiovascular: RRR, no murmurs/rubs/gallops. Abdomen: Soft, non-tender, no hepatosplenomegaly, normal bowel sounds. Pelvic (external only): No vulvar lesions/discharge, normal labia, no clitoromegaly. Neuro: A&Ox3, CN II–XII intact, motor/sensory intact, no focal deficits. Psych: Cooperative, appropriate affect, no depression/anxiety by observation.",
      studies: "CBC: WBC 7.2, Hgb 13.8, Hct 41.5, Plt 268 (all normal). CMP: Na 138, K 4.1, Cl 102, CO2 24, BUN 16, Cr 0.85, glucose 101 (fasting, abnormal), Ca 9.3, Total Protein 7.0, Albumin 4.2, ALT 22, AST 24, Alk Phos 62, Total Bili 0.7. Lipid Panel: Total Cholesterol 218 (↑), LDL 145 (↑), HDL 38 (↓), TG 162 (↑) — dyslipidemia pattern consistent with metabolic syndrome. OGTT: Fasting glucose 101 (↑), 2-hour glucose 158 (↑) — impaired fasting glucose and impaired glucose tolerance; prediabetes. Endocrine: TSH 1.8 (normal), Free T4 1.1 (normal), Prolactin 8.2 (normal), Free Testosterone 6.8 (↑; normal <4.2 pg/mL), Total Testosterone 58 (↑; normal but elevated for female with symptoms), DHEA-S 185 (normal, 45–270 µg/dL). Pelvic ultrasound (transvaginal): Right ovary volume 12.5 cm³ with 24 follicles 2–9 mm distributed throughout stroma; left ovary volume 11.8 cm³ with 22 follicles 2–9 mm. Bilateral polycystic morphology. Endometrial thickness 8 mm (normal, no hyperplasia). No adnexal masses.",
      assessment: "1) Polycystic ovarian syndrome, confirmed. Meets Rotterdam criteria: oligoamenorrhea/amenorrhea + clinical hyperandrogenism (hirsutism, acne) + polycystic ovary morphology on imaging. Mild biochemical hyperandrogenism (elevated free testosterone, upper-normal total testosterone). Insulin resistance likely given obesity, dyslipidemia, prediabetes. 2) Acne vulgaris, moderate, androgen-driven. 3) Dyslipidemia (elevated LDL, reduced HDL, elevated triglycerides). 4) Impaired glucose tolerance/prediabetes. 5) Obesity (BMI 31.5 kg/m², central distribution). 6) Hypertension, stage 1 (BP 138/84 mmHg). 7) Metabolic syndrome (obesity + hypertension + dyslipidemia + glucose dysregulation).",
      plan: "1) Lifestyle modification (first-line, all PCOS patients): Weight loss goal 5–10% (~10–19 lbs); target 1–2 lbs/week via caloric deficit. Minimum 150 min/week moderate-intensity aerobic + 2–3 days resistance training. Dietary counseling: whole grains, lean proteins, healthy fats, high fiber; limit refined carbs/sugary beverages. Referral to registered dietitian if available. Home BP monitoring; target <130/80 mmHg. 2) Medical management: Combined oral contraceptive pill (OCP) first-line for menstrual regulation and hirsutism/acne (suppress GnRH → reduce ovarian androgens, increase SHBG). Choose lower-androgenic progestin (norgestimate, desogestrel). Start 28-day or extended-cycle regimen. Counsel on break-through bleeding initially and non-contraceptive benefits (acne/hirsutism improvement over 6–12 months). Recheck lipids/glucose after 3 months OCP. 3) Metformin 500 mg BID initially (titrate to minimize GI effects), especially given prediabetes and likely insulin resistance. Improves ovulation rates and metabolic parameters. Monitor renal function; adjust if Cr rises. 4) Consider spironolactone 50–100 mg daily adjunct to OCP if inadequate hirsutism/acne response after 6 months. Monitor K+, Cr. Teratogenic; requires reliable contraception. 5) Blood pressure: Continue lifestyle first; if BP remains ≥130/80 mmHg after 4 weeks, initiate ACE-I or ARB (preferred in reproductive-age woman). 6) Follow-up: Return in 4 weeks for BP recheck, ultrasound review (expected within 2 weeks), androgen/glucose/lipid results review, OCP tolerance assessment. 3-month visit: Assess menses regularity, acne/hirsutism response, weight/lifestyle progress; repeat lipids/glucose if abnormal at baseline. 6-month visit: Comprehensive assessment; consider adding spironolactone if needed. Annual thereafter: Metabolic screening (glucose, lipids, BP), mood/depression screening, metformin renal monitoring if prescribed. At age 40, calculate ASCVD risk. Gynecologic screening per ACOG age-based guidelines (Pap, pelvic exams). 7) Patient education: PCOS is chronic, multifactorial, not curable but highly manageable. Insulin resistance underlying ~70% of PCOS. Fertility: PCOS is leading cause of anovulatory infertility but highly treatable with ovulation induction (clomiphene/letrozole, ~80% ovulation rate, ~50% pregnancy rate per cycle); refer to reproductive endocrinology if pregnancy desired after lifestyle optimization or no spontaneous ovulation within 6 months. Cardiovascular/metabolic risk increased; lifestyle critical. Psychological support offered; screen for depression/anxiety. 8) Red flags: Sudden severe abdominal/pelvic pain (ovarian torsion/rupture), heavy bleeding with hemodynamic instability (anemia, transfusion need), chest pain/SOB (VTE/MI—rare with OCP but consider), severe headache/visual changes with OCP (discontinue, evaluate migraine with aura)."
    }
  },

  {
    id: "p24",
    last: "Torres",
    first: "Maya",
    mrn: "TR-100455",
    dob: "2002-08-18",
    sex: "F",
    room: "—",
    admitAt: daysAgo(0),
    attending: "Unassigned",
    team: "Unassigned",
    codeStatus: "Full Code",
    chiefComplaint: "Migratory joint pain, fever, and a rash on the hands for 4 days",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "Disseminated gonococcal infection (arthritis-dermatitis syndrome)",
      "Chlamydia trachomatis coinfection"
    ],
    homeMeds: [
      "Ethinyl estradiol/norethindrone (combined oral contraceptive) daily",
      "Ibuprofen 400 mg PRN for joint pain"
    ],
    vitals: {
      temp: 100.9,
      hr: 98,
      bp: "112/68",
      rr: 16,
      spo2: 99,
      pain: 6
    },
    labProfile: {
      wbc: 12.4,
      hgb: 12.8,
      hct: 38,
      plt: 310,
      na: 138,
      k: 4,
      cl: 101,
      co2: 24,
      bun: 12,
      cr: 0.7,
      glu: 92,
      esr: 42,
      crp: 38,
      rf: 0,
      ana: 0,
      lymeab: 0,
      synWbc: 18000,
      synPmn: 75,
      synAppear: 3,
      synViscosity: 0,
      synGlucose: 40
    },
    labTextProfile: {
      bloodcx: "No growth at 24 hours. Final results in 5 days if no growth.",
      stiNaat: "Neisseria gonorrhoeae NAAT (endocervical): Positive. Chlamydia trachomatis NAAT (endocervical): Positive.",
      hivAgAb: "Non-reactive.",
      rpr: "Non-reactive."
    },
    imagingFindings: {
      xrExtremity: {
        findings: "Small joint effusion of the left knee. No fracture, dislocation, periosteal reaction, or erosive changes. No chondrocalcinosis.",
        impression: "Nonspecific joint effusion; no acute osseous abnormality."
      }
    },
    seedHP: {
      cc: "Migratory joint pain, fever, and a rash on the hands for 4 days",
      hpi: "24-year-old woman with 4 days of migratory joint pain beginning in the right wrist and progressing to involve the left knee and right ankle, associated with subjective fever, malaise, and new painless skin lesions on the hands. Reports mild vaginal discharge over the past week attributed to her menstrual cycle, and a new sexual partner over the past 2 months with inconsistent condom use.",
      pmh: "No chronic medical conditions.",
      psh: "None.",
      meds: "Combined oral contraceptive pill daily; ibuprofen 400 mg PRN for joint pain.",
      allergies: "NKDA.",
      fhx: "Mother: hypothyroidism. Father: hypertension. Sibling(s): noncontributory.",
      shx: "Works as a barista. Sexually active with a new male partner over the past 2 months; inconsistent condom use. Denies tobacco use. Drinks alcohol socially. Denies recreational drug use. Vaccinations up to date.",
      ros: "General: fever, malaise. Skin: painless bumps on hands/wrist. Genitourinary: mild vaginal discharge, denies dysuria. Musculoskeletal: migratory joint pain and swelling in right wrist, left knee, right ankle. All other systems negative.",
      pe: "Vitals — BP 112/68, HR 98, RR 16, SpO2 99%, Temp 100.9F. Scattered pustular skin lesions on dorsal hands/wrist. Mucopurulent, friable cervical discharge on speculum exam. Tenosynovitis of the right wrist, left knee effusion, right ankle swelling. Remainder of exam unremarkable.",
      studies: "Neisseria gonorrhoeae NAAT (endocervical): positive. Chlamydia trachomatis NAAT (endocervical): positive. HIV Ag/Ab: non-reactive. RPR: non-reactive. Blood cultures x2: no growth at 24 hours, pending final. Synovial fluid (left knee), obtained via arthrocentesis: WBC 18,000/µL with 75% PMNs, Gram stain negative, culture pending. ESR 42 mm/hr, CRP 38 mg/L. Rheumatoid factor, ANA, and Lyme antibody all negative. Left knee X-ray: small effusion, no fracture or erosive changes.",
      assessment: "1) Disseminated gonococcal infection (arthritis-dermatitis syndrome) 2) Chlamydia trachomatis coinfection",
      plan: "Admit for IV ceftriaxone 1 g q24h with step-down to oral therapy to complete a 7-day minimum course; doxycycline 100 mg PO BID x7 days for confirmed chlamydia coinfection; orthopedic arthrocentesis of the left knee; HIV/syphilis screening; partner notification and treatment; NSAIDs for pain; ID/rheumatology consultation if not improving in 48–72 hours."
    }
  },

  {
    id: "p25",
    last: "Turner",
    first: "Ashley",
    mrn: "TR-100387",
    dob: "1997-03-12",
    sex: "F",
    room: "OB/GYN Clinic – Exam 2",
    admitAt: daysAgo(0),
    attending: "Dr. Renee Castellano",
    team: "Women's Health",
    codeStatus: "Full Code",
    chiefComplaint: "Redness, pain, and warmth of the left breast with fever and chills for 2 days.",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "G1P1, 3 weeks postpartum (uncomplicated spontaneous vaginal delivery)",
      "Exclusively breastfeeding",
      "Areolar fissure, left nipple"
    ],
    homeMeds: [
      "Prenatal multivitamin 1 tablet PO daily",
      "Ibuprofen 400 mg PO PRN pain",
      "Docusate sodium 100 mg PO BID"
    ],
    vitals: {
      temp: 101.4,
      hr: 102,
      bp: "118/72",
      rr: 16,
      spo2: 98,
      pain: 7
    },
    labProfile: {
      wbc: 13.8,
      hgb: 11.8,
      hct: 35,
      plt: 310
    },
    imagingFindings: {
      usBreast: {
        findings: "Left breast, upper-outer quadrant: skin thickening and heterogeneous hypoechoic subcutaneous tissue without a discrete anechoic fluid collection. No drainable fluid collection identified.",
        impression: "Findings consistent with inflammatory changes of lactational mastitis; no discrete abscess identified."
      }
    },
    seedHP: {
      cc: "Redness, pain, and warmth of the left breast with fever and chills for 2 days.",
      hpi: "29-year-old G1P1 female, 3 weeks postpartum from an uncomplicated vaginal delivery, presents with 2 days of progressive left breast pain, redness, and warmth in the upper-outer quadrant. Exclusively breastfeeding; several missed/delayed feeds this week led to engorgement that did not fully resolve with nursing. A small areolar fissure developed about a week ago from latch difficulty. Over the last 24 hours she has developed subjective fever, chills, and malaise, with throbbing pain that worsens with nursing on the affected side but improves after the breast is emptied. She has continued to breastfeed on that side and is anxious about infant safety. Denies cough, dysuria, or abdominal pain.",
      pmh: "Unremarkable. No diabetes, autoimmune disease, or prior breast disease.",
      psh: "None.",
      meds: "Prenatal multivitamin 1 tablet PO daily; ibuprofen 400 mg PO PRN pain; docusate sodium 100 mg PO BID.",
      allergies: "NKDA.",
      fhx: "Mother — breast cancer at age 62 (postmenopausal), in remission. Father — hypertension.",
      shx: "Married, stay-at-home parent (first child). Denies tobacco, alcohol, or recreational drug use. Vaccinations up to date. Reports early nipple soreness/cracking in the first two postpartum weeks while establishing latch.",
      ros: "Positive: subjective fever, chills, malaise, fatigue; left breast redness/warmth/tenderness; tender left axillary lump. Negative: cough, dyspnea, chest pain, dysuria, abdominal pain, depressed mood/SI.",
      pe: "Temp 101.4°F, HR 102, BP 118/72, RR 16, SpO2 98% RA. Left breast, upper-outer quadrant, with a well-demarcated wedge-shaped area of erythema ~6x4 cm, warm, tender, mild peau d'orange, without fluctuance; firm non-fluctuant area beneath consistent with inflamed lobule. Small superficial areolar fissure, no purulent drainage. Right breast unremarkable. Single tender mobile ~1 cm left axillary lymph node. Remainder of exam unremarkable; uterine fundus not palpable (expected postpartum involution).",
      studies: "CBC: WBC 13.8 (H) with 78% segs and 8% bands (left shift), Hgb 11.8 (L, physiologic postpartum), Hct 35 (L), platelets 310. CMP within normal limits. Left breast ultrasound (obtained at 60h for persistent induration): skin thickening and heterogeneous hypoechoic subcutaneous tissue without a discrete anechoic fluid collection — no drainable abscess.",
      assessment: "1) Left lactational mastitis, upper-outer quadrant, secondary to milk stasis and an areolar fissure portal of entry, without sonographic evidence of abscess. 2) Areolar skin fissure, left nipple, secondary to latch difficulty. 3) Mild postpartum (physiologic) anemia, incidental, asymptomatic.",
      plan: "1) Continue breastfeeding/pumping on the affected side — do not wean. 2) Dicloxacillin 500 mg PO QID x10–14 days (or cephalexin 500 mg PO QID); avoid TMP-SMX given infant age <1 month (kernicterus risk). 3) Ibuprofen PRN pain/inflammation. 4) Warm compress before feeds, cold after; massage toward nipple during feeds. 5) Lactation consultation this week for latch correction and fissure care. 6) Reassess in 48–72h; obtain breast ultrasound if fluctuant mass develops or no improvement — would need I&D if abscess confirmed. 7) If erythema/skin changes persist despite adequate antibiotics, refer for imaging ± biopsy to exclude inflammatory breast carcinoma. 8) Reassure breastfeeding is safe to continue throughout treatment."
    }
  },

  {
    id: "p26",
    last: "Dawkins",
    first: "Rachel",
    mrn: "TR-100467",
    dob: "1997-02-14",
    sex: "F",
    room: "Clinic 3",
    admitAt: daysAgo(0),
    attending: "Dr. Priya Nandakumar",
    team: "Women's Health",
    codeStatus: "Full Code",
    chiefComplaint: "Right lower quadrant pelvic pain x1 week, worsening x2 days, with amenorrhea and scant vaginal spotting",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "Type 2 diabetes mellitus, poorly controlled",
      "Primary hypothyroidism (Hashimoto thyroiditis)",
      "Polycystic ovary syndrome (historical)"
    ],
    homeMeds: [
      "Metformin 1000 mg PO BID (nonadherent)",
      "Levothyroxine 75 mcg PO daily (nonadherent)",
      "Multivitamin OTC PRN"
    ],
    vitals: {
      temp: 98.4,
      hr: 98,
      bp: "108/68",
      rr: 16,
      spo2: 99,
      pain: 5
    },
    labProfile: {
      glu: 214,
      wbc: 8.9,
      hgb: 11.2,
      hct: 33.8,
      plt: 241,
      na: 138,
      k: 4.2,
      cl: 101,
      co2: 24,
      bun: 14,
      cr: 0.8,
      tsh: 9.4,
      ft4: 0.8,
      hba1c: 9.8,
      hcgqual: 1,
      hcgquant: 1610
    },
    labTextProfile: {
      typescreen: "Blood type O positive. Antibody screen: negative."
    },
    priorRecords: {
      labs: [
        {
          date: "2026-08-25",
          panelId: "hcgQuant",
          values: {
            hcgquant: 1450
          },
          orderedBy: "Outside records (Day 1 draw)"
        }
      ]
    },
    imagingFindings: {
      usPelvis: {
        findings: "Uterus anteverted, normal size and contour, endometrial stripe 9 mm, no intrauterine gestational sac identified. Right adnexa contains a 2.8 cm complex extraovarian mass with a thick echogenic tubal ring, no visible fetal pole or cardiac activity. Moderate free fluid with low-level internal echoes in the posterior cul-de-sac, concerning for hemoperitoneum; no sonographic evidence of frank tubal rupture. Left ovary and adnexa unremarkable.",
        impression: "Findings consistent with right tubal ectopic pregnancy."
      }
    },
    activeMeds: [
      {
        drug: "Metformin",
        dose: "1000 mg",
        route: "PO",
        frequency: "BID",
        indication: "Type 2 diabetes mellitus",
        startDate: "2021-06-10"
      },
      {
        drug: "Levothyroxine",
        dose: "75 mcg",
        route: "PO",
        frequency: "Daily",
        indication: "Primary hypothyroidism",
        startDate: "2019-09-02"
      }
    ],
    seedHP: {
      cc: "Right lower quadrant pelvic pain x1 week, worsening x2 days, with amenorrhea and scant vaginal spotting",
      hpi: "29-year-old woman with poorly controlled type 2 diabetes and undertreated hypothyroidism presents to the outpatient women's health clinic with one week of dull, intermittent right lower quadrant pelvic pain that has become sharper and more constant over the past two days. Last menstrual period was approximately 7 weeks ago, lighter and shorter than usual. Reports 3 days of scant dark brown vaginal spotting, not enough to require a pad. Denies heavy vaginal bleeding, syncope, or dizziness. Intermittent nausea without vomiting. Has not taken a home pregnancy test. Reports mild right shoulder discomfort since yesterday, attributed by the patient to sleeping awkwardly. Denies fever, dysuria, urinary frequency, vaginal discharge, or diarrhea. Admits inconsistent metformin and levothyroxine adherence over the past 2-3 months due to an insurance change and difficulty affording refills. Reports fatigue and unintentional 4-lb weight gain over 2 months.",
      pmh: "Type 2 diabetes mellitus (diagnosed age 24, currently poorly controlled per patient report). Primary hypothyroidism (diagnosed age 22, Hashimoto thyroiditis by prior antibody testing). Polycystic ovary syndrome, historical diagnosis in adolescence, not currently followed. Chlamydial cervicitis/salpingitis treated at age 23.",
      psh: "None.",
      meds: "Metformin 1000 mg PO BID (nonadherent); levothyroxine 75 mcg PO daily (nonadherent); OTC multivitamin taken inconsistently.",
      allergies: "NKDA.",
      fhx: "Mother — type 2 diabetes mellitus, hypothyroidism. Father — hypertension, coronary artery disease diagnosed age 58. One sister, healthy.",
      shx: "Works full-time as a restaurant server. Cohabitating with a male partner of 3 years; sexually active, inconsistent condom use, no other contraception. Denies tobacco use. Alcohol socially, 2-3 drinks per week, last drink 2 weeks ago. Denies recreational drug use. Vaccinations up to date.",
      ros: "Positive for fatigue, cold intolerance, unintentional weight gain, intermittent polyuria/polydipsia, nausea, right lower quadrant pain, 7-week amenorrhea, scant vaginal spotting, mild right shoulder discomfort. Negative for fever, syncope, heavy vaginal bleeding, dysuria, vaginal discharge, diarrhea.",
      pe: "BP 108/68, HR 98, RR 16, SpO2 99% RA, T 98.4F. Alert, mildly uncomfortable, non-toxic appearing. Mild non-tender diffuse thyroid enlargement on palpation, no discrete nodules. Abdomen soft with mild right lower quadrant tenderness, no rebound or guarding. Pelvic exam: scant dark blood at the cervical os, cervix closed; mild right adnexal tenderness and mild right-sided cervical motion tenderness without a clearly palpable mass; uterus normal size and non-tender. No tenderness or restricted range of motion of the right shoulder on exam (referred pain, not musculoskeletal in origin).",
      studies: "Urine/serum qualitative pregnancy test: positive. Quantitative serum beta-hCG: Day 1 1,450 mIU/mL; Day 3 (48-hour recheck) 1,610 mIU/mL (+11%, a suboptimal rise; an expected rise in a viable intrauterine pregnancy is at least 35% over 48 hours). Transvaginal pelvic ultrasound: uterus anteverted, normal size and contour, endometrial stripe 9 mm, no intrauterine gestational sac identified. Right adnexa contains a 2.8 cm complex extraovarian mass with a thick echogenic tubal ring, no visible fetal pole or cardiac activity. Moderate free fluid with low-level internal echoes in the posterior cul-de-sac, concerning for hemoperitoneum; no sonographic evidence of frank tubal rupture. Left ovary and adnexa unremarkable. Impression: findings consistent with right tubal ectopic pregnancy. HbA1c 9.8%. TSH 9.4 (elevated), free T4 0.8 (low-normal), consistent with undertreated hypothyroidism. CBC and CMP otherwise unremarkable aside from hyperglycemia. Blood type O positive, antibody screen negative.",
      assessment: "1) Ectopic pregnancy, unruptured, right tubal, hemodynamically stable. 2) Type 2 diabetes mellitus, poorly controlled, with medication nonadherence. 3) Hypothyroidism, undertreated, likely secondary to medication nonadherence.",
      plan: "1) Confirm hemodynamic stability with repeat vitals and orthostatics; obtain type and screen; administer Rh(D) immune globulin if Rh-negative. 2) Evaluate eligibility for medical management with methotrexate (hemodynamically stable, beta-hCG generally <5,000 mIU/mL, no fetal cardiac activity, no renal/hepatic contraindications); confirm renal function given comorbid diabetes prior to dosing. 3) Arrange serial beta-hCG per methotrexate protocol or surgical referral (salpingostomy/salpingectomy) if criteria for medical management are not met or the patient prefers surgery. 4) Provide explicit return precautions for rupture symptoms: worsening or severe abdominal/pelvic pain, dizziness or syncope, heavy vaginal bleeding, or worsening shoulder pain. 5) Diabetes: reinforce metformin adherence, address medication access/cost barriers via social work or pharmacy assistance, counsel on the importance of glycemic control prior to future pregnancy. 6) Thyroid: reinforce levothyroxine adherence, recheck TSH after adherence is reestablished, counsel on the link between undertreated hypothyroidism and subfertility/early pregnancy loss. 7) Coordinate follow-up with primary care or endocrinology for ongoing diabetes and thyroid management."
    }
  },

  {
    id: "p27",
    last: "Heyward",
    first: "Marcus",
    mrn: "TR-100479",
    dob: "2003-06-14",
    sex: "M",
    room: "UR-4",
    admitAt: daysAgo(0),
    attending: "Dr. A. Whitfield",
    team: "Orthopedics / Urgent Care",
    codeStatus: "Full Code",
    chiefComplaint: "Right knee pain, swelling, and instability after plant-and-pivot injury during soccer practice.",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "Acute right ACL tear (suspected complete, midsubstance)",
      "Acute traumatic hemarthrosis, right knee",
      "Reactive sinus tachycardia (pain-mediated)"
    ],
    homeMeds: [
      "Ibuprofen 400 mg PO PRN pain"
    ],
    vitals: {
      temp: 98.6,
      hr: 96,
      bp: "128/78",
      rr: 16,
      spo2: 99,
      pain: 6
    },
    labProfile: {
      wbc: 10.2,
      hgb: 15.2,
      hct: 44,
      plt: 278,
      na: 139,
      k: 4.1,
      cl: 102,
      co2: 25,
      bun: 14,
      cr: 0.9,
      glu: 92,
      ast: 22,
      alt: 18,
      alkphos: 68,
      tbili: 0.8,
      albumin: 4.5,
      tprotein: 7,
      uacolor: 0,
      uaclarity: 0,
      uasg: 1.018,
      uaph: 6,
      uaprotein: 0,
      uaglucose: 0,
      uaketones: 0,
      uablood: 0,
      ualeukest: 0,
      uanitrites: 0,
      uawbc: 0,
      uarbc: 0,
      uacasts: 0,
      uabacteria: 0
    },
    imagingFindings: {
      xrExtremity: {
        findings: "No acute fracture or dislocation. Cortical margins of the distal femur, proximal tibia, and fibular head are intact. A small cortical irregularity consistent with a Segond fracture pattern (avulsion at the lateral tibial rim, approximately 4 mm) is identified — a pathognomonic radiographic sign of ACL disruption. Moderate periarticular soft tissue swelling. Joint space is maintained. No osseous erosion or periosteal reaction.",
        impression: "Segond fracture of the lateral tibial rim — pathognomonic for ACL tear. Moderate soft tissue swelling consistent with hemarthrosis. No tibial plateau fracture. MRI right knee strongly recommended."
      },
      ekg: {
        tracing: { pattern: "normal", rate: 96, pr: 0.16 },
        findings: "Sinus tachycardia at 96 bpm. Normal axis. Normal PR interval (160 ms). Normal QRS duration. No ST-T wave changes. No prior EKG available for comparison.",
        impression: "Sinus tachycardia. No acute ischemic changes. Clinical context: pain-mediated sympathetic activation in setting of acute musculoskeletal injury."
      }
    },
    priorRecords: {
      labs: [
        {
          date: "2026-07-02",
          panelId: "cbc",
          values: {
            wbc: 6.8,
            hgb: 15.8,
            hct: 46,
            plt: 265,
            segs: 58,
            lymphs: 30,
            monos: 5,
            eos: 2,
            baso: 0.4,
            bands: 3
          },
          orderedBy: "Pre-season physical (outside records)"
        },
        {
          date: "2026-07-02",
          panelId: "cmp",
          values: {
            na: 141,
            k: 4,
            cl: 103,
            co2: 26,
            bun: 13,
            cr: 0.88,
            glu: 88,
            ast: 19,
            alt: 16,
            alkphos: 65,
            tbili: 0.7,
            albumin: 4.6,
            tprotein: 7.1
          },
          orderedBy: "Pre-season physical (outside records)"
        }
      ]
    },
    seedHP: {
      cc: "Right knee pain, swelling, and instability after plant-and-pivot injury during soccer practice.",
      hpi: "Marcus Heyward is a 22-year-old male collegiate soccer midfielder presenting approximately 3 hours after an acute right knee injury sustained during practice. While planting his right foot and pivoting to change direction, he felt and heard an audible 'pop,' immediately fell to the ground, and was unable to bear weight. He reports sharp pain at the time of injury, now described as deep aching pressure with a strong sensation of joint instability ('it went out from under him'). Pain rated 8/10 at time of injury, now 6/10 at rest. No prior knee injuries. The athletic trainer applied ice and compression on the field. He took ibuprofen 400 mg approximately 2 hours ago with minimal relief.",
      pmh: "No chronic medical conditions. Healthy collegiate athlete. No prior musculoskeletal injuries.",
      psh: "None.",
      meds: "Ibuprofen 400 mg orally as needed (taken once 2 hours ago).",
      allergies: "NKDA.",
      fhx: "Father: Hypertension (lisinopril). Mother: Healthy. Sister: Healthy.",
      shx: "Collegiate soccer midfielder. Single, dormitory resident. Occasional social alcohol use (1-2 drinks on weekends). Denies tobacco and recreational drug use. Vaccinations up to date.",
      ros: "Positive: right knee pain, swelling, instability, inability to bear weight, anxiety about athletic career. Negative: fever, chills, headache, chest pain, shortness of breath, nausea, vomiting, numbness or tingling in the right foot (beyond pain-limited function), prior joint hyperlaxity.",
      pe: "Vitals: BP 128/78 mmHg, HR 96 bpm, RR 16, SpO2 99% RA, Temp 98.6 F, Ht 5'11\", Wt 175 lbs. General: Well-developed young male in mild-moderate distress, splinting right knee at approximately 20 degrees of flexion. Skin: Abrasions over right anterior knee; no lacerations or ecchymosis. CV: RRR, S1/S2, no murmurs; distal pulses 2+ bilateral. Right knee (primary): Marked hemarthrosis with visibly distended joint and tense effusion; ballottement of patella positive; limited ROM (extension to 10 degrees, flexion to 80 degrees). Lachman test POSITIVE (Grade 2; soft endpoint, 5-8 mm translation). Anterior Drawer test POSITIVE. Pivot Shift test POSITIVE. McMurray equivocal (limited by guarding). Valgus/varus stress tests negative. Posterior Drawer negative. Fibular head nontender. Peroneal nerve intact. Neuro: Sensation intact L3-S1 bilateral; motor 5/5 except knee extension 4/5 right (pain-limited).",
      studies: "CBC and CMP unremarkable aside from a mild reactive leukocytosis. Urinalysis normal. Right knee radiographs (AP, lateral, tunnel views) with a Segond fracture, pathognomonic for ACL disruption. 12-lead EKG with sinus tachycardia, pain-mediated, no ischemic changes.",
      assessment: "1) Acute right ACL tear — complete midsubstance tear strongly suspected based on mechanism (noncontact plant-and-pivot), immediate hemarthrosis, audible pop, and three concordant positive ligamentous tests (Lachman, Anterior Drawer, Pivot Shift). MRI right knee ordered urgently. 2) Acute traumatic hemarthrosis, right knee — tense effusion in setting of ACL injury. RICE protocol initiated; aspiration deferred. 3) Reactive sinus tachycardia — HR 96 bpm, pain-mediated sympathetic response; no primary cardiac etiology.",
      plan: "1) MRI right knee without contrast (urgent, 24-48 hours) to confirm ACL tear and exclude meniscal/ligamentous co-injury. 2) Right knee radiographs (AP, lateral, tunnel views) — Segond fracture identified on plain film. 3) RICE protocol: rest, ice, compression, elevation. 4) Knee immobilizer and crutches; strict non-weight-bearing right lower extremity. 5) Ibuprofen 600 mg orally q6-8h with food; acetaminophen 500-1000 mg q6-8h PRN adjunct. 6) Orthopedic surgery referral placed (appointment within 5-7 days with MRI results). 7) Prehabilitation physical therapy referral for pre-operative quad strengthening. 8) Athletic trainer and coaching staff notified; patient removed from all practice and play. 9) Return precautions: worsening swelling, numbness/tingling in right foot, vascular compromise — return to ED immediately."
    }
  },
  {
    id: "p28",
    last: "Torres",
    first: "Michael",
    mrn: "MR-100728",
    dob: "1981-09-01",
    sex: "M",
    room: "ED-6",
    admitAt: daysAgo(0),
    attending: "Dr. S. Patel",
    team: "Emergency Medicine",
    codeStatus: "Full Code",
    chiefComplaint: "Right-sided flank pain",
    allergies: [
      "NKDA"
    ],
    problemList: [
      "Acute right ureteral nephrolithiasis (6 mm stone)",
      "Moderate hydronephrosis",
      "Hypertension (chronic, elevated)",
      "Acute dehydration with prerenal azotemia"
    ],
    homeMeds: [
      "Lisinopril 10 mg PO daily",
      "Allopurinol 300 mg PO daily",
      "Ibuprofen 400 mg PO PRN"
    ],
    vitals: {
      temp: 98.6,
      hr: 102,
      bp: "142/88",
      rr: 20,
      spo2: 98,
      pain: 8
    },
    labProfile: {
      wbc: 7.2,
      rbc: 5.0,
      hgb: 14.5,
      hct: 43,
      plt: 218,
      na: 140,
      k: 4.3,
      cl: 103,
      co2: 24,
      bun: 22,
      cr: 1.3,
      glu: 98,
      ca: 9.1,
      uricacid: 7.5,
      uacolor: 3,
      uaclarity: 1,
      uasg: 1.027,
      uaph: 6.5,
      uablood: 3,
      uarbc: "TNTC"
    },
    priorRecords: {
      labs: [
        {
          date: "2026-01-15",
          panelId: "cbc",
          values: {
            wbc: 7.2,
            hgb: 14.5,
            hct: 43,
            plt: 218
          },
          orderedBy: "Annual physical"
        },
        {
          date: "2026-01-15",
          panelId: "cmp",
          values: {
            na: 140,
            k: 4.3,
            cl: 103,
            co2: 24,
            bun: 16,
            cr: 0.9,
            glu: 98
          },
          orderedBy: "Annual physical"
        }
      ],
      notes: [
        {
          date: "2026-01-15",
          provider: "Dr. Chen",
          title: "Annual Physical Exam",
          summary: "45-year-old male landscaper in for routine annual exam. Well-controlled hypertension on lisinopril. Recently started allopurinol for gout management (6 months). Good health maintenance. Vitals stable. Exam unremarkable. Advised on hydration importance given outdoor work."
        },
        {
          date: "2026-03-10",
          provider: "Dr. Patel",
          title: "Acute Gout Flare - Office Visit",
          summary: "Presented with acute gout flare affecting right great toe joint. Prescribed indomethacin 50 mg TID for 7 days. Pain resolved after 5 days per patient report."
        }
      ]
    },
    seedHP: {
      cc: "Right-sided flank pain",
      hpi: "45-year-old male presents to ED with acute onset right-sided flank pain that began 4 hours ago while working in yard. Pain is colicky in nature, radiating from right flank to right lower abdomen and groin. Pain severity 8/10, sharp, occurring in waves, associated with nausea without vomiting. Reports dysuria with bright red hematuria on initiation of micturition. Took two doses of ibuprofen without relief. Denies fever, recent trauma, or bowel changes. Mild generalized fatigue over past week attributed to work. Fluid intake minimal over 2-3 days (1-2 L water daily due to outdoor work).",
      pmh: "Hypertension (diagnosed 2015, well-controlled on lisinopril); Gout (diagnosed 2018, managed with allopurinol started 6 months ago)",
      psh: "Appendectomy at age 22, no complications",
      meds: "Lisinopril 10 mg PO daily, Allopurinol 300 mg PO daily, Ibuprofen 400 mg PO PRN",
      allergies: "NKDA",
      fhx: "Father: multiple episodes of nephrolithiasis (medically managed), hypertension; Mother: hypertension, type 2 diabetes; Brother: gout; Sister: unremarkable",
      shx: "Landscaper, married, denies tobacco. 2-3 beers weekly. Denies recreational drug use. Vaccinations current.",
      ros: "Positive: right flank pain (colicky, 8/10), right CVA tenderness, dysuria, hematuria, nausea, fatigue. Negative: fever, vomiting, recent trauma, bowel changes.",
      pe: "General: Alert, oriented x3, uncomfortable, restless, frequently shifting position. Skin: Warm, dry, no rashes or diaphoresis. HEENT: Normocephalic, atraumatic, conjunctivae clear, pupils ERRRL. Respiratory: Clear to auscultation bilaterally. Cardiovascular: Regular rate and rhythm, no murmurs. Abdomen: Soft, non-distended, active bowel sounds all quadrants, no rebound or guarding; notable right CVA tenderness with percussion. GU: External genitalia normal, no penile discharge. Musculoskeletal: Full ROM when not limited by pain. Neuro: Grossly intact, CN II-XII intact, motor and sensory intact.",
      studies: "UA with microscopy: hematuria (TNTC), no pyuria, specific gravity 1.027 (concentrated), pH 6.5 (acidic). CBC: WBC 7.2 (normal), Hemoglobin 14.5 (normal). CMP: BUN 22 (elevated, prerenal pattern), Creatinine 1.3 (elevated from baseline 0.9), Sodium 140 (normal), Potassium 4.3 (normal), other electrolytes normal. Glucose 98 (normal). Uric acid 7.5 (mildly elevated, patient on allopurinol).",
      assessment: "1. Acute right ureteral nephrolithiasis (6 mm radiolucent stone, likely uric acid composition) with moderate hydronephrosis and proximal ureteral dilation — confirmed by imaging\n2. Hypertension, currently elevated (BP 142/88)\n3. Acute dehydration with prerenal azotemia (BUN 22, Creatinine 1.3)",
      plan: "PAIN MANAGEMENT: IV ketorolac 30 mg or IV morphine 4-6 mg PRN for pain (NSAIDs preferred first-line). HYDRATION: Initiate IV normal saline at 200 mL/hr; goal urine output 1-2 mL/kg/hr. DIAGNOSTIC: Non-contrast CT abdomen/pelvis to confirm stone size, location, degree of hydronephrosis. LABORATORY: Urinalysis with microscopy and culture (completed); CMP and CBC (completed); consider 24-hour urine collection for metabolic workup (electrolytes, calcium, phosphate, citrate, uric acid) to guide preventive therapy. MEDICATIONS: Continue lisinopril. Cornerstone of medical stone therapy: urinary alkalinization with potassium citrate (titrate to pH 6.5-7.0 for uric acid stone dissolution; maintain 6.0-6.5 for prevention). For 6 mm ureteral stone with controlled pain and no infection: supportive care with consideration of alpha-blocker (tamsulosin 0.4 mg PO daily) to promote stone passage. EDUCATION: Counsel on expectant management and spontaneous passage potential; aggressive hydration target 2-3 L daily; strain urine to collect passed stone for composition analysis; dietary modification (↓ sodium, limit purine-rich foods, limit high-oxalate foods). FOLLOW-UP: 4-6 week observation window for uncomplicated stones ≤10 mm; repeat labs at 6 weeks (BUN, Creatinine, electrolytes); 24-hour urine metabolic panel at 6 weeks; primary care visit within 1 week to review imaging and confirm passage; urology referral if symptoms worsen, recurrent stones, or obstruction without passage in 2-4 weeks."
    },
    stages: [
      {
        name: "Baseline",
        description: "Initial ED presentation with acute symptoms",
        duration_hours: 0,
        valueOverrides: {}
      },
      {
        name: "Post-Imaging",
        description: "After non-contrast CT KUB confirms diagnosis",
        duration_hours: 2,
        valueOverrides: {
          assessment: "1. Confirmed: Acute right ureteral nephrolithiasis (6 mm radiolucent stone, likely uric acid composition) with moderate hydronephrosis and proximal ureteral dilation\n2. Hypertension, elevated (BP 142/88)\n3. Acute dehydration with prerenal azotemia (BUN 22, Creatinine 1.3)"
        }
      },
      {
        name: "Post-Pain-Control",
        description: "After IV analgesia and hydration initiated",
        duration_hours: 4,
        valueOverrides: {
          pain_level: "Pain improved to 6/10 with IV ketorolac",
          status: "More comfortable, able to rest; HR 98 (down from 102), BP 138/84 (improving with hydration)"
        }
      },
      {
        name: "24h-Follow-up",
        description: "24-hour post-ED visit assessment",
        duration_hours: 24,
        valueOverrides: {
          clinical_note: "Pain improved to 4/10. No fever. Adequate oral intake resumed. Urine output adequate without gross hematuria on latest void.",
          plan_update: "Continue conservative management with IV hydration, alpha-blocker therapy (tamsulosin 0.4 mg started), and urinary alkalinization with potassium citrate. Advised to strain urine for stone passage. Urology consultation scheduled if stone does not pass within 2-4 weeks or if symptoms worsen."
        }
      }
    ]
  }
];




  /* Quick lookup — includes both the built-in roster and any
     instructor/student-authored custom patients (see STATE.customPatients
     below). reindexPatients() is called after init and whenever a custom
     patient is added or removed. */
  const PATIENT_BY_ID = {};
  function applyPatientOverrides(p){
    const ov = STATE.patientOverrides && STATE.patientOverrides[p.id];
    if (!ov) return p;
    return Object.assign({}, p, ov,
      ov.vitals ? { vitals: Object.assign({}, p.vitals, ov.vitals) } : {}
    );
  }

  function getAllPatients(){
    const deleted = STATE.deletedPatientIds || [];
    return PATIENTS
      .filter(function(p){ return deleted.indexOf(p.id)===-1; })
      .map(applyPatientOverrides)
      .concat(STATE.customPatients||[]);
  }
  function reindexPatients(){
    Object.keys(PATIENT_BY_ID).forEach(function(k){ delete PATIENT_BY_ID[k]; });
    getAllPatients().forEach(function(p){ PATIENT_BY_ID[p.id] = p; });
  }

  /* ---------------------------------------------------------------
     NOTE TEMPLATES — field lists per note type. Seed data above
     supplies a `fields` object per H&P using these same keys; student-
     authored notes are built through the same template in the modal.
  --------------------------------------------------------------- */
  const NOTE_TEMPLATES = {
    hp: { label:'History & Physical', tag:'H&P', fields:[
      {key:'cc', label:'Chief Complaint'},
      {key:'hpi', label:'History of Present Illness'},
      {key:'pmh', label:'Past Medical History'},
      {key:'psh', label:'Past Surgical History'},
      {key:'meds', label:'Home Medications'},
      {key:'allergies', label:'Allergies'},
      {key:'fhx', label:'Family History'},
      {key:'shx', label:'Social History'},
      {key:'ros', label:'Review of Systems'},
      {key:'pe', label:'Physical Examination'},
      {key:'studies', label:'Labs / Imaging Reviewed'},
      {key:'assessment', label:'Assessment'},
      {key:'plan', label:'Plan'}
    ]},
    progress: { label:'Progress Note (SOAP)', tag:'Progress', fields:[
      {key:'subjective', label:'Subjective'},
      {key:'objective', label:'Objective (vitals, exam, interval studies)'},
      {key:'assessment', label:'Assessment'},
      {key:'plan', label:'Plan'}
    ]},
    consult: { label:'Consultation Note', tag:'Consult', fields:[
      {key:'service', label:'Consulting Service'},
      {key:'reason', label:'Reason for Consultation'},
      {key:'hpi', label:'History / Relevant Data'},
      {key:'exam', label:'Pertinent Exam Findings'},
      {key:'assessment', label:'Assessment'},
      {key:'recommendations', label:'Recommendations'}
    ]},
    procedure_note: { label:'Procedure Note', tag:'Procedure', fields:[
      {key:'procedure', label:'Procedure Performed'},
      {key:'indication', label:'Indication'},
      {key:'consent', label:'Consent'},
      {key:'provider', label:'Performing Provider / Assistants'},
      {key:'anesthesia', label:'Anesthesia / Sedation'},
      {key:'technique', label:'Technique / Description'},
      {key:'findings', label:'Findings / Specimens'},
      {key:'complications', label:'Complications'},
      {key:'condition', label:'Patient Condition at Conclusion'},
      {key:'plan', label:'Post-Procedure Plan'}
    ]},
    clinical: { label:'Clinical Note', tag:'Clinical', fields:[
      {key:'topic', label:'Note Topic / Reason'},
      {key:'body', label:'Clinical Note'},
      {key:'plan', label:'Plan / Follow-up'}
    ]},
    nursing: { label:'Nursing Note', tag:'Nursing', fields:[
      {key:'focus', label:'Focus / Nursing Concern'},
      {key:'data', label:'Data (subjective & objective findings)'},
      {key:'action', label:'Action (interventions performed)'},
      {key:'response', label:'Response (patient response / outcome)'},
      {key:'notified', label:'Provider Notified / Communication'}
    ]},
    nursing_assess: { label:'Nursing Assessment', tag:'Nsg Assess', fields:[
      {key:'general', label:'General / Level of Consciousness'},
      {key:'neuro', label:'Neurological'},
      {key:'cardio', label:'Cardiovascular'},
      {key:'resp', label:'Respiratory'},
      {key:'gi', label:'Gastrointestinal / Nutrition'},
      {key:'gu', label:'Genitourinary'},
      {key:'msk', label:'Musculoskeletal / Mobility'},
      {key:'skin', label:'Integumentary / Skin & Wounds'},
      {key:'pain', label:'Pain Assessment'},
      {key:'lines', label:'Lines, Drains & Devices'},
      {key:'psychosocial', label:'Psychosocial'},
      {key:'safety', label:'Safety / Fall Risk'}
    ]},
    discharge: { label:'Discharge Summary', tag:'Discharge', fields:[
      {key:'admitDate', label:'Admission Date'},
      {key:'dischargeDate', label:'Discharge Date'},
      {key:'admitDx', label:'Admitting Diagnosis'},
      {key:'dischargeDx', label:'Discharge Diagnosis'},
      {key:'course', label:'Hospital Course'},
      {key:'procedures', label:'Procedures Performed'},
      {key:'dischargeMeds', label:'Discharge Medications'},
      {key:'followup', label:'Follow-up / Discharge Instructions'},
      {key:'disposition', label:'Discharge Disposition'},
      {key:'condition', label:'Condition at Discharge'}
    ]}
  };

  function noteTitle(note){
    const patient = PATIENT_BY_ID[note.patientId];
    const tag = NOTE_TEMPLATES[note.type].tag;
    if (note.type==='hp') return tag+' — '+(patient?patient.first+' '+patient.last:'');
    if (note.type==='consult') return tag+(note.fields.service? (' — '+note.fields.service):'');
    if (note.type==='procedure_note') return tag+(note.fields.procedure ? ' — '+note.fields.procedure : '');
    if (note.type==='clinical') return tag+' Note'+(note.fields.topic ? ' — '+note.fields.topic : '');
    if (note.type==='nursing') return tag+' Note'+(note.fields.focus ? ' — '+note.fields.focus : '');
    if (note.type==='nursing_assess') return 'Nursing Assessment';
    return tag+' Note';
  }

  function compileNoteHtml(note){
    const tpl = NOTE_TEMPLATES[note.type];
    let html = '';
    tpl.fields.forEach(function(f){
      const val = (note.fields && note.fields[f.key]) ? note.fields[f.key] : '—';
      html += '<h4>'+escapeHtml(f.label)+'</h4><div>'+nl2br(val)+'</div>';
    });
    return html;
  }

  /* ---------------------------------------------------------------
     APP STATE + PERSISTENCE
  --------------------------------------------------------------- */
  const STATE = {
    clinicianName: '',
    currentPatientId: null,
    currentTab: 'overview',
    ordersSubTab: 'place',
    notes: {},   // patientId -> [ {id,type,author,timestamp,fields} ]
    orders: {},  // patientId -> [ {id,category,itemId,label,medData,orderedAt,resultAt,status,result,critical,expanded} ]
    orderCart: {},  // patientId -> [ {domain,itemId,label,medData} ] — staged/unsigned orders, session-only (never persisted)
    customPatients: [],  // instructor/student-authored patients, same shape as built-in PATIENTS entries
    patientOverrides: {},  // patientId -> partial demographic/vitals/clinical overrides for built-in patients
    deletedPatientIds: [],  // ids of built-in patients the instructor has removed from the list
    labOverrides: {},  // patientId -> { activeStageId, stages:[{id,label,profile:{compId:value},textProfile:{panelId:text}}] }
    vitals: {},  // patientId -> [ {id,timestamp,temp,hr,bp,rr,spo2,pain,note,historical} ]
    io: {}       // patientId -> [ {id,timestamp,category,type,amount,note} ]  category: 'intake'|'output'
  };

  function seedNotesForPatient(patient){
    return [{
      id: uid('note'),
      type: 'hp',
      author: patient.attending,
      timestamp: patient.admitAt + 45*60000,
      fields: patient.seedHP
    }];
  }

  /* ---------------------------------------------------------------
     CASE STAGE SEEDING
     A patient (built-in or imported) may carry `caseStages`: the facilitator
     stages that belong to the case itself, written in app.js alongside the
     rest of the case. Each stage is
       { label, cue?, profile:{compId:number}, textProfile:{panelId:text},
         imaging:{ studyId:{images?, tracing?, findings?, impression?} } }
     and has the same meaning as a stage built by hand in the Facilitator
     Panel. The first stage is the baseline and is active at start.
     Rules, so nothing a facilitator did is ever lost:
       - no saved stages for the patient      -> seed them
       - saved stages still exactly as seeded -> re-seed only if the case
                                                 file's stages have changed
       - facilitator edited the saved stages  -> never overwritten (the
                                                 Facilitator Panel has a
                                                 "Restore stages from case file"
                                                 button to opt back in)
  --------------------------------------------------------------- */
  function cloneJson(v){ return JSON.parse(JSON.stringify(v)); }

  function buildSeededLabEntry(p, prev){
    const stages = p.caseStages.map(function(s, i){
      const st = {
        id: i===0 ? 'stage_baseline' : 'stage_seed'+(i+1),
        label: (s && s.label) ? String(s.label) : (i===0 ? 'Baseline / Admission' : 'Stage '+(i+1)),
        profile: cloneJson((s && s.profile) || {}),
        textProfile: cloneJson((s && s.textProfile) || {})
      };
      if (s && s.imaging && Object.keys(s.imaging).length) st.imaging = cloneJson(s.imaging);
      if (s && s.cue) st.cue = String(s.cue);
      return st;
    });
    let active = stages[0].id;
    if (prev && prev.activeStageId && stages.some(function(s){ return s.id===prev.activeStageId; })) active = prev.activeStageId;
    return { activeStageId: active, stages: stages,
             seed: { sig: JSON.stringify(p.caseStages), snap: JSON.stringify(stages) } };
  }

  /* The one-stage, all-blank entry the Facilitator Panel creates just by being opened. */
  function isBlankDefaultLabEntry(entry){
    if (!entry || !Array.isArray(entry.stages) || entry.stages.length!==1) return false;
    const s = entry.stages[0];
    return s.id==='stage_baseline' && s.label==='Baseline / Admission' &&
      !Object.keys(s.profile||{}).length && !Object.keys(s.textProfile||{}).length &&
      !(s.imaging && Object.keys(s.imaging).length);
  }

  function seedCaseStagesFor(p){
    if (!p || !Array.isArray(p.caseStages) || !p.caseStages.length) return;
    const entry = STATE.labOverrides[p.id];
    if (entry && Array.isArray(entry.stages) && entry.stages.length){
      const untouched = entry.seed ? (JSON.stringify(entry.stages)===entry.seed.snap) : isBlankDefaultLabEntry(entry);
      if (!untouched) return;
      if (entry.seed && entry.seed.sig===JSON.stringify(p.caseStages)) return;
    }
    STATE.labOverrides[p.id] = buildSeededLabEntry(p, entry);
  }

  function initState(){
    const stored = loadStoredState();
    STATE.customPatients = (stored && Array.isArray(stored.customPatients)) ? stored.customPatients : [];
    STATE.patientOverrides = (stored && stored.patientOverrides && typeof stored.patientOverrides==='object') ? stored.patientOverrides : {};
    STATE.deletedPatientIds = (stored && Array.isArray(stored.deletedPatientIds)) ? stored.deletedPatientIds : [];
    STATE.labOverrides = (stored && stored.labOverrides && typeof stored.labOverrides==='object') ? stored.labOverrides : {};
    reindexPatients();
    getAllPatients().forEach(function(p){
      if (stored && stored.notes && stored.notes[p.id]){
        STATE.notes[p.id] = stored.notes[p.id];
      } else {
        STATE.notes[p.id] = seedNotesForPatient(p);
      }
      if (stored && stored.orders && stored.orders[p.id]){
        STATE.orders[p.id] = stored.orders[p.id];
      } else {
        STATE.orders[p.id] = buildPriorOrders(p);
      }
    });
    if (stored && typeof stored.clinicianName==='string') STATE.clinicianName = stored.clinicianName;
    STATE.vitals = (stored && stored.vitals && typeof stored.vitals==='object') ? stored.vitals : {};
    STATE.io     = (stored && stored.io     && typeof stored.io==='object')     ? stored.io     : {};
    // Seed admission vitals from patient.vitals if none recorded yet
    getAllPatients().forEach(function(p){
      if (!STATE.vitals[p.id]){
        STATE.vitals[p.id] = seedAdmissionVitals(p);
      }
      if (!STATE.io[p.id]) STATE.io[p.id] = [];
    });
    getAllPatients().forEach(function(p){ seedCaseStagesFor(p); });
    saveStoredState();
  }

  function rewindCaseStage(patientId){
    const entry = STATE.labOverrides[patientId];
    if (entry && entry.stages && entry.stages.length){
      entry.activeStageId = entry.stages[0].id;
    }
  }

  function resetPatientData(patientId){
    const p = PATIENT_BY_ID[patientId];
    STATE.notes[patientId] = seedNotesForPatient(p);
    STATE.orders[patientId] = buildPriorOrders(p);
    STATE.orderCart[patientId] = [];
    STATE.vitals[patientId] = seedAdmissionVitals(p);
    STATE.io[patientId] = [];
    rewindCaseStage(patientId);
    saveStoredState();
  }

  function resetAllData(){
    getAllPatients().forEach(function(p){
      STATE.notes[p.id] = seedNotesForPatient(p);
      STATE.orders[p.id] = buildPriorOrders(p);
      STATE.orderCart[p.id] = [];
      STATE.vitals[p.id] = seedAdmissionVitals(p);
      STATE.io[p.id] = [];
      rewindCaseStage(p.id);
    });
    saveStoredState();
  }

  function addCustomPatient(patient){
    STATE.customPatients.push(patient);
    reindexPatients();
    STATE.notes[patient.id] = seedNotesForPatient(patient);
    STATE.orders[patient.id] = buildPriorOrders(patient);
    STATE.vitals[patient.id] = seedAdmissionVitals(patient);
    STATE.io[patient.id] = [];
    seedCaseStagesFor(patient);
    saveStoredState();
  }

  function removeCustomPatient(patientId){
    STATE.customPatients = STATE.customPatients.filter(function(p){ return p.id!==patientId; });
    delete STATE.notes[patientId];
    delete STATE.orders[patientId];
    delete STATE.orderCart[patientId];
    reindexPatients();
    if (STATE.currentPatientId===patientId){
      STATE.currentPatientId = null;
      showView('viewList');
    }
    saveStoredState();
  }

  function randRangeMs(minSec, maxSec){
    return (minSec + Math.random()*(maxSec-minSec)) * 1000;
  }
  const FAST_IMAGING = {cxr:1, ekg:1, kub:1, xrExtremity:1};
  function getTurnaroundMs(category, itemId){
    if (category==='lab') return randRangeMs(6,14);
    if (category==='imaging') return FAST_IMAGING[itemId] ? randRangeMs(5,10) : randRangeMs(14,26);
    if (category==='procedure') return randRangeMs(10,20);
    if (category==='medication') return randRangeMs(3,8);
    return 8000;
  }

  function generateOrderResult(patient, order, clinicianName){
    if (order.category==='lab'){
      const built = buildLabResultText(patient, order.itemId);
      if (built.lines){
        order.critical = built.lines.some(function(l){ return l.flag==='C'; });
        return { kind:'numeric', lines: built.lines };
      }
      return { kind:'text', text: built.text };
    }
    if (order.category==='imaging'){
      const plan = resolveImagingPlan(patient, order.itemId);
      const res = { kind:'text', text: buildImagingReportText(patient, order.itemId, clinicianName, plan) };
      const refs = planToRefs(plan);
      if (refs.length) res.images = refs;
      return res;
    }
    if (order.category==='procedure'){
      return { kind:'text', text: buildProcedureNoteText(patient, order.itemId, clinicianName) };
    }
    if (order.category==='diet'){
      return { kind:'text', text: buildDietOrderText(order.itemId, clinicianName) };
    }
    if (order.category==='medication'){
      const built = order.medData
        ? buildCustomMedicationOrderText(patient, order.medData, clinicianName)
        : buildMedicationOrderText(patient, order.itemId, clinicianName);
      order.critical = built.critical;
      return { kind:'text', text: built.text };
    }
    return { kind:'text', text:'' };
  }

  /* Seed a single admission vitals record from the patient's baseline values */
  function seedAdmissionVitals(patient){
    const v = patient.vitals || {};
    return [{
      id: uid('vs'),
      timestamp: patient.admitAt,
      temp: v.temp || '98.6',
      hr:   v.hr   || '80',
      bp:   v.bp   || '120/80',
      rr:   v.rr   || '16',
      spo2: v.spo2 || '98',
      pain: v.pain || '0',
      note: 'Admission vitals',
      historical: false
    }];
  }

  function placeOrders(patientId, category, items){
    const patient = PATIENT_BY_ID[patientId];
    const now = Date.now();
    if (!STATE.orders[patientId]) STATE.orders[patientId] = [];
    items.forEach(function(item){
      const order = {
        id: uid('ord'),
        category: category,
        itemId: item.id,
        label: item.label,
        medData: item.medData || null,
        orderedBy: STATE.clinicianName || '(name not entered)',
        orderedAt: now,
        resultAt: now + getTurnaroundMs(category, item.id),
        status: 'pending',
        result: null,
        critical: false,
        expanded: false
      };
      STATE.orders[patientId].push(order);
    });
    saveStoredState();
  }

  function tickOrders(){
    let anyChanged = false;
    let changedCurrentPatient = false;
    const now = Date.now();
    Object.keys(STATE.orders).forEach(function(patientId){
      const list = STATE.orders[patientId];
      const patient = PATIENT_BY_ID[patientId];
      list.forEach(function(order){
        if (order.status==='pending' && now >= order.resultAt){
          order.result = generateOrderResult(patient, order, order.orderedBy);
          order.status = 'resulted';
          anyChanged = true;
          if (patientId===STATE.currentPatientId) changedCurrentPatient = true;
        }
      });
    });
    if (anyChanged){
      saveStoredState();
      if (changedCurrentPatient && STATE.currentTab==='orders'){
        renderOrdersPanel(PATIENT_BY_ID[STATE.currentPatientId]);
      }
      if (changedCurrentPatient && STATE.currentTab==='imaging' && panelImaging){
        renderImagingPanel(PATIENT_BY_ID[STATE.currentPatientId]);
      }
      if (document.getElementById('viewList').classList.contains('active')) renderPatientList();
    }
  }

  /* ---------------------------------------------------------------
     RENDER: Patient List
  --------------------------------------------------------------- */
  const patientTableBody = document.getElementById('patientTableBody');
  const patientCountEl = document.getElementById('patientCount');
  const searchInput = document.getElementById('searchInput');
  const patientTableHead = document.querySelector('table.ptable thead');

  /* Column sort state. key: one of room/name/age/chief/attending/code, or null
     for unsorted (falls back to natural/default order). dir: 1 asc, -1 desc. */
  const SORT_STATE = { key: null, dir: 1 };

  /* Comparable value extractors per sort key. Room and MRN-like strings often
     mix digits and letters (e.g., "410A"), so room sorts numerically on the
     leading digits with a string fallback for ties/non-numeric rooms. */
  function sortValue(p, key){
    switch(key){
      case 'room': {
        /* Purely numeric rooms (e.g., "4102", "4108B") sort as numbers.
           Non-numeric locations ("Clinic 3", "UR-4", blank/em-dash) are not
           real room numbers and must not interleave with inpatient rooms
           just because they contain a digit -- they sort alphabetically,
           after all numeric rooms, regardless of asc/desc direction. */
        const raw = String(p.room||'').trim();
        const isNumeric = /^\d+/.test(raw);
        if (isNumeric){
          return [0, parseInt(raw, 10)];
        }
        return [1, raw.toLowerCase()];
      }
      case 'name':
        return (p.last+' '+p.first).toLowerCase();
      case 'age':
        return calcAge(p.dob);
      case 'chief':
        return (p.chiefComplaint||'').toLowerCase();
      case 'attending':
        return (p.attending||'').toLowerCase();
      case 'code':
        return (p.codeStatus||'').toLowerCase();
      default:
        return 0;
    }
  }

  function applySortIndicators(){
    if (!patientTableHead) return;
    Array.prototype.forEach.call(patientTableHead.querySelectorAll('th.sortable'), function(th){
      const ind = th.querySelector('.sort-ind');
      const isActive = th.getAttribute('data-sort-key') === SORT_STATE.key;
      th.classList.toggle('sort-active', isActive);
      if (ind) ind.textContent = isActive ? (SORT_STATE.dir === 1 ? '▲' : '▼') : '';
    });
  }

  if (patientTableHead){
    patientTableHead.addEventListener('click', function(e){
      const th = e.target.closest('th.sortable');
      if (!th) return;
      const key = th.getAttribute('data-sort-key');
      if (SORT_STATE.key === key){
        SORT_STATE.dir = -SORT_STATE.dir;
      } else {
        SORT_STATE.key = key;
        SORT_STATE.dir = 1;
      }
      renderPatientList();
    });
  }

  /* Returns count of resulted, current-encounter lab orders that have never
     been expanded (viewed). Historical/prior labs are not counted -- they are
     reference material, not new results requiring attention. */
  function unreadLabCount(patientId){
    return (STATE.orders[patientId] || []).filter(function(o){
      return o.category === 'lab' &&
             o.status   === 'resulted' &&
             !o.historical &&
             !o.expanded;
    }).length;
  }

  function renderPatientList(){
    const q = (searchInput.value||'').trim().toLowerCase();
    const all = getAllPatients();
    const rows = all.filter(function(p){
      if (!q) return true;
      const hay = (p.first+' '+p.last+' '+p.room+' '+p.chiefComplaint+' '+(p.problemList||[]).join(' ')).toLowerCase();
      return hay.indexOf(q)>-1;
    });
    if (SORT_STATE.key){
      /* Compares scalars normally. For tuple values (currently: room ->
         [group, value]), the group index is direction-locked (numeric rooms
         always precede named locations, asc or desc) while only the value
         within a group flips with SORT_STATE.dir. */
      function cmp(va, vb){
        if (Array.isArray(va) && Array.isArray(vb)){
          if (va[0] !== vb[0]) return va[0] < vb[0] ? -1 : 1;
          if (va[1] < vb[1]) return -1 * SORT_STATE.dir;
          if (va[1] > vb[1]) return  1 * SORT_STATE.dir;
          return 0;
        }
        if (va < vb) return -1 * SORT_STATE.dir;
        if (va > vb) return  1 * SORT_STATE.dir;
        return 0;
      }
      rows.sort(function(a, b){
        const c = cmp(sortValue(a, SORT_STATE.key), sortValue(b, SORT_STATE.key));
        if (c !== 0) return c;
        /* Stable tie-break: last name, then first, keeps repeat sorts predictable. */
        const na = (a.last+' '+a.first).toLowerCase(), nb = (b.last+' '+b.first).toLowerCase();
        return na < nb ? -1 : (na > nb ? 1 : 0);
      });
    }
    applySortIndicators();
    patientCountEl.textContent = '('+rows.length+' of '+all.length+')';
    patientTableBody.innerHTML = rows.map(function(p){
      const age = calcAge(p.dob);
      const allergyChip = (p.allergies.length===1 && p.allergies[0]==='NKDA')
        ? '<span class="pchip">NKDA</span>'
        : '<span class="pchip allergy">'+escapeHtml(p.allergies.join(', '))+'</span>';
      const codeChip = p.codeStatus==='Full Code'
        ? '<span class="pchip code-full">Full Code</span>'
        : '<span class="pchip code-dnr">'+escapeHtml(p.codeStatus)+'</span>';
      const customChip = p.custom ? '<span class="pchip" style="margin-left:5px;">Custom</span>' : '';
      const oc = unreadLabCount(p.id);
      return '<tr data-pid="'+p.id+'" tabindex="0" role="link" aria-label="Open chart for '+escapeHtml(p.first)+' '+escapeHtml(p.last)+'">'+
        '<td>'+escapeHtml(p.room)+'</td>'+
        '<td><div class="pname">'+escapeHtml(p.last)+', '+escapeHtml(p.first)+customChip+'</div><div class="pmrn">'+escapeHtml(p.mrn)+'</div></td>'+
        '<td>'+age+' / '+p.sex+'</td>'+
        '<td>'+escapeHtml(p.chiefComplaint)+'</td>'+
        '<td>'+escapeHtml(p.attending)+'<br><span class="pmrn">'+escapeHtml(p.team)+'</span></td>'+
        '<td>'+codeChip+'</td>'+
        '<td>'+allergyChip+'</td>'+
        '<td>'+(oc? '<span class="badge-count">'+oc+'</span>' : '<span class="pmrn">—</span>')+'</td>'+
        '<td class="pact">'+
          (p.custom ? '<button class="backbtn" data-del-pid="'+p.id+'" type="button" style="padding:6px 9px;font-size:11px;">Remove</button>' : '')+
        '</td>'+
        '</tr>';
    }).join('') || '<tr><td colspan="9"><div class="empty-state">No patients match your search.</div></td></tr>';

    Array.prototype.forEach.call(patientTableBody.querySelectorAll('tr[data-pid]'), function(tr){
      tr.addEventListener('click', function(){ openChart(tr.getAttribute('data-pid')); });
      /* Keyboard access: row is focusable, Enter/Space opens the chart (ignore keys pressed on the Remove button). */
      tr.addEventListener('keydown', function(e){
        if (e.target !== tr) return;
        if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openChart(tr.getAttribute('data-pid')); }
      });
    });
    Array.prototype.forEach.call(patientTableBody.querySelectorAll('[data-del-pid]'), function(btn){
      btn.addEventListener('click', function(e){
        e.stopPropagation();
        const pid = btn.getAttribute('data-del-pid');
        const p = PATIENT_BY_ID[pid];
        if (!p) return;
        const ok = window.confirm('Remove custom patient '+p.first+' '+p.last+'? This deletes the patient and all of their notes and orders. This cannot be undone.');
        if (!ok) return;
        removeCustomPatient(pid);
        renderPatientList();
      });
    });
  }
  searchInput.addEventListener('input', renderPatientList);

  /* ---------------------------------------------------------------
     ADD CUSTOM PATIENT — Quick Builder form + JSON import.
     Both paths funnel through buildCustomPatientFromFields(), which
     fills in reasonable defaults for anything left blank so a minimal
     case (name, DOB, sex, chief complaint, HPI, assessment, plan) is
     enough to produce a usable chart.
  --------------------------------------------------------------- */
  function numOr(v, d){ const n = parseFloat(v); return isNaN(n) ? d : n; }
  function splitList(s){ return (s||'').split(',').map(function(x){ return x.trim(); }).filter(Boolean); }

  function buildCustomPatientFromFields(f){
    const allergies = (f.allergies && f.allergies.length) ? f.allergies : ['NKDA'];
    const homeMeds = f.homeMeds || [];
    const seed = f.seedHP || {};
    return {
      id: uid('cust'),
      custom: true,
      first: f.first, last: f.last, dob: f.dob, sex: f.sex,
      mrn: f.mrn || ('CUST-'+Math.floor(1000+Math.random()*9000)),
      room: f.room || '—',
      admitAt: Date.now(),
      attending: f.attending || 'Unassigned',
      team: f.team || 'Unassigned',
      codeStatus: f.codeStatus || 'Full Code',
      chiefComplaint: f.chiefComplaint,
      allergies: allergies,
      problemList: f.problemList || [],
      homeMeds: homeMeds,
      labProfile: f.labProfile || {},
      labTextProfile: f.labTextProfile || {},
      caseStages: Array.isArray(f.caseStages) && f.caseStages.length ? f.caseStages : undefined,
      priorRecords: {
        labs: (f.priorRecords && f.priorRecords.labs) || [],
        imaging: (f.priorRecords && f.priorRecords.imaging) || [],
        procedures: (f.priorRecords && f.priorRecords.procedures) || []
      },
      activeMeds: f.activeMeds || [],
      vitals: {
        temp: numOr(f.vitals && f.vitals.temp, 98.6),
        hr: numOr(f.vitals && f.vitals.hr, 80),
        bp: (f.vitals && f.vitals.bp) || '120/80',
        rr: numOr(f.vitals && f.vitals.rr, 16),
        spo2: numOr(f.vitals && f.vitals.spo2, 98),
        pain: numOr(f.vitals && f.vitals.pain, 0)
      },
      seedHP: {
        cc: f.chiefComplaint,
        hpi: seed.hpi,
        pmh: seed.pmh || 'None on file.',
        psh: seed.psh || 'None on file.',
        meds: seed.meds || (homeMeds.length ? homeMeds.join('; ') : 'None.'),
        allergies: seed.allergies || allergies.join(', ')+'.',
        fhx: seed.fhx || 'Noncontributory.',
        shx: seed.shx || 'Not obtained.',
        ros: seed.ros || 'Not obtained.',
        pe: seed.pe || 'Not documented.',
        studies: seed.studies || 'None on file.',
        assessment: seed.assessment,
        plan: seed.plan
      }
    };
  }

  const PATIENT_JSON_TEMPLATE = {
    first:'Jordan', last:'Ayers', dob:'1975-05-14', sex:'M',
    room:'4230', attending:'Dr. Sample Attending', team:'Medicine C', codeStatus:'Full Code',
    chiefComplaint:'3 days of worsening abdominal pain and vomiting',
    allergies:['NKDA'],
    problemList:['Type 2 diabetes mellitus'],
    homeMeds:[],
    vitals:{ temp:99.5, hr:98, bp:'128/82', rr:18, spo2:97, pain:6 },
    seedHP:{
      hpi:'50-year-old man with type 2 diabetes presents with 3 days of worsening periumbilical pain that has migrated to the right lower quadrant, associated with nausea, vomiting, and anorexia.',
      pmh:'Type 2 diabetes mellitus.', psh:'None.',
      meds:'Metformin 1000 mg BID.', allergies:'NKDA.',
      fhx:'Noncontributory.', shx:'Works as an accountant. No tobacco or alcohol use.',
      ros:'Positive for abdominal pain, nausea, vomiting, anorexia. Negative for diarrhea, hematochezia.',
      pe:'Low-grade fever. Tenderness to palpation in the right lower quadrant with voluntary guarding. Positive rebound tenderness.',
      studies:'WBC mildly elevated. CT abdomen/pelvis pending.',
      assessment:'1) Acute appendicitis, clinically suspected.',
      plan:'1) NPO, IV fluids, analgesia, antiemetics. 2) CT abdomen/pelvis. 3) Surgery consult for likely appendectomy. 4) Empiric antibiotics if perforation suspected.'
    },
    labProfile:{ cr:1.9, bun:34, k:4.6, hgb:10.4 },
    priorRecords:{
      labs:[
        { date:'2022-03-08', panelId:'bmp', values:{ cr:1.1, bun:16 }, orderedBy:'Primary care \u2014 outside records' },
        { date:'2023-02-14', panelId:'bmp', values:{ cr:1.4, bun:21 }, orderedBy:'Primary care \u2014 outside records' },
        { date:'2024-01-22', panelId:'bmp', values:{ cr:1.7, bun:28 }, orderedBy:'Nephrology \u2014 outside records' },
        { date:'2024-11-05', panelId:'cbc', values:{ hgb:10.8 }, orderedBy:'Nephrology \u2014 outside records' }
      ],
      imaging:[
        { date:'2024-01-22', typeId:'usRenal',
          findings:'Kidneys measure 8.9 cm on the right and 9.1 cm on the left, both small for body habitus with increased cortical echogenicity and loss of corticomedullary differentiation. No hydronephrosis.',
          impression:'Bilateral small, echogenic kidneys consistent with chronic medical renal disease.' }
      ],
      procedures:[
        { date:'2021-06-30', procId:'ivPeripheral', indication:'Contrast administration for outpatient imaging.' }
      ]
    },
    activeMeds:[
      { drug:'Metformin', dose:'1000 mg', route:'PO', frequency:'BID', indication:'Type 2 diabetes mellitus', startDate:'2019-04-02' },
      { drug:'Lisinopril', dose:'20 mg', route:'PO', frequency:'Daily', indication:'Hypertension, proteinuria', startDate:'2022-03-15' }
    ]
  };

  const patientModal = document.getElementById('patientModal');
  const psubBuild = document.getElementById('psubBuild');
  const psubImport = document.getElementById('psubImport');
  const pSubBtns = Array.prototype.slice.call(patientModal.querySelectorAll('.subtab-btn'));

  function closePatientModal(){ patientModal.classList.remove('open'); }
  document.getElementById('patientModalClose').addEventListener('click', closePatientModal);
  patientModal.addEventListener('click', function(e){ if (e.target===patientModal) closePatientModal(); });

  function setPatientSub(sub){
    pSubBtns.forEach(function(b){ b.classList.toggle('active', b.getAttribute('data-psub')===sub); });
    psubBuild.classList.toggle('active', sub==='build');
    psubImport.classList.toggle('active', sub==='import');
  }
  pSubBtns.forEach(function(b){ b.addEventListener('click', function(){ setPatientSub(b.getAttribute('data-psub')); }); });

  /* ---------------------------------------------------------------
     Prior-records row builders for the patient builder form. Rows are
     dynamic DOM rather than a fixed form because the number of prior
     results varies by case; each row's fields are read back at save time.
  --------------------------------------------------------------- */
  function histRowShell(kind, inner){
    return '<div class="hist-row" data-hist="'+kind+'">'+inner+
      '<button class="hist-del" type="button" title="Remove this entry" aria-label="Remove this entry">\u2715</button></div>';
  }

  function labPanelOptionsHtml(){
    return buildLabOrderGroups().map(function(g){
      return '<optgroup label="'+escapeHtml(g.category)+'">'+
        g.items.map(function(it){ return '<option value="'+escapeHtml(it.id)+'">'+escapeHtml(it.label)+'</option>'; }).join('')+
        '</optgroup>';
    }).join('');
  }
  function imagingOptionsHtml(){
    return buildImagingOrderGroups().map(function(g){
      return '<optgroup label="'+escapeHtml(g.category)+'">'+
        g.items.map(function(it){ return '<option value="'+escapeHtml(it.id)+'">'+escapeHtml(it.label)+'</option>'; }).join('')+
        '</optgroup>';
    }).join('');
  }
  function procedureOptionsHtml(){
    return buildProcedureOrderGroups().map(function(g){
      return '<optgroup label="'+escapeHtml(g.category)+'">'+
        g.items.map(function(it){ return '<option value="'+escapeHtml(it.id)+'">'+escapeHtml(it.label)+'</option>'; }).join('')+
        '</optgroup>';
    }).join('');
  }

  function npCurrentSex(){
    const el = document.getElementById('npSex');
    return el ? el.value : '';
  }

  function renderLabValueFieldsHtml(panelId, values){
    const panel = LAB_PANELS[panelId];
    if (!panel) return '';
    if (panel.kind==='text'){
      const v = (values && values.text) || '';
      return '<div class="field" style="margin:0;"><label>Result Text</label>'+
        '<textarea data-labtext rows="2" placeholder="leave blank for the default normal report">'+escapeHtml(v)+'</textarea></div>';
    }
    return '<div class="hist-vals">'+panel.components.map(function(c){
      const v = (values && values[c.id]!==undefined) ? values[c.id] : '';
      return '<div class="hist-val"><label>'+escapeHtml(c.label)+
        '<span class="hist-val-unit">'+escapeHtml(c.unit||'')+'</span></label>'+
        '<input type="text" data-comp="'+c.id+'" value="'+escapeHtml(String(v))+'" placeholder="'+labDefFor(c, npCurrentSex())+'"></div>';
    }).join('')+'</div>';
  }

  function addLabHistRow(entry){
    const host = document.getElementById('npLabRows');
    const e = entry || {};
    const wrap = document.createElement('div');
    wrap.innerHTML = histRowShell('lab',
      '<div class="hist-row-top">'+
        '<div class="field"><label>Date of Service</label><input type="date" data-date value="'+escapeHtml(e.date||'')+'"></div>'+
        '<div class="field"><label>Panel</label><select data-panel>'+labPanelOptionsHtml()+'</select></div>'+
        '<div class="field"><label>Source / Ordering Provider</label><input type="text" data-by value="'+escapeHtml(e.orderedBy||'')+'" placeholder="Outside records"></div>'+
      '</div>'+
      '<div class="hist-vals-host"></div>');
    const row = wrap.firstChild;
    host.appendChild(row);
    const sel = row.querySelector('[data-panel]');
    if (e.panelId) sel.value = e.panelId;
    const valsHost = row.querySelector('.hist-vals-host');
    function paint(){ valsHost.innerHTML = renderLabValueFieldsHtml(sel.value, (e.panelId===sel.value) ? e.values : null); }
    sel.addEventListener('change', paint);
    paint();
    row.querySelector('.hist-del').addEventListener('click', function(){ row.remove(); });
  }

  function addImgHistRow(entry){
    const host = document.getElementById('npImgRows');
    const e = entry || {};
    const wrap = document.createElement('div');
    wrap.innerHTML = histRowShell('img',
      '<div class="hist-row-top">'+
        '<div class="field"><label>Date of Service</label><input type="date" data-date value="'+escapeHtml(e.date||'')+'"></div>'+
        '<div class="field"><label>Study</label><select data-type>'+imagingOptionsHtml()+'</select></div>'+
        '<div class="field"><label>Source</label><input type="text" data-by value="'+escapeHtml(e.orderedBy||'')+'" placeholder="Outside records"></div>'+
      '</div>'+
      '<div class="field" style="margin-bottom:8px;"><label>Findings</label><textarea data-findings rows="2" placeholder="leave blank for the default normal report">'+escapeHtml(e.findings||'')+'</textarea></div>'+
      '<div class="field" style="margin:0;"><label>Impression</label><textarea data-impression rows="2" placeholder="leave blank for the default normal impression">'+escapeHtml(e.impression||'')+'</textarea></div>');
    const row = wrap.firstChild;
    host.appendChild(row);
    if (e.typeId) row.querySelector('[data-type]').value = e.typeId;
    row.querySelector('.hist-del').addEventListener('click', function(){ row.remove(); });
  }

  function addProcHistRow(entry){
    const host = document.getElementById('npProcRows');
    const e = entry || {};
    const wrap = document.createElement('div');
    wrap.innerHTML = histRowShell('proc',
      '<div class="hist-row-top">'+
        '<div class="field"><label>Date of Service</label><input type="date" data-date value="'+escapeHtml(e.date||'')+'"></div>'+
        '<div class="field"><label>Procedure</label><select data-proc>'+procedureOptionsHtml()+'</select></div>'+
        '<div class="field"><label>Source / Performed By</label><input type="text" data-by value="'+escapeHtml(e.orderedBy||'')+'" placeholder="Outside records"></div>'+
      '</div>'+
      '<div class="field" style="margin-bottom:8px;"><label>Indication</label><input type="text" data-indication value="'+escapeHtml(e.indication||'')+'" placeholder="leave blank for the default indication"></div>'+
      '<div class="field" style="margin:0;"><label>Procedure Note</label><textarea data-note rows="2" placeholder="leave blank for the default note">'+escapeHtml(e.note||'')+'</textarea></div>');
    const row = wrap.firstChild;
    host.appendChild(row);
    if (e.procId) row.querySelector('[data-proc]').value = e.procId;
    row.querySelector('.hist-del').addEventListener('click', function(){ row.remove(); });
  }

  function addMedHistRow(entry){
    const host = document.getElementById('npMedRows');
    const e = entry || {};
    const routes = ['PO','IV','IM','SC','SL','PR','Topical','Inhaled','Other'];
    const freqs = ['Daily','BID','TID','QID','Q4H','Q6H','Q8H','Q12H','Weekly','PRN','Continuous infusion','Once / STAT'];
    const wrap = document.createElement('div');
    wrap.innerHTML = histRowShell('med',
      '<div class="hist-row-top">'+
        '<div class="field"><label>Medication</label><input type="text" data-drug value="'+escapeHtml(e.drug||'')+'" placeholder="e.g., Lisinopril"></div>'+
        '<div class="field"><label>Dose</label><input type="text" data-dose value="'+escapeHtml(e.dose||'')+'" placeholder="e.g., 10 mg"></div>'+
        '<div class="field"><label>Start Date</label><input type="date" data-date value="'+escapeHtml(e.startDate||'')+'"></div>'+
      '</div>'+
      '<div class="hist-row-top">'+
        '<div class="field"><label>Route</label><select data-route>'+routes.map(function(r){ return '<option>'+r+'</option>'; }).join('')+'</select></div>'+
        '<div class="field"><label>Frequency</label><select data-freq>'+freqs.map(function(f){ return '<option>'+f+'</option>'; }).join('')+'</select></div>'+
        '<div class="field"><label>Indication</label><input type="text" data-indication value="'+escapeHtml(e.indication||'')+'" placeholder="e.g., hypertension"></div>'+
      '</div>');
    const row = wrap.firstChild;
    host.appendChild(row);
    if (e.route) row.querySelector('[data-route]').value = e.route;
    if (e.frequency) row.querySelector('[data-freq]').value = e.frequency;
    row.querySelector('.hist-del').addEventListener('click', function(){ row.remove(); });
  }

  /* Every unique numeric analyte across all panels, grouped by category, so a
     facilitator can set this admission's values without opening the Facilitator
     Panel separately. */
  function renderBaselineValueFieldsHtml(sex){
    return getUniqueLabComponentsGrouped().map(function(g){
      return '<details class="order-group"><summary>'+escapeHtml(g.category)+'</summary>'+
        '<div class="hist-vals">'+g.items.map(function(c){
          return '<div class="hist-val"><label>'+escapeHtml(c.label)+
            '<span class="hist-val-unit" data-refcomp="'+c.id+'">'+escapeHtml(c.unit||'')+', ref '+labRefText(c, sex)+'</span></label>'+
            '<input type="text" data-basecomp="'+c.id+'" placeholder="'+labDefFor(c, sex)+'"></div>';
        }).join('')+'</div></details>';
    }).join('');
  }

  function readBaselineValuesFromForm(){
    const profile = {};
    Array.prototype.forEach.call(document.querySelectorAll('[data-basecomp]'), function(inp){
      const v = inp.value.trim();
      if (v!=='' && !isNaN(parseFloat(v))) profile[inp.getAttribute('data-basecomp')] = parseFloat(v);
    });
    return profile;
  }

  function readPriorRecordsFromForm(){
    const labs = [];
    Array.prototype.forEach.call(document.querySelectorAll('#npLabRows .hist-row'), function(row){
      const date = row.querySelector('[data-date]').value;
      const panelId = row.querySelector('[data-panel]').value;
      if (!date || !panelId) return;
      const values = {};
      const textEl = row.querySelector('[data-labtext]');
      if (textEl){
        if (textEl.value.trim()) values.text = textEl.value.trim();
      } else {
        Array.prototype.forEach.call(row.querySelectorAll('[data-comp]'), function(inp){
          const v = inp.value.trim();
          if (v!=='' && !isNaN(parseFloat(v))) values[inp.getAttribute('data-comp')] = parseFloat(v);
        });
      }
      labs.push({ date:date, panelId:panelId, values:values, orderedBy: row.querySelector('[data-by]').value.trim() || undefined });
    });

    const imaging = [];
    Array.prototype.forEach.call(document.querySelectorAll('#npImgRows .hist-row'), function(row){
      const date = row.querySelector('[data-date]').value;
      const typeId = row.querySelector('[data-type]').value;
      if (!date || !typeId) return;
      imaging.push({
        date:date, typeId:typeId,
        findings: row.querySelector('[data-findings]').value.trim() || undefined,
        impression: row.querySelector('[data-impression]').value.trim() || undefined,
        orderedBy: row.querySelector('[data-by]').value.trim() || undefined
      });
    });

    const procedures = [];
    Array.prototype.forEach.call(document.querySelectorAll('#npProcRows .hist-row'), function(row){
      const date = row.querySelector('[data-date]').value;
      const procId = row.querySelector('[data-proc]').value;
      if (!date || !procId) return;
      procedures.push({
        date:date, procId:procId,
        indication: row.querySelector('[data-indication]').value.trim() || undefined,
        note: row.querySelector('[data-note]').value.trim() || undefined,
        orderedBy: row.querySelector('[data-by]').value.trim() || undefined
      });
    });

    const activeMeds = [];
    Array.prototype.forEach.call(document.querySelectorAll('#npMedRows .hist-row'), function(row){
      const drug = row.querySelector('[data-drug]').value.trim();
      if (!drug) return;
      activeMeds.push({
        drug: drug,
        dose: row.querySelector('[data-dose]').value.trim(),
        route: row.querySelector('[data-route]').value,
        frequency: row.querySelector('[data-freq]').value,
        indication: row.querySelector('[data-indication]').value.trim(),
        startDate: row.querySelector('[data-date]').value || undefined
      });
    });

    return { priorRecords: { labs:labs, imaging:imaging, procedures:procedures }, activeMeds: activeMeds };
  }

  function renderPatientBuilderForm(){
    psubBuild.innerHTML =
      '<div class="card"><h3>Identifying Information</h3>'+
        '<div class="field-row"><div class="field"><label>First Name *</label><input type="text" id="npFirst"></div>'+
          '<div class="field"><label>Last Name *</label><input type="text" id="npLast"></div></div>'+
        '<div class="field-row"><div class="field"><label>Date of Birth *</label><input type="date" id="npDob"></div>'+
          '<div class="field"><label>Sex *</label><select id="npSex"><option value="F">F</option><option value="M">M</option></select></div></div>'+
        '<div class="field-row"><div class="field"><label>Room</label><input type="text" id="npRoom" placeholder="e.g., 4210"></div>'+
          '<div class="field"><label>MRN</label><input type="text" id="npMrn" placeholder="auto-generated if blank"></div></div>'+
        '<div class="field-row"><div class="field"><label>Attending</label><input type="text" id="npAttending" placeholder="e.g., Dr. Jane Kim"></div>'+
          '<div class="field"><label>Team</label><input type="text" id="npTeam" placeholder="e.g., Medicine B"></div></div>'+
        '<div class="field"><label>Code Status</label><select id="npCodeStatus"><option>Full Code</option><option>DNR</option><option>DNR/DNI</option></select></div>'+
      '</div>'+
      '<div class="card"><h3>Clinical Snapshot</h3>'+
        '<div class="field"><label>Chief Complaint *</label><input type="text" id="npCc" placeholder="e.g., Fever and cough x3 days"></div>'+
        '<div class="field-row"><div class="field"><label>Allergies</label><input type="text" id="npAllergies" placeholder="comma-separated, or leave blank for NKDA"></div>'+
          '<div class="field"><label>Problem List</label><input type="text" id="npProblems" placeholder="comma-separated"></div></div>'+
        '<div class="field"><label>Home Medications</label><input type="text" id="npHomeMeds" placeholder="comma-separated"></div>'+
        '<div class="field-row" style="grid-template-columns:repeat(6,1fr);gap:8px;">'+
          '<div class="field"><label>Temp (\u00b0F)</label><input type="text" id="npTemp" placeholder="98.6"></div>'+
          '<div class="field"><label>HR</label><input type="text" id="npHr" placeholder="80"></div>'+
          '<div class="field"><label>BP</label><input type="text" id="npBp" placeholder="120/80"></div>'+
          '<div class="field"><label>RR</label><input type="text" id="npRr" placeholder="16"></div>'+
          '<div class="field"><label>SpO2 (%)</label><input type="text" id="npSpo2" placeholder="98"></div>'+
          '<div class="field"><label>Pain</label><input type="text" id="npPain" placeholder="0"></div>'+
        '</div>'+
      '</div>'+
      '<div class="card"><h3>Admission History &amp; Physical (seeds the chart\u2019s first note)</h3>'+
        '<div class="field"><label>History of Present Illness *</label><textarea id="npHpi" rows="3"></textarea></div>'+
        '<div class="field-row"><div class="field"><label>Past Medical History</label><textarea id="npPmh" rows="2"></textarea></div>'+
          '<div class="field"><label>Past Surgical History</label><textarea id="npPsh" rows="2"></textarea></div></div>'+
        '<div class="field-row"><div class="field"><label>Family History</label><textarea id="npFhx" rows="2"></textarea></div>'+
          '<div class="field"><label>Social History</label><textarea id="npShx" rows="2"></textarea></div></div>'+
        '<div class="field"><label>Review of Systems</label><textarea id="npRos" rows="2"></textarea></div>'+
        '<div class="field"><label>Physical Examination</label><textarea id="npPe" rows="3"></textarea></div>'+
        '<div class="field"><label>Labs / Imaging Reviewed</label><textarea id="npStudies" rows="2"></textarea></div>'+
        '<div class="field"><label>Assessment *</label><textarea id="npAssessment" rows="2"></textarea></div>'+
        '<div class="field"><label>Plan *</label><textarea id="npPlan" rows="3"></textarea></div>'+
      '</div>'+
      '<div class="card"><h3>Prior &amp; Outside Records <span class="opt-tag">optional</span></h3>'+
        '<p style="font-size:12.5px;color:var(--ink-dim);line-height:1.6;margin-top:0;">Results dated before this admission. These appear in Order History under \u201cPrior &amp; Outside Records,\u201d and every numeric lab entered here is pivoted into the Trends tab so students can judge whether an abnormal value is acute or chronic. Leave any analyte blank to use a normal/default value.</p>'+
        '<div class="hist-section"><div class="hist-head">Prior Laboratory Results</div>'+
          '<div id="npLabRows"></div>'+
          '<button class="btn-secondary hist-add" id="npAddLabRow" type="button">+ Add Prior Lab</button>'+
        '</div>'+
        '<div class="hist-section"><div class="hist-head">Prior Imaging Studies</div>'+
          '<div id="npImgRows"></div>'+
          '<button class="btn-secondary hist-add" id="npAddImgRow" type="button">+ Add Prior Imaging</button>'+
        '</div>'+
        '<div class="hist-section"><div class="hist-head">Prior Procedures</div>'+
          '<div id="npProcRows"></div>'+
          '<button class="btn-secondary hist-add" id="npAddProcRow" type="button">+ Add Prior Procedure</button>'+
        '</div>'+
        '<div class="hist-section"><div class="hist-head">Current Active Medications</div>'+
          '<div id="npMedRows"></div>'+
          '<button class="btn-secondary hist-add" id="npAddMedRow" type="button">+ Add Active Medication</button>'+
        '</div>'+
        '<div class="hist-section"><div class="hist-head">Current Values for This Admission</div>'+
          '<p style="font-size:12px;color:var(--ink-dim);margin:0 0 9px;">What a lab drawn <em>today</em> should return. Set these alongside the prior results above so the trend reads correctly \u2014 a case built to show a rising creatinine needs the current value entered here, or today\u2019s result will come back normal and contradict the history. Blank = normal default.</p>'+
          '<div id="npBaselineVals"></div>'+
        '</div>'+
      '</div>'+
      '<div id="npError" style="color:var(--red);font-size:12.5px;margin-bottom:10px;display:none;"></div>'+
      '<div style="display:flex;justify-content:flex-end;gap:9px;">'+
        '<button class="btn-secondary" id="npCancelBtn" type="button">Cancel</button>'+
        '<button class="btn-primary" id="npSaveBtn" type="button">Save Patient</button>'+
      '</div>';

    document.getElementById('npBaselineVals').innerHTML = renderBaselineValueFieldsHtml(npCurrentSex());
    /* Reference ranges and normal defaults depend on sex, so re-label them (without
       touching anything already typed) whenever the Sex selector changes. */
    document.getElementById('npSex').addEventListener('change', function(){
      const sex = npCurrentSex();
      Array.prototype.forEach.call(document.querySelectorAll('#npBaselineVals [data-refcomp]'), function(sp){
        const c = findLabComponentById(sp.getAttribute('data-refcomp'));
        if (c) sp.textContent = (c.unit||'')+', ref '+labRefText(c, sex);
      });
      Array.prototype.forEach.call(document.querySelectorAll('#npBaselineVals [data-basecomp], #npLabRows [data-comp]'), function(inp){
        const c = findLabComponentById(inp.getAttribute('data-basecomp') || inp.getAttribute('data-comp'));
        if (c) inp.placeholder = labDefFor(c, sex);
      });
    });
    document.getElementById('npAddLabRow').addEventListener('click', function(){ addLabHistRow(); });
    document.getElementById('npAddImgRow').addEventListener('click', function(){ addImgHistRow(); });
    document.getElementById('npAddProcRow').addEventListener('click', function(){ addProcHistRow(); });
    document.getElementById('npAddMedRow').addEventListener('click', function(){ addMedHistRow(); });

    document.getElementById('npCancelBtn').addEventListener('click', closePatientModal);
    document.getElementById('npSaveBtn').addEventListener('click', function(){
      const errEl = document.getElementById('npError');
      const first = document.getElementById('npFirst').value.trim();
      const last = document.getElementById('npLast').value.trim();
      const dob = document.getElementById('npDob').value;
      const sex = document.getElementById('npSex').value;
      const cc = document.getElementById('npCc').value.trim();
      const hpi = document.getElementById('npHpi').value.trim();
      const assessment = document.getElementById('npAssessment').value.trim();
      const plan = document.getElementById('npPlan').value.trim();
      if (!first || !last || !dob || !cc || !hpi || !assessment || !plan){
        errEl.textContent = 'Please fill in all fields marked with * — name, date of birth, chief complaint, HPI, assessment, and plan.';
        errEl.style.display = 'block';
        return;
      }
      errEl.style.display = 'none';
      const hist = readPriorRecordsFromForm();
      const f = {
        first: first, last: last, dob: dob, sex: sex,
        room: document.getElementById('npRoom').value.trim(),
        mrn: document.getElementById('npMrn').value.trim(),
        attending: document.getElementById('npAttending').value.trim(),
        team: document.getElementById('npTeam').value.trim(),
        codeStatus: document.getElementById('npCodeStatus').value,
        chiefComplaint: cc,
        allergies: splitList(document.getElementById('npAllergies').value),
        problemList: splitList(document.getElementById('npProblems').value),
        homeMeds: splitList(document.getElementById('npHomeMeds').value),
        vitals: {
          temp: document.getElementById('npTemp').value,
          hr: document.getElementById('npHr').value,
          bp: document.getElementById('npBp').value,
          rr: document.getElementById('npRr').value,
          spo2: document.getElementById('npSpo2').value,
          pain: document.getElementById('npPain').value
        },
        priorRecords: hist.priorRecords,
        activeMeds: hist.activeMeds,
        labProfile: readBaselineValuesFromForm(),
        seedHP: {
          hpi: hpi,
          pmh: document.getElementById('npPmh').value.trim(),
          psh: document.getElementById('npPsh').value.trim(),
          fhx: document.getElementById('npFhx').value.trim(),
          shx: document.getElementById('npShx').value.trim(),
          ros: document.getElementById('npRos').value.trim(),
          pe: document.getElementById('npPe').value.trim(),
          studies: document.getElementById('npStudies').value.trim(),
          assessment: assessment,
          plan: plan
        }
      };
      addCustomPatient(buildCustomPatientFromFields(f));
      closePatientModal();
      renderPatientList();
    });
  }

  /* Unknown panel ids or component keys in imported JSON would otherwise be
     dropped silently, producing a normal-looking result the author didn't
     intend. Surface them instead. */
  function validatePriorRecords(parsed){
    const problems = [];
    const pr = parsed.priorRecords || {};
    (pr.labs||[]).forEach(function(e, i){
      const panel = LAB_PANELS[e.panelId];
      if (!panel){ problems.push('priorRecords.labs['+i+']: unknown panelId "'+e.panelId+'"'); return; }
      if (!e.date || parseHistoryDate(e.date)===null) problems.push('priorRecords.labs['+i+']: missing or unreadable date (use YYYY-MM-DD)');
      if (panel.kind==='numeric'){
        const valid = {};
        panel.components.forEach(function(c){ valid[c.id]=true; });
        Object.keys(e.values||{}).forEach(function(k){
          if (!valid[k]) problems.push('priorRecords.labs['+i+']: "'+k+'" is not a component of '+panel.label+' (valid: '+panel.components.map(function(c){return c.id;}).join(', ')+')');
        });
      }
    });
    (pr.imaging||[]).forEach(function(e, i){
      if (!IMAGING_TYPES[e.typeId]) problems.push('priorRecords.imaging['+i+']: unknown typeId "'+e.typeId+'"');
      if (!e.date || parseHistoryDate(e.date)===null) problems.push('priorRecords.imaging['+i+']: missing or unreadable date');
    });
    (pr.procedures||[]).forEach(function(e, i){
      if (!PROCEDURES[e.procId]) problems.push('priorRecords.procedures['+i+']: unknown procId "'+e.procId+'"');
      if (!e.date || parseHistoryDate(e.date)===null) problems.push('priorRecords.procedures['+i+']: missing or unreadable date');
    });
    const validComps = {};
    Object.keys(LAB_PANELS).forEach(function(pid){
      if (LAB_PANELS[pid].kind==='numeric') LAB_PANELS[pid].components.forEach(function(c){ validComps[c.id]=true; });
    });
    CSF_COMPONENTS.concat(SYNOVIAL_COMPONENTS).forEach(function(c){ validComps[c.id]=true; });
    Object.keys(parsed.labProfile||{}).forEach(function(k){
      if (!validComps[k]) problems.push('labProfile: "'+k+'" is not a known lab component id');
    });
    return problems.concat(validateCaseStages(parsed.caseStages));
  }

  /* Checks a patient's caseStages (see CASE STAGE SEEDING). Returns a list of
     problems; empty means every id resolves to something the app can show. */
  function validateCaseStages(stages){
    const problems = [];
    if (stages===undefined || stages===null) return problems;
    if (!Array.isArray(stages) || !stages.length){ problems.push('caseStages: must be a non-empty list of stages'); return problems; }
    const numeric = {}, textPanels = {};
    Object.keys(LAB_PANELS).forEach(function(pid){
      const panel = LAB_PANELS[pid];
      if (panel.kind==='numeric') panel.components.forEach(function(c){ numeric[c.id]=true; });
      else if (panel.kind==='text') textPanels[pid]=true;
    });
    const E = window.EKGEngine;
    const ekgIds = {};
    try{ if (E) E.patterns().forEach(function(x){ ekgIds[x.id]=true; }); }catch(e){}
    stages.forEach(function(s, i){
      const w = 'caseStages['+i+']';
      if (!s || typeof s!=='object' || Array.isArray(s)){ problems.push(w+': must be an object'); return; }
      if (!s.label || typeof s.label!=='string') problems.push(w+': missing label');
      Object.keys(s.profile||{}).forEach(function(k){
        if (!numeric[k]) problems.push(w+'.profile: "'+k+'" is not a known lab component id');
        else if (typeof s.profile[k]!=='number' || !isFinite(s.profile[k])) problems.push(w+'.profile.'+k+': value must be a number');
      });
      Object.keys(s.textProfile||{}).forEach(function(k){
        if (!textPanels[k]) problems.push(w+'.textProfile: "'+k+'" is not a text-result panel id');
        else if (typeof s.textProfile[k]!=='string') problems.push(w+'.textProfile.'+k+': value must be text');
      });
      Object.keys(s.imaging||{}).forEach(function(k){
        if (!IMAGING_TYPES[k]){ problems.push(w+'.imaging: unknown study id "'+k+'"'); return; }
        const im = s.imaging[k] || {};
        (im.images||[]).forEach(function(id){
          if (!(window.IMAGING_LIBRARY && window.IMAGING_LIBRARY[id])) problems.push(w+'.imaging.'+k+': image "'+id+'" is not in imaging-library.js');
        });
        if (im.tracing && im.tracing.pattern && E && !ekgIds[im.tracing.pattern]) problems.push(w+'.imaging.'+k+': unknown EKG pattern "'+im.tracing.pattern+'"');
      });
    });
    return problems;
  }

  function renderPatientImportForm(){
    psubImport.innerHTML =
      '<div class="card"><h3>Import Patient from JSON</h3>'+
        '<p style="font-size:12.5px;color:var(--ink-dim);line-height:1.6;margin-top:0;">Paste a patient case object matching the schema below \u2014 useful if you\u2019ve drafted a case elsewhere and want to bring it in directly. At minimum, include <code>first</code>, <code>last</code>, <code>dob</code>, <code>sex</code>, <code>chiefComplaint</code>, and a <code>seedHP</code> with <code>hpi</code>, <code>assessment</code>, and <code>plan</code> \u2014 everything else has a reasonable default. Optional <code>priorRecords</code> (labs / imaging / procedures), <code>activeMeds</code>, and <code>labProfile</code> blocks seed the chart with dated outside results \u2014 load the example template to see the schema. Lab values are keyed by component id (e.g. <code>cr</code> for creatinine); anything unrecognized is reported rather than ignored.</p>'+
        '<div style="display:flex;justify-content:flex-end;margin-bottom:8px;"><button class="btn-secondary" id="npLoadTemplateBtn" type="button">Load Example Template</button></div>'+
        '<div class="field"><textarea id="npJsonInput" rows="14" style="font-family:var(--font-data);font-size:12px;" placeholder="Paste patient JSON here\u2026"></textarea></div>'+
        '<div id="npJsonError" style="color:var(--red);font-size:12.5px;margin-bottom:10px;display:none;"></div>'+
        '<div style="display:flex;justify-content:flex-end;gap:9px;">'+
          '<button class="btn-secondary" id="npJsonCancelBtn" type="button">Cancel</button>'+
          '<button class="btn-primary" id="npJsonAddBtn" type="button">Add Patient from JSON</button>'+
        '</div>'+
      '</div>';

    document.getElementById('npLoadTemplateBtn').addEventListener('click', function(){
      document.getElementById('npJsonInput').value = JSON.stringify(PATIENT_JSON_TEMPLATE, null, 2);
    });
    document.getElementById('npJsonCancelBtn').addEventListener('click', closePatientModal);
    document.getElementById('npJsonAddBtn').addEventListener('click', function(){
      const errEl = document.getElementById('npJsonError');
      const raw = document.getElementById('npJsonInput').value;
      let parsed;
      try{ parsed = JSON.parse(raw); }
      catch(e){ errEl.textContent = 'That isn\u2019t valid JSON: '+e.message; errEl.style.display='block'; return; }
      if (!parsed.first || !parsed.last || !parsed.dob || !parsed.sex || !parsed.chiefComplaint ||
          !parsed.seedHP || !parsed.seedHP.hpi || !parsed.seedHP.assessment || !parsed.seedHP.plan){
        errEl.textContent = 'Missing a required field. At minimum, include first, last, dob, sex, chiefComplaint, and seedHP.hpi / seedHP.assessment / seedHP.plan.';
        errEl.style.display = 'block';
        return;
      }
      const problems = validatePriorRecords(parsed);
      if (problems.length){
        errEl.innerHTML = 'This case imported with problems that would silently change the results:<br>\u2022 '+
          problems.map(escapeHtml).join('<br>\u2022 ');
        errEl.style.display = 'block';
        return;
      }
      errEl.style.display = 'none';
      addCustomPatient(buildCustomPatientFromFields(parsed));
      closePatientModal();
      renderPatientList();
    });
  }

  document.getElementById('addPatientBtn').addEventListener('click', function(){
    renderPatientBuilderForm();
    renderPatientImportForm();
    setPatientSub('build');
    patientModal.classList.add('open');
  });

  /* ---------------------------------------------------------------
     RENDER: Chart shell (banner + tabs)
  --------------------------------------------------------------- */
  const viewList = document.getElementById('viewList');
  const viewChart = document.getElementById('viewChart');
  const bannerName = document.getElementById('bannerName');
  const bannerMeta = document.getElementById('bannerMeta');
  const bannerChips = document.getElementById('bannerChips');
  const tabBtns = Array.prototype.slice.call(document.querySelectorAll('.tab-btn'));
  const panelOverview     = document.getElementById('panelOverview');
  const panelNotes        = document.getElementById('panelNotes');
  const panelOrders       = document.getElementById('panelOrders');
  const panelMedications  = document.getElementById('panelMedications');
  const panelVitals       = document.getElementById('panelVitals');
  const panelIO           = document.getElementById('panelIO');
  const panelImaging      = document.getElementById('panelImaging');
  const panelFacilitator  = document.getElementById('panelFacilitator');

  function showView(id){
    Array.prototype.forEach.call(document.querySelectorAll('.view'), function(v){ v.classList.toggle('active', v.id===id); });
  }

  const sbAllergyBand = document.getElementById('sbAllergyBand');
  const sbProblemList = document.getElementById('sbProblemList');
  function updateProblemList(p){
    const list = (p.problemList && p.problemList.length) ? p.problemList : null;
    sbProblemList.innerHTML = list
      ? list.map(function(pr){ return '<li>'+escapeHtml(pr)+'</li>'; }).join('')
      : '<li class="sb-empty">No active problems documented</li>';
  }
  function updateAllergyBand(p){
    const hasAllergy = !(p.allergies.length===1 && p.allergies[0]==='NKDA');
    if (hasAllergy){
      sbAllergyBand.textContent = '⚠ Allergy: '+p.allergies.join(', ');
      sbAllergyBand.classList.add('show');
    } else {
      sbAllergyBand.textContent = '';
      sbAllergyBand.classList.remove('show');
    }
  }

  function openChart(patientId){
    STATE.currentPatientId = patientId;
    const p = PATIENT_BY_ID[patientId];
    const age = calcAge(p.dob);
    bannerName.textContent = p.last+', '+p.first;
    bannerMeta.textContent = 'MRN '+p.mrn+'  ·  DOB '+p.dob+' (age '+age+')  ·  '+p.sex+'  ·  Room '+p.room+'  ·  Admitted '+fmtDate(p.admitAt);
    updateAllergyBand(p);
    updateProblemList(p);

    const allergyChip = (p.allergies.length===1 && p.allergies[0]==='NKDA')
      ? '<span class="chip ok">Allergies: NKDA</span>'
      : '<span class="chip warn">Allergies: '+escapeHtml(p.allergies.join(', '))+'</span>';
    const codeChip = p.codeStatus==='Full Code'
      ? '<span class="chip ok">'+escapeHtml(p.codeStatus)+'</span>'
      : '<span class="chip warn">'+escapeHtml(p.codeStatus)+'</span>';
    const teamChip = '<span class="chip attn">'+escapeHtml(p.attending)+' · '+escapeHtml(p.team)+'</span>';
    bannerChips.innerHTML = codeChip+allergyChip+teamChip;

    setActiveTab('overview');
    showView('viewChart');
  }

  document.getElementById('backToListBtn').addEventListener('click', function(){
    STATE.currentPatientId = null;
    showView('viewList');
    renderPatientList();
  });

  document.getElementById('perPatientResetBtn').addEventListener('click', function(){
    const p = PATIENT_BY_ID[STATE.currentPatientId];
    if (!p) return;
    const ok = window.confirm('Reset '+p.first+' '+p.last+'\u2019s chart? This deletes every note and order you\u2019ve added for this patient and restores the original seeded H&P. This cannot be undone.');
    if (!ok) return;
    resetPatientData(p.id);
    setActiveTab(STATE.currentTab);
  });

  /* ---------------------------------------------------------------
     EDIT DEMOGRAPHICS — works for both built-in and custom patients.
     Built-in edits are stored in STATE.patientOverrides so the source
     array is never mutated; custom patient objects are updated in-place.
  --------------------------------------------------------------- */
  const editDemoModal = document.getElementById('editDemoModal');
  const editDemoBody  = document.getElementById('editDemoBody');
  const editDemoFoot  = document.getElementById('editDemoFoot');
  function closeEditDemo(){ editDemoModal.classList.remove('open'); }
  document.getElementById('editDemoClose').addEventListener('click', closeEditDemo);
  editDemoModal.addEventListener('click', function(e){ if (e.target===editDemoModal) closeEditDemo(); });

  function openEditDemo(p){
    const routes = ['PO','IV','IM','SC','SL','PR','Topical','Inhaled','Other'];
    const codeOpts = ['Full Code','DNR','DNR/DNI'].map(function(v){
      return '<option'+(p.codeStatus===v?' selected':'')+'>'+v+'</option>';
    }).join('');
    const sexOpts = ['F','M'].map(function(v){
      return '<option value="'+v+'"'+(p.sex===v?' selected':'')+'>'+v+'</option>';
    }).join('');
    editDemoBody.innerHTML =
      '<div class="card"><h3>Identifying Information</h3>'+
        '<div class="field-row">'+
          '<div class="field"><label>First Name</label><input type="text" id="edFirst" value="'+escapeHtml(p.first)+'"></div>'+
          '<div class="field"><label>Last Name</label><input type="text" id="edLast" value="'+escapeHtml(p.last)+'"></div>'+
        '</div>'+
        '<div class="field-row">'+
          '<div class="field"><label>Date of Birth</label><input type="date" id="edDob" value="'+escapeHtml(p.dob)+'"></div>'+
          '<div class="field"><label>Sex</label><select id="edSex">'+sexOpts+'</select></div>'+
        '</div>'+
        '<div class="field-row">'+
          '<div class="field"><label>Room</label><input type="text" id="edRoom" value="'+escapeHtml(p.room)+'"></div>'+
          '<div class="field"><label>MRN</label><input type="text" id="edMrn" value="'+escapeHtml(p.mrn)+'"></div>'+
        '</div>'+
        '<div class="field-row">'+
          '<div class="field"><label>Attending</label><input type="text" id="edAttending" value="'+escapeHtml(p.attending)+'"></div>'+
          '<div class="field"><label>Team</label><input type="text" id="edTeam" value="'+escapeHtml(p.team)+'"></div>'+
        '</div>'+
        '<div class="field"><label>Code Status</label><select id="edCode">'+codeOpts+'</select></div>'+
      '</div>'+
      '<div class="card"><h3>Allergies &amp; Problem List</h3>'+
        '<div class="field"><label>Allergies <span style="font-weight:400;color:var(--ink-faint)">(comma-separated, or NKDA)</span></label>'+
          '<input type="text" id="edAllergies" value="'+escapeHtml((p.allergies||[]).join(', '))+'"></div>'+
        '<div class="field"><label>Problem List <span style="font-weight:400;color:var(--ink-faint)">(comma-separated)</span></label>'+
          '<input type="text" id="edProblems" value="'+escapeHtml((p.problemList||[]).join(', '))+'"></div>'+
        '<div class="field"><label>Home / Active Medications <span style="font-weight:400;color:var(--ink-faint)">(comma-separated)</span></label>'+
          '<input type="text" id="edHomeMeds" value="'+escapeHtml((p.homeMeds||[]).join(', '))+'"></div>'+
      '</div>'+
      '<div class="card"><h3>Admission Vitals</h3>'+
        '<div class="field-row" style="grid-template-columns:repeat(6,1fr);gap:8px;">'+
          '<div class="field"><label>Temp (&deg;F)</label><input type="text" id="edTemp" value="'+escapeHtml(String(p.vitals&&p.vitals.temp||''))+'"></div>'+
          '<div class="field"><label>HR</label><input type="text" id="edHr" value="'+escapeHtml(String(p.vitals&&p.vitals.hr||''))+'"></div>'+
          '<div class="field"><label>BP</label><input type="text" id="edBp" value="'+escapeHtml(String(p.vitals&&p.vitals.bp||''))+'"></div>'+
          '<div class="field"><label>RR</label><input type="text" id="edRr" value="'+escapeHtml(String(p.vitals&&p.vitals.rr||''))+'"></div>'+
          '<div class="field"><label>SpO2 (%)</label><input type="text" id="edSpo2" value="'+escapeHtml(String(p.vitals&&p.vitals.spo2||''))+'"></div>'+
          '<div class="field"><label>Pain</label><input type="text" id="edPain" value="'+escapeHtml(String(p.vitals&&p.vitals.pain||''))+'"></div>'+
        '</div>'+
      '</div>';
    editDemoFoot.innerHTML = '<button class="btn-secondary" id="edCancel" type="button">Cancel</button>'+
      '<button class="btn-primary" id="edSave" type="button">Save Changes</button>';
    document.getElementById('edCancel').addEventListener('click', closeEditDemo);
    document.getElementById('edSave').addEventListener('click', function(){
      const allergiesRaw = document.getElementById('edAllergies').value.trim();
      const allergies = allergiesRaw ? splitList(allergiesRaw) : ['NKDA'];
      const updates = {
        first:       document.getElementById('edFirst').value.trim() || p.first,
        last:        document.getElementById('edLast').value.trim()  || p.last,
        dob:         document.getElementById('edDob').value          || p.dob,
        sex:         document.getElementById('edSex').value,
        room:        document.getElementById('edRoom').value.trim()  || p.room,
        mrn:         document.getElementById('edMrn').value.trim()   || p.mrn,
        attending:   document.getElementById('edAttending').value.trim() || p.attending,
        team:        document.getElementById('edTeam').value.trim()  || p.team,
        codeStatus:  document.getElementById('edCode').value,
        allergies:   allergies,
        problemList: splitList(document.getElementById('edProblems').value),
        homeMeds:    splitList(document.getElementById('edHomeMeds').value),
        vitals: {
          temp: numOr(document.getElementById('edTemp').value,  p.vitals&&p.vitals.temp  || 98.6),
          hr:   numOr(document.getElementById('edHr').value,    p.vitals&&p.vitals.hr    || 80),
          bp:   document.getElementById('edBp').value.trim() || (p.vitals&&p.vitals.bp  || '120/80'),
          rr:   numOr(document.getElementById('edRr').value,    p.vitals&&p.vitals.rr    || 16),
          spo2: numOr(document.getElementById('edSpo2').value,  p.vitals&&p.vitals.spo2  || 98),
          pain: numOr(document.getElementById('edPain').value,  p.vitals&&p.vitals.pain  || 0)
        }
      };
      if (p.custom){
        // custom: update in-place in customPatients array
        const idx = STATE.customPatients.findIndex(function(c){ return c.id===p.id; });
        if (idx>-1) Object.assign(STATE.customPatients[idx], updates);
      } else {
        // built-in: store override, never touch PATIENTS
        STATE.patientOverrides[p.id] = updates;
      }
      reindexPatients();
      saveStoredState();
      // refresh banner and list
      const updated = PATIENT_BY_ID[p.id];
      if (updated){
        const age = calcAge(updated.dob);
        bannerName.textContent = updated.last+', '+updated.first;
        bannerMeta.textContent = 'MRN '+updated.mrn+'  \u00b7  DOB '+updated.dob+' (age '+age+')  \u00b7  '+updated.sex+'  \u00b7  Room '+updated.room+'  \u00b7  Admitted '+fmtDate(updated.admitAt);
        updateAllergyBand(updated);
        updateProblemList(updated);
        const allergyChip = (updated.allergies.length===1 && updated.allergies[0]==='NKDA')
          ? '<span class="chip ok">Allergies: NKDA</span>'
          : '<span class="chip warn">Allergies: '+escapeHtml(updated.allergies.join(', '))+'</span>';
        const codeChip = updated.codeStatus==='Full Code'
          ? '<span class="chip ok">'+escapeHtml(updated.codeStatus)+'</span>'
          : '<span class="chip warn">'+escapeHtml(updated.codeStatus)+'</span>';
        const teamChip = '<span class="chip attn">'+escapeHtml(updated.attending)+' \u00b7 '+escapeHtml(updated.team)+'</span>';
        bannerChips.innerHTML = codeChip+allergyChip+teamChip;
        if (STATE.currentTab==='overview') renderOverviewPanel(updated);
      }
      renderPatientList();
      closeEditDemo();
    });
    editDemoModal.classList.add('open');
  }

  document.getElementById('editPatientBtn').addEventListener('click', function(){
    const p = PATIENT_BY_ID[STATE.currentPatientId];
    if (p) openEditDemo(p);
  });

  /* DELETE PATIENT -- built-in goes to deletedPatientIds, custom calls removeCustomPatient */
  document.getElementById('deletePatientBtn').addEventListener('click', function(){
    const p = PATIENT_BY_ID[STATE.currentPatientId];
    if (!p) return;
    const ok = window.confirm('Delete '+p.first+' '+p.last+'? This removes the patient from the list and permanently deletes all of their notes and orders in this browser. This cannot be undone.');
    if (!ok) return;
    if (p.custom){
      removeCustomPatient(p.id);
    } else {
      STATE.deletedPatientIds = (STATE.deletedPatientIds||[]).concat([p.id]);
      delete STATE.notes[p.id];
      delete STATE.orders[p.id];
      delete STATE.orderCart[p.id];
      delete STATE.labOverrides[p.id];
      delete STATE.patientOverrides[p.id];
      saveStoredState();
    }
    reindexPatients();
    STATE.currentPatientId = null;
    showView('viewList');
    renderPatientList();
  });

  /* ---------------------------------------------------------------
     EXPORT FOR REVIEW — builds a single PDF of everything the student
     added to the current chart (orders + results, notes, vitals, I&O,
     outside records) preceded by a brief case summary, as one PDF
     for the student to download and submit as the course directs.

     The PDF writer below is self-contained (standard Helvetica, WinAnsi
     encoding) so the tool keeps working offline and needs no CDN.
  --------------------------------------------------------------- */

  /* Helvetica / Helvetica-Bold advance widths (1/1000 em), WinAnsi codes 32–255 */
  const PDF_WIDTHS = {
    F1: [
      278,278,355,556,556,889,667,191,333,333,389,584,278,333,278,278,556,556,556,556,556,556,556,556,556,556,278,
      278,584,584,584,556,1015,667,667,722,722,667,611,778,722,278,500,667,556,833,722,778,667,778,722,667,611,722,
      667,944,667,667,611,278,278,278,469,556,333,556,556,500,556,556,278,556,556,222,222,500,222,833,556,556,556,
      556,333,500,278,556,500,722,500,500,500,334,260,334,584,350,556,350,222,556,333,1000,556,556,333,1000,667,333,
      1000,350,611,350,350,222,222,333,333,350,556,1000,333,1000,500,333,944,350,500,667,278,333,556,556,556,556,260,
      556,333,737,370,556,584,333,737,333,400,584,333,333,333,556,537,278,333,333,365,556,834,834,834,611,667,667,
      667,667,667,667,1000,722,667,667,667,667,278,278,278,278,722,722,778,778,778,778,778,584,778,722,722,722,722,
      667,667,611,556,556,556,556,556,556,889,500,556,556,556,556,278,278,278,278,556,556,556,556,556,556,556,584,
      611,556,556,556,556,500,556,500
    ],
    F2: [
      278,333,474,556,556,889,722,238,333,333,389,584,278,333,278,278,556,556,556,556,556,556,556,556,556,556,333,
      333,584,584,584,611,975,722,722,722,722,667,611,778,722,278,556,722,611,833,722,778,667,778,722,667,611,722,
      667,944,667,667,611,333,278,333,584,556,333,556,611,556,611,556,333,611,611,278,278,556,278,889,611,611,611,
      611,389,556,333,611,556,778,556,556,500,389,280,389,584,350,556,350,278,556,500,1000,556,556,333,1000,667,333,
      1000,350,611,350,350,278,278,500,500,350,556,1000,333,1000,556,333,944,350,500,667,278,333,556,556,556,556,280,
      556,333,737,370,556,584,333,737,333,400,584,333,333,333,611,556,278,333,333,365,556,834,834,834,611,722,722,
      722,722,722,722,1000,722,667,667,667,667,278,278,278,278,722,722,778,778,778,778,778,584,778,722,722,722,722,
      667,667,611,556,556,556,556,556,556,889,556,556,556,556,556,278,278,278,278,611,611,611,611,611,611,611,584,
      611,611,611,611,611,556,611,556
    ]
  };

  /* Unicode → WinAnsi byte for the 0x80–0x9F block; Latin-1 (0xA0–0xFF) maps 1:1 */
  const PDF_WINANSI = {
    0x20AC:0x80,0x201A:0x82,0x0192:0x83,0x201E:0x84,0x2026:0x85,0x2020:0x86,0x2021:0x87,0x02C6:0x88,
    0x2030:0x89,0x0160:0x8A,0x2039:0x8B,0x0152:0x8C,0x017D:0x8E,0x2018:0x91,0x2019:0x92,0x201C:0x93,
    0x201D:0x94,0x2022:0x95,0x2013:0x96,0x2014:0x97,0x02DC:0x98,0x2122:0x99,0x0161:0x9A,0x203A:0x9B,
    0x0153:0x9C,0x017E:0x9E,0x0178:0x9F
  };
  const PDF_SUBST = {
    '≥':'>=','≤':'<=','→':'->','←':'<-','↑':'^','↓':'v','⚠':'!',
    '✓':'x','✔':'x','✗':'x','▲':'^','▼':'v','▸':'>',' ':' ',
    ' ':' ',' ':' ',' ':' ',' ':' ','−':'-','‑':'-',' ':' '
  };

  /* Normalise any string to WinAnsi-safe characters (each char code < 256) */
  function pdfSafe(s){
    if (s===undefined || s===null) return '';
    s = String(s).replace(/\r\n?/g,'\n').replace(/\t/g,'    ');
    let out = '';
    for (const ch of s){
      const c = ch.codePointAt(0);
      if (ch==='\n') { out += ch; continue; }
      if (PDF_SUBST[ch] !== undefined){ out += PDF_SUBST[ch]; continue; }
      if (c>=32 && c<127){ out += ch; continue; }
      if (c>=0xA0 && c<=0xFF){ out += ch; continue; }
      if (PDF_WINANSI[c] !== undefined){ out += String.fromCharCode(PDF_WINANSI[c]); continue; }
      out += '?';
    }
    return out;
  }

  function pdfTextWidth(str, font, size){
    const tbl = PDF_WIDTHS[font];
    let w = 0;
    for (let i=0;i<str.length;i++){
      const c = str.charCodeAt(i);
      w += (c>=32 && c<=255) ? tbl[c-32] : 556;
    }
    return w*size/1000;
  }

  /* Word-wrap one (already pdfSafe) string into lines that fit maxW points.
     Preserves hard line breaks; hyphen-less hard break for over-long words. */
  function pdfWrap(str, font, size, maxW){
    const lines = [];
    String(str).split('\n').forEach(function(para){
      if (para==='') { lines.push(''); return; }
      const words = para.split(/( +)/);
      let line = '';
      words.forEach(function(word){
        if (word==='') return;
        const trial = line + word;
        if (pdfTextWidth(trial, font, size) <= maxW){ line = trial; return; }
        if (/^ +$/.test(word)) { lines.push(line); line=''; return; }
        if (line.trim()!=='') { lines.push(line.replace(/ +$/,'')); line=''; }
        while (pdfTextWidth(word, font, size) > maxW){
          let cut = word.length;
          while (cut>1 && pdfTextWidth(word.slice(0,cut), font, size) > maxW) cut--;
          lines.push(word.slice(0,cut));
          word = word.slice(cut);
        }
        line = word;
      });
      lines.push(line.replace(/ +$/,''));
    });
    return lines;
  }

  function pdfEsc(s){ return s.replace(/\\/g,'\\\\').replace(/\(/g,'\\(').replace(/\)/g,'\\)'); }
  function pdfRgb(hex){
    const n = parseInt(hex.replace('#',''),16);
    return [((n>>16)&255)/255, ((n>>8)&255)/255, (n&255)/255].map(function(v){ return v.toFixed(3); }).join(' ');
  }

  /* Minimal flowing-layout PDF document (US Letter, points) */
  function createPdfDoc(opts){
    const W = 612, H = 792, ML = 50, MR = 50, MT = 56, MB = 58;
    const CW = W - ML - MR;
    const doc = { pages: [], y: 0, W: W, CW: CW, ML: ML, opts: opts || {} };
    let ops = null;

    function newPage(){
      ops = [];
      doc.pages.push(ops);
      doc.y = H - MT;
    }
    function raw(s){ ops.push(s); }
    function rect(x, y, w, h, fill, stroke){
      if (fill)   raw(pdfRgb(fill)+' rg '+x.toFixed(2)+' '+y.toFixed(2)+' '+w.toFixed(2)+' '+h.toFixed(2)+' re f');
      if (stroke) raw('0.6 w '+pdfRgb(stroke)+' RG '+x.toFixed(2)+' '+y.toFixed(2)+' '+w.toFixed(2)+' '+h.toFixed(2)+' re S');
    }
    function hline(x1, x2, y, color, width){
      raw((width||0.6)+' w '+pdfRgb(color||'#c7ced4')+' RG '+x1.toFixed(2)+' '+y.toFixed(2)+' m '+x2.toFixed(2)+' '+y.toFixed(2)+' l S');
    }
    function text(x, y, str, font, size, color){
      raw('BT /'+font+' '+size+' Tf '+pdfRgb(color||'#1a2530')+' rg '+x.toFixed(2)+' '+y.toFixed(2)+' Td ('+pdfEsc(str)+') Tj ET');
    }
    function ensure(h){ if (doc.y - h < MB) newPage(); }
    function gap(h){ doc.y -= h; }

    /* Paragraph: wraps, page-breaks line by line */
    function para(str, o){
      o = o || {};
      const font = o.font || 'F1', size = o.size || 9.5, lead = o.lead || size*1.38;
      const indent = o.indent || 0, color = o.color || '#1a2530';
      const lines = pdfWrap(pdfSafe(str===''||str===undefined||str===null ? '—' : str), font, size, CW - indent);
      lines.forEach(function(ln){
        ensure(lead);
        doc.y -= lead;
        if (ln!=='') text(ML+indent, doc.y + (lead-size)*0.45, ln, font, size, color);
      });
    }

    /* Section bar (navy fill, white caps) */
    function section(title){
      ensure(110);
      gap(10);
      rect(ML, doc.y-19, CW, 19, '#003865');
      text(ML+8, doc.y-13.3, pdfSafe(title).toUpperCase(), 'F2', 9.5, '#ffffff');
      doc.y -= 27;
    }
    /* Sub-heading with rule; keepWith reserves space so it is never orphaned */
    function subhead(title, meta, keepWith){
      ensure(28 + (keepWith||28));
      gap(6);
      doc.y -= 12;
      text(ML, doc.y, pdfSafe(title), 'F2', 10.5, '#003865');
      if (meta){
        const m = pdfSafe(meta);
        let size = 8.5;
        const room = CW - pdfTextWidth(pdfSafe(title),'F2',10.5) - 12;
        while (size>6.5 && pdfTextWidth(m,'F1',size)>room) size -= 0.5;
        text(ML + CW - pdfTextWidth(m,'F1',size), doc.y, m, 'F1', size, '#4d5a66');
      }
      doc.y -= 5;
      hline(ML, ML+CW, doc.y, '#00629b', 0.8);
      doc.y -= 4;
    }
    /* Small caps field label (note sections) */
    function label(str){
      ensure(30);
      gap(5);
      doc.y -= 9;
      text(ML, doc.y, pdfSafe(str).toUpperCase(), 'F2', 7.8, '#00629b');
      doc.y -= 1;
    }
    /* Two-column key/value block with uniform label width */
    function kv(pairs, labelW){
      labelW = labelW || 120;
      const size = 9.5, lead = 13;
      pairs.forEach(function(pr){
        const lines = pdfWrap(pdfSafe(pr[1]===''||pr[1]===undefined||pr[1]===null?'—':pr[1]), 'F1', size, CW - labelW);
        ensure(lead * Math.min(lines.length, 3));
        lines.forEach(function(ln, i){
          ensure(lead);
          doc.y -= lead;
          if (i===0) text(ML, doc.y+3, pdfSafe(pr[0]), 'F2', 8.8, '#4d5a66');
          text(ML+labelW, doc.y+3, ln, 'F1', size, '#1a2530');
        });
      });
    }
    /* Table: fixed column widths (fractions of content width), wrapped cells,
       zebra rows, header repeated after each page break. */
    function table(cols, rows, o){
      o = o || {};
      const size = o.size || 8.6, lead = size*1.32, padX = 5, padY = 4;
      const widths = cols.map(function(c){ return c.w * CW; });
      const headH = 17;
      function drawHead(){
        rect(ML, doc.y-headH, CW, headH, '#eef1f4');
        hline(ML, ML+CW, doc.y-headH, '#9fabb5', 0.8);
        let x = ML;
        cols.forEach(function(c, i){
          const t = pdfSafe(c.label).toUpperCase();
          const tx = c.align==='right' ? x + widths[i] - padX - pdfTextWidth(t,'F2',7.4) : x + padX;
          text(tx, doc.y-11.4, t, 'F2', 7.4, '#4d5a66');
          x += widths[i];
        });
        doc.y -= headH;
      }
      ensure(headH + lead + padY*2 + 2);
      drawHead();
      rows.forEach(function(r, ri){
        const cells = r.cells.map(function(v, i){
          const font = (r.bold && r.bold[i]) ? 'F2' : 'F1';
          return { font: font, color: (r.colors && r.colors[i]) || '#1a2530',
                   lines: pdfWrap(pdfSafe(v===''||v===undefined||v===null?'—':v), font, size, widths[i]-padX*2) };
        });
        const nLines = Math.max.apply(null, cells.map(function(c){ return c.lines.length; }));
        const rowH = Math.max(nLines*lead + padY*2, 16);
        if (doc.y - rowH < MB){ newPage(); drawHead(); }
        if (r.fill || ri%2===1) rect(ML, doc.y-rowH, CW, rowH, r.fill || '#f7f8fa');
        let x = ML;
        cells.forEach(function(c, i){
          c.lines.forEach(function(ln, li){
            const ty = doc.y - padY - (li+1)*lead + (lead-size)*0.5 + 1;
            const tx = cols[i].align==='right' ? x + widths[i] - padX - pdfTextWidth(ln, c.font, size) : x + padX;
            text(tx, ty, ln, c.font, size, c.color);
          });
          x += widths[i];
        });
        doc.y -= rowH;
        hline(ML, ML+CW, doc.y, '#dfe3e7', 0.5);
      });
      gap(4);
    }
    /* Serialise: header/footer on every page, then objects + xref */
    function build(){
      const total = doc.pages.length;
      doc.pages.forEach(function(pg, i){
        ops = pg;
        const hdr = pdfSafe(doc.opts.header || '');
        text(ML, H-32, hdr, 'F2', 8, '#4d5a66');
        const hr = pdfSafe(doc.opts.headerRight || '');
        text(ML+CW-pdfTextWidth(hr,'F1',8), H-32, hr, 'F1', 8, '#4d5a66');
        hline(ML, ML+CW, H-38, '#9fabb5', 0.6);
        hline(ML, ML+CW, 40, '#9fabb5', 0.6);
        const fl = pdfSafe(doc.opts.footer || '');
        text(ML, 28, fl, 'F1', 7.4, '#7c8894');
        const pn = 'Page '+(i+1)+' of '+total;
        text(ML+CW-pdfTextWidth(pn,'F1',7.4), 28, pn, 'F1', 7.4, '#7c8894');
      });

      const objs = [];
      function add(body){ objs.push(body); return objs.length; }
      const catalogId = add(null), pagesId = add(null);
      const f1 = add('<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>');
      const f2 = add('<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>');
      const kids = [];
      doc.pages.forEach(function(pg){
        const stream = pg.join('\n');
        const cId = add('<< /Length '+stream.length+' >>\nstream\n'+stream+'\nendstream');
        kids.push(add('<< /Type /Page /Parent '+pagesId+' 0 R /MediaBox [0 0 '+W+' '+H+'] '+
          '/Resources << /Font << /F1 '+f1+' 0 R /F2 '+f2+' 0 R >> >> /Contents '+cId+' 0 R >>'));
      });
      objs[catalogId-1] = '<< /Type /Catalog /Pages '+pagesId+' 0 R >>';
      objs[pagesId-1] = '<< /Type /Pages /Kids ['+kids.map(function(k){ return k+' 0 R'; }).join(' ')+'] /Count '+kids.length+' >>';
      const d = new Date();
      const pd = 'D:'+d.getFullYear()+String(d.getMonth()+1).padStart(2,'0')+String(d.getDate()).padStart(2,'0')+
                 String(d.getHours()).padStart(2,'0')+String(d.getMinutes()).padStart(2,'0')+String(d.getSeconds()).padStart(2,'0');
      const infoId = add('<< /Title ('+pdfEsc(pdfSafe(doc.opts.title||''))+') /Author ('+pdfEsc(pdfSafe(doc.opts.author||''))+') '+
                         '/Creator (PA Program Training EMR) /CreationDate ('+pd+') >>');

      let out = '%PDF-1.4\n%âãÏÓ\n';
      const offsets = [];
      objs.forEach(function(body, i){
        offsets.push(out.length);
        out += (i+1)+' 0 obj\n'+body+'\nendobj\n';
      });
      const xref = out.length;
      out += 'xref\n0 '+(objs.length+1)+'\n0000000000 65535 f \n';
      offsets.forEach(function(o){ out += String(o).padStart(10,'0')+' 00000 n \n'; });
      out += 'trailer\n<< /Size '+(objs.length+1)+' /Root '+catalogId+' 0 R /Info '+infoId+' 0 R >>\nstartxref\n'+xref+'\n%%EOF\n';
      const bytes = new Uint8Array(out.length);
      for (let i=0;i<out.length;i++) bytes[i] = out.charCodeAt(i) & 255;
      return bytes;
    }

    newPage();
    doc.section = section; doc.subhead = subhead; doc.label = label; doc.para = para;
    doc.kv = kv; doc.table = table; doc.gap = gap; doc.build = build;
    doc.ensure = ensure;
    return doc;
  }

  /* ---------- What did the student add? ---------- */
  function isSeedNote(p, notes, idx){
    const n = notes[idx];
    if (idx!==0 || !n || n.type!=='hp') return false;
    if (n.author===p.attending) return true;
    try{ return JSON.stringify(n.fields)===JSON.stringify(p.seedHP); }catch(e){ return false; }
  }
  function collectStudentWork(p){
    const notes = STATE.notes[p.id] || [];
    const studentNotes = notes.filter(function(n, i){ return !isSeedNote(p, notes, i); })
      .sort(function(a,b){ return a.timestamp-b.timestamp; });
    const studentOrders = (STATE.orders[p.id] || []).filter(function(o){ return !o.historical; })
      .sort(function(a,b){ return a.orderedAt-b.orderedAt; });
    const vit = STATE.vitals[p.id] || [];
    const studentVitals = vit.filter(function(v, i){ return !(i===0 && v.note==='Admission vitals'); })
      .sort(function(a,b){ return a.timestamp-b.timestamp; });
    const studentIO = (STATE.io[p.id] || []).slice().sort(function(a,b){ return a.timestamp-b.timestamp; });

    /* Outside-record labs a student added on the Trends tab (built-in patients only;
       a custom patient's authored records cannot be told apart from added ones) */
    let outsideLabs = [];
    if (!p.custom){
      const canonical = PATIENTS.find(function(bp){ return bp.id===p.id; }) || {};
      const base = ((canonical.priorRecords||{}).labs || []).map(function(e){ return JSON.stringify(e); });
      outsideLabs = ((p.priorRecords||{}).labs || []).filter(function(e){
        const k = JSON.stringify(e); const at = base.indexOf(k);
        if (at===-1) return true;
        base.splice(at,1); return false;
      });
    }
    return { notes: studentNotes, orders: studentOrders, vitals: studentVitals, io: studentIO, outsideLabs: outsideLabs };
  }

  function exportCategoryLabel(o){
    return ({lab:'Lab', imaging:'Imaging', procedure:'Procedure', medication:'Medication', diet:'Diet'})[o.category] || 'Order';
  }
  function exportStatusText(o){
    if (o.status!=='resulted') return 'Pending';
    if (o.category==='diet') return 'Active';
    return orderStatusText(o);
  }

  /* ---------- PDF content ---------- */
  function buildSubmissionPdf(p, studentName){
    const work = collectStudentWork(p);
    const now = Date.now();
    const age = calcAge(p.dob);
    const ptName = p.last+', '+p.first;
    const doc = createPdfDoc({
      title: 'Chart Submission - '+ptName+' - '+studentName,
      author: studentName,
      header: 'Training EMR  ·  Student Chart Submission',
      headerRight: 'Student: '+studentName+'   |   Submitted '+fmtDateTime(now),
      footer: ptName+'  ·  MRN '+p.mrn+'   |   Fictional training patient — not a medical record'
    });

    /* Title block */
    doc.gap(6);
    doc.para('Student Chart Submission', {font:'F2', size:17, lead:22, color:'#003865'});
    doc.para(ptName+'  ·  '+age+' y '+p.sex+'  ·  MRN '+p.mrn+'  ·  Room '+p.room, {size:10.5, lead:15, color:'#4d5a66'});
    doc.gap(8);
    doc.table(
      [{label:'Student', w:0.30},{label:'Submitted', w:0.22},{label:'Notes', w:0.12, align:'right'},
       {label:'Orders', w:0.12, align:'right'},{label:'Vitals', w:0.12, align:'right'},{label:'I&O', w:0.12, align:'right'}],
      [{ cells:[studentName, fmtDateTime(now), String(work.notes.length), String(work.orders.length),
                String(work.vitals.length), String(work.io.length)], bold:[true] }],
      {size:9.5}
    );
    const stage = getActiveLabStage(p.id);
    const stageEntry = STATE.labOverrides[p.id];
    if (stage && stageEntry && stageEntry.stages.length>1){
      doc.para('Case stage active at export: '+stage.label, {size:8.6, color:'#4d5a66'});
    }

    /* 1. Case summary */
    doc.section('1. Case Summary');
    const allergies = (p.allergies||[]).join(', ') || 'NKDA';
    doc.kv([
      ['Patient', ptName],
      ['DOB / Age / Sex', p.dob+'  ('+age+' y)  ·  '+p.sex],
      ['Admitted', fmtDateTime(p.admitAt)],
      ['Attending / Team', p.attending+'  ·  '+p.team],
      ['Code Status', p.codeStatus],
      ['Allergies', allergies],
      ['Chief Complaint', p.chiefComplaint]
    ], 118);
    if (p.seedHP && p.seedHP.hpi){
      doc.label('History of Present Illness (admission H&P)');
      doc.para(p.seedHP.hpi);
    }
    doc.label('Active Problem List');
    doc.para((p.problemList&&p.problemList.length) ? p.problemList.map(function(x){ return '•  '+x; }).join('\n') : 'None on file.');
    const medLines = (p.activeMeds||[]).map(function(m){
      return '•  '+[m.drug, m.dose, m.route, m.frequency].filter(function(x){ return x && String(x).trim(); }).join(' ');
    }).concat((p.homeMeds||[]).map(function(x){ return '•  '+x; }));
    doc.label('Active & Home Medications');
    doc.para(medLines.length ? medLines.join('\n') : 'None on file.');
    const v = p.vitals || {};
    doc.label('Admission Vitals');
    doc.para('T '+(v.temp||'—')+' °F   ·   HR '+(v.hr||'—')+'   ·   BP '+(v.bp||'—')+'   ·   RR '+
             (v.rr||'—')+'   ·   SpO2 '+(v.spo2||'—')+'%   ·   Pain '+(v.pain||'—')+'/10');

    /* 2. Orders */
    doc.section('2. Orders Placed by Student ('+work.orders.length+')');
    if (!work.orders.length){
      doc.para('No orders were placed.', {color:'#7c8894'});
    } else {
      doc.table(
        [{label:'#', w:0.06},{label:'Ordered', w:0.20},{label:'Type', w:0.13},{label:'Order', w:0.43},{label:'Status', w:0.18}],
        work.orders.map(function(o, i){
          const st = exportStatusText(o);
          return { cells:[String(i+1), fmtDateTime(o.orderedAt), exportCategoryLabel(o), o.label, st],
                   colors:[null,null,null,null, o.critical ? '#c8102e' : (o.status==='resulted' ? '#2e7d32' : '#a9700f')],
                   bold:[false,false,false,false,true] };
        })
      );

      /* 3. Results */
      doc.section('3. Results & Order Details');
      work.orders.forEach(function(o, i){
        const meta = exportCategoryLabel(o)+'  ·  ordered '+fmtDateTime(o.orderedAt)+
                     (o.status==='resulted' && o.resultAt ? '  ·  resulted '+fmtDateTime(o.resultAt) : '')+
                     '  ·  '+exportStatusText(o);
        doc.subhead((i+1)+'. '+o.label, meta, 40);
        if (o.status!=='resulted' || !o.result){
          doc.para('Result pending at time of export.', {color:'#a9700f'});
        } else if (o.result.kind==='numeric' && o.result.lines){
          doc.table(
            [{label:'Component', w:0.40},{label:'Result', w:0.22, align:'right'},{label:'Flag', w:0.12},{label:'Reference', w:0.26}],
            o.result.lines.map(function(l){
              const flag = l.flag==='C' ? 'CRIT' : (l.flag||' ');
              const col = l.flag==='C' || l.flag==='H' ? '#c8102e' : (l.flag==='L' ? '#1d6fae' : null);
              return { cells:[l.label, l.value+' '+(l.unit||''), flag, l.range],
                       colors:[null, col, col, '#4d5a66'], bold:[false, !!l.flag, true, false] };
            })
          );
        } else {
          doc.para(o.result.text || '', {size:9});
          if (o.category==='imaging' && o.result.images && o.result.images.length){
            const labels = o.result.images.map(function(ref){ return refInfo(ref, p, o).label; });
            doc.para('Images on file ('+labels.length+'): '+labels.join(', ')+' — viewable in the EMR image viewer.', {size:8.6, color:'#4d5a66'});
          }
        }
      });
    }

    /* 4. Documentation */
    doc.section('4. Documentation by Student ('+work.notes.length+')');
    if (!work.notes.length){
      doc.para('No notes were written.', {color:'#7c8894'});
    } else {
      work.notes.forEach(function(n){
        const tpl = NOTE_TEMPLATES[n.type];
        doc.subhead(tpl ? tpl.label : 'Note', 'Author: '+(n.author||'Unspecified')+'  ·  '+fmtDateTime(n.timestamp), 40);
        (tpl ? tpl.fields : Object.keys(n.fields||{}).map(function(k){ return {key:k,label:k}; })).forEach(function(f){
          doc.label(f.label);
          doc.para((n.fields && n.fields[f.key]) ? n.fields[f.key] : '—');
        });
        doc.gap(6);
      });
    }

    /* 5. Vitals */
    doc.section('5. Vital Signs Entered by Student ('+work.vitals.length+')');
    if (!work.vitals.length){
      doc.para('No vital signs were entered.', {color:'#7c8894'});
    } else {
      doc.table(
        [{label:'Date / Time', w:0.19},{label:'Temp', w:0.08, align:'right'},{label:'HR', w:0.07, align:'right'},
         {label:'BP', w:0.10, align:'right'},{label:'RR', w:0.07, align:'right'},{label:'SpO2', w:0.08, align:'right'},
         {label:'Pain', w:0.07, align:'right'},{label:'Comment', w:0.34}],
        work.vitals.map(function(r){
          const keys = ['temp','hr','bp','rr','spo2','pain'];
          const colors = [null].concat(keys.map(function(k){ return vsFlag(k, r[k]) ? '#c8102e' : null; })).concat([null]);
          return { cells:[fmtDateTime(r.timestamp)].concat(keys.map(function(k){ return r[k]; }))
                          .concat([(r.historical?'[Prior record] ':'')+(r.note||'')]),
                   colors: colors, bold: colors.map(function(c){ return !!c; }) };
        })
      );
    }

    /* 6. I&O */
    doc.section('6. Intake & Output Entered by Student ('+work.io.length+')');
    if (!work.io.length){
      doc.para('No intake or output was recorded.', {color:'#7c8894'});
    } else {
      let ti = 0, to = 0;
      work.io.forEach(function(r){ if (r.category==='intake') ti += Number(r.amount)||0; else to += Number(r.amount)||0; });
      doc.table(
        [{label:'Date / Time', w:0.20},{label:'Category', w:0.12},{label:'Type', w:0.24},{label:'Amount (mL)', w:0.14, align:'right'},{label:'Comment', w:0.30}],
        work.io.map(function(r){
          return { cells:[fmtDateTime(r.timestamp), r.category==='intake'?'Intake':'Output', r.type, String(r.amount), r.note||''],
                   colors:[null, r.category==='intake'?'#003865':'#7a4400'], bold:[false,true] };
        }).concat([{ cells:['Totals', '', 'Intake '+ti+'  ·  Output '+to, (ti-to>=0?'+':'')+(ti-to), 'Net balance'],
                     bold:[true,false,true,true,true], fill:'#e1ecf5' }])
      );
    }

    /* 7. Outside records (only if any were added) */
    if (work.outsideLabs.length){
      doc.section('7. Outside Records Entered by Student ('+work.outsideLabs.length+')');
      work.outsideLabs.forEach(function(e){
        const panel = LAB_PANELS[e.panelId];
        const res = buildHistoricalLabResult(p, e.panelId, e.values);
        doc.subhead(panel ? panel.label : e.panelId, 'Date '+(e.date||'—')+'  ·  Source: '+(e.orderedBy||'Outside records'), 40);
        if (res && res.kind==='numeric'){
          const entered = e.values || {};
          doc.table(
            [{label:'Component', w:0.40},{label:'Result', w:0.22, align:'right'},{label:'Flag', w:0.12},{label:'Reference', w:0.26}],
            res.lines.filter(function(l){ return entered[l.compId]!==undefined && entered[l.compId]!==''; }).map(function(l){
              const flag = l.flag==='C' ? 'CRIT' : (l.flag||' ');
              return { cells:[l.label, l.value+' '+(l.unit||''), flag, l.range] };
            })
          );
        } else if (res){
          doc.para(res.text || '', {size:9});
        }
      });
    }

    doc.gap(14);
    doc.para('End of submission.', {size:8.5, color:'#7c8894'});
    return { bytes: doc.build(), work: work };
  }

  /* Self-install the button, dialog and styles if this page's HTML
     predates the export feature, so updating app.js alone is enough. */
  (function ensureExportUi(){
    if (!document.getElementById('exportUiStyles') && !document.querySelector('style[data-export-ui]')){
      const css = document.createElement('style');
      css.id = 'exportUiStyles';
      css.textContent =
        '.sb-actions .export-btn{background:var(--teal);color:#fff;border-color:var(--teal-dark);font-weight:600;}'+
        '.sb-actions .export-btn:hover{background:var(--teal-dark);}'+
        '.export-intro{font-size:13px;line-height:1.55;color:var(--ink);margin:0 0 12px;}'+
        '.export-counts{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-bottom:14px;}'+
        '.export-counts div{background:var(--panel-alt);border:1px solid var(--border);border-radius:7px;padding:8px 6px;text-align:center;'+
          'font-size:10.5px;font-weight:700;text-transform:uppercase;letter-spacing:.04em;color:var(--ink-dim);}'+
        '.export-counts span{display:block;font-size:20px;font-family:var(--font-data);color:var(--teal-dark);letter-spacing:0;margin-bottom:1px;}'+
        '.export-msg{font-size:12.5px;line-height:1.5;border-radius:7px;padding:8px 11px;margin-bottom:12px;border:1px solid;}'+
        '.export-msg.warn{background:var(--amber-pale);color:#7a520b;border-color:#f0dcb0;}'+
        '.export-msg.err{background:var(--red-pale);color:var(--red);border-color:#f0b8bf;}'+
        '.export-msg.ok{background:var(--green-pale);color:#1f5a23;border-color:#c8e6d3;margin:4px 0 0;}'+
        '.export-msg code{font-family:var(--font-data);font-size:11.5px;word-break:break-all;}';
      document.head.appendChild(css);
    }
    if (!document.getElementById('exportChartBtn')){
      const actions = document.querySelector('.sb-actions');
      if (actions){
        const btn = document.createElement('button');
        btn.className = 'backbtn export-btn'; btn.id = 'exportChartBtn'; btn.type = 'button';
        btn.textContent = 'Export for review';
        actions.insertBefore(btn, actions.firstChild);
      }
    }
    if (!document.getElementById('exportModal')){
      const wrap = document.createElement('div');
      wrap.innerHTML =
        '<div class="modal-overlay" id="exportModal"><div class="modal-box" style="max-width:540px;">'+
          '<div class="modal-head"><h3>Export Chart for Review</h3>'+
          '<button class="modal-close" id="exportModalClose" type="button">&times;</button></div>'+
          '<div class="modal-body" id="exportModalBody"></div>'+
          '<div class="modal-foot" id="exportModalFoot"></div>'+
        '</div></div>';
      (document.getElementById('appMain') || document.body).appendChild(wrap.firstChild);
    }
  })();

  /* ---------- Export dialog ---------- */
  const exportModal     = document.getElementById('exportModal');
  const exportModalBody = document.getElementById('exportModalBody');
  const exportModalFoot = document.getElementById('exportModalFoot');
  function closeExportModal(){ exportModal.classList.remove('open'); }
  document.getElementById('exportModalClose').addEventListener('click', closeExportModal);
  exportModal.addEventListener('click', function(e){ if (e.target===exportModal) closeExportModal(); });

  function exportFileName(p, studentName){
    const clean = function(s){ return String(s).trim().replace(/[^A-Za-z0-9]+/g,'_').replace(/^_+|_+$/g,''); };
    const d = new Date();
    const stamp = d.getFullYear()+String(d.getMonth()+1).padStart(2,'0')+String(d.getDate()).padStart(2,'0')+'_'+
                  String(d.getHours()).padStart(2,'0')+String(d.getMinutes()).padStart(2,'0');
    return clean(studentName)+'_'+clean(p.last)+'_'+clean(p.mrn)+'_'+stamp+'.pdf';
  }

  function downloadBlob(blob, name){
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url; a.download = name; a.style.display = 'none';
    document.body.appendChild(a); a.click();
    setTimeout(function(){ document.body.removeChild(a); URL.revokeObjectURL(url); }, 4000);
  }

  function openExportDialog(p){
    const work = collectStudentWork(p);
    const total = work.notes.length + work.orders.length + work.vitals.length + work.io.length + work.outsideLabs.length;
    const pending = work.orders.filter(function(o){ return o.status!=='resulted'; }).length;

    exportModalBody.innerHTML =
      '<p class="export-intro">Creates one PDF containing a case summary and everything you added to <b>'+
        escapeHtml(p.first+' '+p.last)+'</b>’s chart. Submit the downloaded file as your course director instructs.</p>'+
      '<div class="export-counts">'+
        '<div><span>'+work.notes.length+'</span>Notes</div>'+
        '<div><span>'+work.orders.length+'</span>Orders</div>'+
        '<div><span>'+work.vitals.length+'</span>Vitals</div>'+
        '<div><span>'+work.io.length+'</span>I&amp;O</div>'+
      '</div>'+
      (total===0 ? '<div class="export-msg warn">You haven’t added anything to this chart yet. The PDF will contain only the case summary.</div>' : '')+
      (pending ? '<div class="export-msg warn">'+pending+' order'+(pending===1?' is':'s are')+' still pending and will be listed as “result pending.” Wait for results first if you want them included.</div>' : '')+
      '<div class="field"><label for="exportStudentName">Your name (required)</label>'+
        '<input type="text" id="exportStudentName" autocomplete="name" placeholder="First Last" value="'+escapeHtml(STATE.clinicianName||'')+'"></div>'+
      '<div class="export-msg err" id="exportErr" style="display:none;"></div>'+
      '<div class="export-msg ok" id="exportStatus" style="display:none;"></div>';

    exportModalFoot.innerHTML =
      '<button class="btn-secondary" id="exportCancelBtn" type="button">Close</button>'+
      '<button class="btn-primary" id="exportDownloadBtn" type="button">Download PDF</button>';
    exportModal.classList.add('open');
    const nameEl = document.getElementById('exportStudentName');
    const errEl = document.getElementById('exportErr');
    const statusEl = document.getElementById('exportStatus');
    setTimeout(function(){ nameEl.focus(); }, 30);

    function showErr(msg){ errEl.textContent = msg; errEl.style.display = msg ? 'block' : 'none'; }

    function download(){
      showErr('');
      statusEl.style.display = 'none';
      const name = nameEl.value.trim().replace(/\s+/g,' ');
      if (!name){ showErr('Please enter your name so your instructor knows whose work this is.'); nameEl.focus(); return; }
      STATE.clinicianName = name;
      saveStoredState();
      let built;
      try{ built = buildSubmissionPdf(p, name); }
      catch(e){ console.error(e); showErr('The PDF could not be created ('+e.message+').'); return; }
      const fileName = exportFileName(p, name);
      downloadBlob(new Blob([built.bytes], {type:'application/pdf'}), fileName);
      statusEl.innerHTML = '<b>Downloaded.</b> Saved as <code>'+escapeHtml(fileName)+'</code> (check your Downloads folder).';
      statusEl.style.display = 'block';
    }

    document.getElementById('exportCancelBtn').addEventListener('click', closeExportModal);
    document.getElementById('exportDownloadBtn').addEventListener('click', download);
    nameEl.addEventListener('keydown', function(e){ if (e.key==='Enter') download(); });
  }

  document.getElementById('exportChartBtn').addEventListener('click', function(){
    const p = PATIENT_BY_ID[STATE.currentPatientId];
    if (p) openExportDialog(p);
  });

  function setActiveTab(tab){
    STATE.currentTab = tab;
    tabBtns.forEach(function(b){ b.classList.toggle('active', b.getAttribute('data-tab')===tab); });
    panelOverview.classList.toggle('active',    tab==='overview');
    panelNotes.classList.toggle('active',       tab==='notes');
    panelOrders.classList.toggle('active',      tab==='orders');
    panelMedications.classList.toggle('active', tab==='medications');
    panelVitals.classList.toggle('active',      tab==='vitals');
    panelIO.classList.toggle('active',          tab==='io');
    if (panelImaging) panelImaging.classList.toggle('active', tab==='imaging');
    panelFacilitator.classList.toggle('active', tab==='facilitator');
    const p = PATIENT_BY_ID[STATE.currentPatientId];
    if (!p) return;
    if (tab==='overview')    renderOverviewPanel(p);
    if (tab==='notes')       renderNotesPanel(p);
    if (tab==='orders')      renderOrdersPanel(p);
    if (tab==='medications') renderMedicationsPanel(p);
    if (tab==='vitals')      renderVitalsPanel(p);
    if (tab==='io')          renderIOPanel(p);
    if (tab==='imaging' && panelImaging) renderImagingPanel(p);
    if (tab==='facilitator') renderFacilitatorPanel(p);
  }
  tabBtns.forEach(function(b){ b.addEventListener('click', function(){ setActiveTab(b.getAttribute('data-tab')); }); });

  /* ---------------------------------------------------------------
     RENDER: Overview tab
  --------------------------------------------------------------- */
  function renderOverviewPanel(p){
    const age = calcAge(p.dob);
    const problems = (p.problemList&&p.problemList.length) ? p.problemList.map(function(x){return '<li>'+escapeHtml(x)+'</li>';}).join('') : '<li>None on file.</li>';
    const activeMedList = (p.activeMeds||[]).map(function(m){
      const line = [m.drug, m.dose, m.route, m.frequency].filter(function(x){ return x && String(x).trim(); }).join(' ');
      const detail = [m.indication ? 'for '+m.indication : '', m.startDate ? 'since '+m.startDate : ''].filter(Boolean).join(' \u00b7 ');
      return '<li>'+escapeHtml(line)+(detail ? '<span class="med-detail">'+escapeHtml(detail)+'</span>' : '')+'</li>';
    }).join('');
    const homeMedList = (p.homeMeds&&p.homeMeds.length) ? p.homeMeds.map(function(x){return '<li>'+escapeHtml(x)+'</li>';}).join('') : '';
    const meds = (activeMedList + homeMedList) || '<li>None on file.</li>';
    const v = p.vitals;
    panelOverview.innerHTML =
      '<div class="two-col">'+
        '<div class="card"><h3>Demographics &amp; Admission</h3>'+
          '<div class="kv"><span class="k">MRN</span><span>'+escapeHtml(p.mrn)+'</span></div>'+
          '<div class="kv"><span class="k">DOB / Age</span><span>'+escapeHtml(p.dob)+' ('+age+' y)</span></div>'+
          '<div class="kv"><span class="k">Sex</span><span>'+p.sex+'</span></div>'+
          '<div class="kv"><span class="k">Room</span><span>'+escapeHtml(p.room)+'</span></div>'+
          '<div class="kv"><span class="k">Admitted</span><span>'+fmtDateTime(p.admitAt)+'</span></div>'+
          '<div class="kv"><span class="k">Attending</span><span>'+escapeHtml(p.attending)+'</span></div>'+
          '<div class="kv"><span class="k">Team</span><span>'+escapeHtml(p.team)+'</span></div>'+
          '<div class="kv"><span class="k">Code Status</span><span>'+escapeHtml(p.codeStatus)+'</span></div>'+
        '</div>'+
        '<div class="card"><h3>Most Recent Vitals</h3>'+
          '<div class="kv"><span class="k">Temp</span><span>'+v.temp+'\u00b0F</span></div>'+
          '<div class="kv"><span class="k">Heart Rate</span><span>'+v.hr+' bpm</span></div>'+
          '<div class="kv"><span class="k">Blood Pressure</span><span>'+v.bp+' mmHg</span></div>'+
          '<div class="kv"><span class="k">Resp. Rate</span><span>'+v.rr+' /min</span></div>'+
          '<div class="kv"><span class="k">SpO2</span><span>'+v.spo2+'%</span></div>'+
          '<div class="kv"><span class="k">Pain</span><span>'+v.pain+' / 10</span></div>'+
        '</div>'+
      '</div>'+
      '<div class="two-col">'+
        '<div class="card"><h3>Active Problem List</h3><ul class="plainlist">'+problems+'</ul></div>'+
        '<div class="card"><h3>Active &amp; Home Medications</h3><ul class="plainlist">'+meds+'</ul></div>'+
      '</div>'+
      '<div class="card"><h3>Chief Complaint</h3><div style="font-size:13px;">'+escapeHtml(p.chiefComplaint)+'</div></div>';
  }

  /* ---------------------------------------------------------------
     RENDER: Notes tab + note editor/viewer modal
  --------------------------------------------------------------- */
  const noteModal = document.getElementById('noteModal');
  const noteModalTitle = document.getElementById('noteModalTitle');
  const noteModalBody = document.getElementById('noteModalBody');
  const noteModalFoot = document.getElementById('noteModalFoot');

  function closeNoteModal(){ noteModal.classList.remove('open'); noteModalBody.innerHTML=''; noteModalFoot.innerHTML=''; }
  document.getElementById('noteModalClose').addEventListener('click', closeNoteModal);
  noteModal.addEventListener('click', function(e){ if (e.target===noteModal) closeNoteModal(); });

  function renderNotesPanel(p){
    const notes = (STATE.notes[p.id]||[]).slice().sort(function(a,b){ return b.timestamp-a.timestamp; });
    const rows = notes.map(function(n){
      const tpl = NOTE_TEMPLATES[n.type];
      return '<div class="note-row" data-nid="'+n.id+'">'+
        '<span class="note-type-tag '+n.type+'">'+tpl.tag+'</span>'+
        '<div class="note-row-mid"><div class="note-row-title">'+escapeHtml(noteTitle(n))+'</div>'+
        '<div class="note-row-meta">by '+escapeHtml(n.author||'Unspecified')+'  ·  '+fmtDateTime(n.timestamp)+'</div></div>'+
        '</div>';
    }).join('') || '<div class="empty-state">No notes yet for this patient.</div>';

    panelNotes.innerHTML =
      '<div class="notes-toolbar">'+
        '<div class="newnote-menu">'+
          '<button class="btn-primary" id="newNoteBtn" type="button">+ New Note</button>'+
          '<div class="newnote-list" id="newNoteList">'+
            '<button data-type="progress" type="button">Progress Note (SOAP)</button>'+
            '<button data-type="hp" type="button">History &amp; Physical</button>'+
            '<button data-type="consult" type="button">Consultation</button>'+
            '<button data-type="procedure_note" type="button">Procedure Note</button>'+
            '<button data-type="discharge" type="button">Discharge Summary</button>'+
            '<button data-type="clinical" type="button">Clinical Note</button>'+
            '<button data-type="nursing" type="button">Nursing Note</button>'+
            '<button data-type="nursing_assess" type="button">Nursing Assessment</button>'+
          '</div>'+
        '</div>'+
      '</div>'+
      '<div id="noteRows">'+rows+'</div>';

    const newNoteBtn = document.getElementById('newNoteBtn');
    const newNoteList = document.getElementById('newNoteList');
    newNoteBtn.addEventListener('click', function(e){ e.stopPropagation(); newNoteList.classList.toggle('open'); });
    Array.prototype.forEach.call(newNoteList.querySelectorAll('button'), function(btn){
      btn.addEventListener('click', function(e){
        e.stopPropagation();
        newNoteList.classList.remove('open');
        openNoteEditor(p, btn.getAttribute('data-type'));
      });
    });
    Array.prototype.forEach.call(panelNotes.querySelectorAll('.note-row'), function(row){
      row.addEventListener('click', function(){
        const n = (STATE.notes[p.id]||[]).find(function(x){ return x.id===row.getAttribute('data-nid'); });
        if (n) openNoteViewer(p, n);
      });
    });
  }

  function defaultFieldValue(type, key, p){
    if (type==='discharge'){
      if (key==='admitDate') return fmtDate(p.admitAt);
      if (key==='dischargeDate') return fmtDate(Date.now());
      if (key==='admitDx') return p.chiefComplaint;
    }
    return '';
  }

  function openNoteEditor(p, type){
    const tpl = NOTE_TEMPLATES[type];
    noteModalTitle.textContent = 'New '+tpl.label;
    noteModalBody.innerHTML = tpl.fields.map(function(f){
      return '<div class="field"><label>'+escapeHtml(f.label)+'</label>'+
        '<textarea data-key="'+f.key+'" rows="'+(f.key==='hpi'||f.key==='course'||f.key==='plan'||f.key==='body'||f.key==='data'?4:2)+'">'+escapeHtml(defaultFieldValue(type,f.key,p))+'</textarea></div>';
    }).join('');
    noteModalFoot.innerHTML =
      '<button class="btn-secondary" id="noteCancelBtn" type="button">Cancel</button>'+
      '<button class="btn-primary" id="noteSaveBtn" type="button">Save Note</button>';
    noteModal.classList.add('open');
    document.getElementById('noteCancelBtn').addEventListener('click', closeNoteModal);
    document.getElementById('noteSaveBtn').addEventListener('click', function(){
      const fields = {};
      Array.prototype.forEach.call(noteModalBody.querySelectorAll('textarea'), function(ta){
        fields[ta.getAttribute('data-key')] = ta.value.trim();
      });
      const note = {
        id: uid('note'), type: type,
        author: STATE.clinicianName || 'Unnamed Student',
        timestamp: Date.now(), fields: fields
      };
      if (!STATE.notes[p.id]) STATE.notes[p.id]=[];
      STATE.notes[p.id].push(note);
      saveStoredState();
      closeNoteModal();
      renderNotesPanel(p);
    });
  }

  function openNoteViewer(p, note){
    const tpl = NOTE_TEMPLATES[note.type];
    noteModalTitle.textContent = tpl.label+' — '+p.first+' '+p.last;
    noteModalBody.innerHTML =
      '<div class="note-row-meta" style="margin-bottom:10px;">Author: '+escapeHtml(note.author||'Unspecified')+'  ·  '+fmtDateTime(note.timestamp)+'</div>'+
      '<div class="note-view-content">'+compileNoteHtml(note)+'</div>';
    noteModalFoot.innerHTML =
      '<button class="btn-secondary" id="notePrintBtn" type="button">Print</button>'+
      '<button class="btn-primary" id="noteCloseBtn" type="button">Close</button>';
    noteModal.classList.add('open');
    document.getElementById('noteCloseBtn').addEventListener('click', closeNoteModal);
    document.getElementById('notePrintBtn').addEventListener('click', function(){ window.print(); });
  }

  /* ---------------------------------------------------------------
     RENDER: Orders & Results tab
  --------------------------------------------------------------- */
  function renderLabLinesHtml(lines){
    return lines.map(function(l){
      const flagClass = l.flag==='C' ? 'C' : (l.flag||'');
      const flagText = l.flag==='C' ? 'CRIT' : (l.flag||'');
      return '<div class="lab-line"><span class="lname">'+escapeHtml(l.label)+'</span>'+
        '<span class="lval">'+l.value+' '+escapeHtml(l.unit)+'</span>'+
        '<span class="lflag '+flagClass+'">'+flagText+'</span>'+
        '<span class="lrange">ref '+l.range+'</span></div>';
    }).join('');
  }

  /* Order picker: one checklist per order domain. Categories render as
     collapsible groups so the catalog stays organized and compact, and any
     number of items can be checked and added to the order list at once. */
  function renderOrderSelectHtml(groups, prefix, fieldLabel, placeholder){
    const single = prefix==='diet';   /* diet orders are mutually exclusive: one at a time */
    const groupsHtml = groups.map(function(g, gi){
      return '<details class="order-check-group">'+
        '<summary><span class="ocg-name">'+escapeHtml(g.category)+'</span>'+
          '<span class="ocg-count" data-group-count="'+prefix+'_'+gi+'"></span></summary>'+
        '<div class="order-check-items">'+
          g.items.map(function(it){
            const cid = 'chk_'+prefix+'_'+escapeHtml(it.id);
            return '<label class="order-check-item" for="'+cid+'">'+
              '<input type="'+(single?'radio':'checkbox')+'"'+(single?' name="chk_'+prefix+'"':'')+' class="order-check" id="'+cid+'" data-prefix="'+prefix+'" data-group="'+prefix+'_'+gi+'" value="'+escapeHtml(it.id)+'">'+
              '<span>'+escapeHtml(it.label)+'</span></label>';
          }).join('')+
        '</div>'+
      '</details>';
    }).join('');
    return '<div class="order-picker order-picker-multi">'+
        '<div class="order-picker-field">'+
          '<div class="order-picker-label" id="lbl_'+prefix+'">'+escapeHtml(fieldLabel)+' <span class="order-picker-sub">'+(single?'— select one':'— check all that apply')+'</span></div>'+
          '<div class="order-checklist" role="group" aria-labelledby="lbl_'+prefix+'" id="sel_'+prefix+'" data-prefix="'+prefix+'">'+
            groupsHtml+
          '</div>'+
        '</div>'+
        '<div class="order-picker-actions">'+
          '<button class="btn-secondary order-clear-btn" type="button" data-clear="'+prefix+'" disabled>Clear</button>'+
          '<button class="btn-secondary order-add-btn" type="button" data-add="'+prefix+'" disabled>'+(single?'Set Diet Order':'Add Selected to Order List')+'</button>'+
        '</div>'+
      '</div>'+
      '<div class="order-picker-hint" id="hint_'+prefix+'"></div>';
  }

  /* Staged orders live in memory per patient until the student signs them. */
  function getOrderCart(patientId){
    if (!STATE.orderCart[patientId]) STATE.orderCart[patientId] = [];
    return STATE.orderCart[patientId];
  }

  const ORDER_DOMAIN_LABEL = { lab:'Lab', img:'Imaging', proc:'Procedure', med:'Med' };

  function renderOrderCartHtml(patientId){
    const cart = getOrderCart(patientId);
    if (!cart.length) return '<div class="order-cart-empty">No orders staged yet. Check one or more items above and add them to the list, then sign them below.</div>';
    return cart.map(function(entry, i){
      return '<div class="order-cart-item">'+
        '<span class="order-cart-domain">'+escapeHtml(ORDER_DOMAIN_LABEL[entry.domain]||entry.domain)+'</span>'+
        '<span class="order-cart-label">'+escapeHtml(entry.label)+'</span>'+
        '<button class="order-cart-remove" type="button" data-cart-remove="'+i+'" aria-label="Remove '+escapeHtml(entry.label)+' from order list">Remove</button>'+
        '</div>';
    }).join('');
  }

  function renderOrdersPanel(p){
    panelOrders.innerHTML =
      '<div class="subtab-strip">'+
        '<button class="subtab-btn" data-sub="place" type="button">Place Orders</button>'+
        '<button class="subtab-btn" data-sub="history" type="button">Order History &amp; Results</button>'+
        '<button class="subtab-btn" data-sub="trends" type="button">Trends</button>'+
      '</div>'+
      '<div class="subtab-panel" id="subPlace">'+
        '<div class="card"><h3>Laboratory</h3>'+renderOrderSelectHtml(buildLabOrderGroups(),'lab','Laboratory order','— Select a laboratory test —')+'</div>'+
        '<div class="card"><h3>Imaging</h3>'+renderOrderSelectHtml(buildImagingOrderGroups(),'img','Imaging / diagnostic study','— Select an imaging study —')+'</div>'+
        '<div class="card"><h3>Procedures</h3>'+renderOrderSelectHtml(buildProcedureOrderGroups(),'proc','Procedure','— Select a procedure —')+'</div>'+
        '<div class="card"><h3>Diet &amp; Nutrition</h3>'+renderOrderSelectHtml(buildDietOrderGroups(),'diet','Diet order','— Select a diet / nutrition order —')+'</div>'+
        '<div class="card"><h3>Medications</h3>'+renderOrderSelectHtml(buildMedicationOrderGroups(),'med','Medication','— Select a medication —')+
          '<div style="border-top:1px solid var(--border);margin-top:14px;padding-top:12px;">'+
            '<div style="font-size:11.5px;font-weight:700;color:var(--teal-dark);text-transform:uppercase;letter-spacing:.05em;margin-bottom:8px;">Custom Medication Order</div>'+
            '<div class="field-row">'+
              '<div class="field"><label>Medication</label><input type="text" id="customMedDrug" placeholder="e.g., Ceftriaxone"></div>'+
              '<div class="field"><label>Dose</label><input type="text" id="customMedDose" placeholder="e.g., 1 g"></div>'+
            '</div>'+
            '<div class="field-row">'+
              '<div class="field"><label>Route</label><select id="customMedRoute">'+
                ['PO','IV','IM','SC','SL','PR','Topical','Inhaled','Other'].map(function(r){ return '<option value="'+r+'">'+r+'</option>'; }).join('')+
              '</select></div>'+
              '<div class="field"><label>Frequency</label><select id="customMedFreq">'+
                ['Once / STAT','Daily','BID','TID','QID','Q4H','Q6H','Q8H','Q12H','PRN','Continuous infusion'].map(function(f){ return '<option value="'+f+'">'+f+'</option>'; }).join('')+
              '</select></div>'+
            '</div>'+
            '<div class="field"><label>PRN Indication (optional)</label><input type="text" id="customMedPrnIndication" placeholder="e.g., pain, nausea — leave blank if scheduled"></div>'+
            '<div id="customMedError" style="color:var(--red);font-size:12px;margin-bottom:6px;display:none;"></div>'+
            '<div style="display:flex;justify-content:flex-end;"><button class="btn-secondary" id="addCustomMedBtn" type="button">Add Custom Medication to Order List</button></div>'+
          '</div>'+
        '</div>'+
        '<div class="card order-cart"><h4>Pending Order List (not yet signed)</h4>'+
          '<div id="orderCartList" aria-live="polite">'+renderOrderCartHtml(p.id)+'</div>'+
        '</div>'+
        '<div class="order-submit-row"><span class="sel-count" id="selCount">0 staged</span><button class="btn-primary" id="placeOrdersBtn" disabled type="button">Sign &amp; Place Orders</button></div>'+
      '</div>'+
      '<div class="subtab-panel" id="subHistory"></div>'+
      '<div class="subtab-panel" id="subTrends"></div>';

    const subBtns = Array.prototype.slice.call(panelOrders.querySelectorAll('.subtab-btn'));
    const subPlace = document.getElementById('subPlace');
    const subHistory = document.getElementById('subHistory');
    const subTrends = document.getElementById('subTrends');
    function setSub(sub){
      STATE.ordersSubTab = sub;
      subBtns.forEach(function(b){ b.classList.toggle('active', b.getAttribute('data-sub')===sub); });
      subPlace.classList.toggle('active', sub==='place');
      subHistory.classList.toggle('active', sub==='history');
      subTrends.classList.toggle('active', sub==='trends');
      if (sub==='history') renderOrderHistory(p);
      if (sub==='trends') renderTrendsPanel(p);
    }
    subBtns.forEach(function(b){ b.addEventListener('click', function(){ setSub(b.getAttribute('data-sub')); }); });
    setSub(STATE.ordersSubTab||'place');

    const selCountEl = document.getElementById('selCount');
    const placeBtn = document.getElementById('placeOrdersBtn');
    const cartListEl = document.getElementById('orderCartList');
    const CATALOG_BY_PREFIX = {
      lab:  buildLabOrderGroups(),
      img:  buildImagingOrderGroups(),
      proc: buildProcedureOrderGroups(),
      diet: buildDietOrderGroups(),
      med:  buildMedicationOrderGroups()
    };
    const PLACE_CATEGORY = { lab:'lab', img:'imaging', proc:'procedure', diet:'diet', med:'medication' };

    function findCatalogItem(prefix, id){
      const groups = CATALOG_BY_PREFIX[prefix] || [];
      for (let i=0;i<groups.length;i++){
        const items = groups[i].items;
        for (let j=0;j<items.length;j++){ if (items[j].id===id) return items[j]; }
      }
      return null;
    }
    function setHint(prefix, msg, warn){
      const el = document.getElementById('hint_'+prefix);
      if (!el) return;
      el.textContent = msg || '';
      el.classList.toggle('warn', !!warn);
    }
    function refreshCart(){
      const cart = getOrderCart(p.id);
      cartListEl.innerHTML = renderOrderCartHtml(p.id);
      Array.prototype.slice.call(cartListEl.querySelectorAll('[data-cart-remove]')).forEach(function(btn){
        btn.addEventListener('click', function(){
          const idx = parseInt(btn.getAttribute('data-cart-remove'),10);
          cart.splice(idx,1);
          refreshCart();
        });
      });
      selCountEl.textContent = cart.length+' staged';
      placeBtn.disabled = cart.length===0;
    }

    Array.prototype.slice.call(panelOrders.querySelectorAll('.order-checklist')).forEach(function(list){
      const prefix = list.getAttribute('data-prefix');
      const addBtn = panelOrders.querySelector('[data-add="'+prefix+'"]');
      const clearBtn = panelOrders.querySelector('[data-clear="'+prefix+'"]');
      const boxes = Array.prototype.slice.call(list.querySelectorAll('.order-check'));

      function checkedBoxes(){ return boxes.filter(function(b){ return b.checked; }); }
      function refreshPicker(){
        const n = checkedBoxes().length;
        addBtn.disabled = n===0;
        clearBtn.disabled = n===0;
        if (prefix==='diet') addBtn.textContent = 'Set Diet Order';
        else addBtn.textContent = n>0 ? 'Add '+n+' Selected to Order List' : 'Add Selected to Order List';
        Array.prototype.slice.call(list.querySelectorAll('[data-group-count]')).forEach(function(badge){
          const gid = badge.getAttribute('data-group-count');
          const c = boxes.filter(function(b){ return b.checked && b.getAttribute('data-group')===gid; }).length;
          badge.textContent = c ? c+' selected' : '';
        });
      }
      boxes.forEach(function(b){
        b.addEventListener('change', function(){ setHint(prefix, ''); refreshPicker(); });
      });
      clearBtn.addEventListener('click', function(){
        boxes.forEach(function(b){ b.checked = false; });
        setHint(prefix, '');
        refreshPicker();
      });
      addBtn.addEventListener('click', function(){
        const cart = getOrderCart(p.id);
        const added = [], dups = [];
        if (prefix==='diet'){
          /* One diet order at a time: a newly chosen diet replaces any diet already staged. */
          const pick = checkedBoxes()[0];
          if (!pick) return;
          const item = findCatalogItem(prefix, pick.value);
          if (!item) return;
          let replaced = null;
          for (let i=cart.length-1;i>=0;i--){
            if (cart[i].domain==='diet'){
              if (cart[i].itemId===item.id){ setHint(prefix, item.label+' is already on the pending order list.', true); return; }
              replaced = cart[i].label;
              cart.splice(i,1);
            }
          }
          cart.push({ domain:prefix, itemId:item.id, label:item.label, medData:null });
          pick.checked = false;
          setHint(prefix, 'Diet order set: '+item.label+(replaced ? ' (replaced '+replaced+')' : ''));
          refreshPicker();
          refreshCart();
          return;
        }
        checkedBoxes().forEach(function(b){
          const item = findCatalogItem(prefix, b.value);
          if (!item) return;
          const dup = cart.some(function(e){ return e.domain===prefix && e.itemId===item.id; });
          if (dup){ dups.push(item.label); }
          else {
            cart.push({ domain:prefix, itemId:item.id, label:item.label, medData:null });
            added.push(item.label);
          }
          b.checked = false;
        });
        let msg = '';
        if (added.length) msg = 'Added '+added.length+' to the order list'+(added.length<=3 ? ': '+added.join('; ') : '.');
        if (dups.length) msg += (msg?' ':'')+'Already on the list: '+dups.join('; ')+'.';
        setHint(prefix, msg, !added.length && dups.length>0);
        refreshPicker();
        refreshCart();
      });
      refreshPicker();
    });

    placeBtn.addEventListener('click', function(){
      const cart = getOrderCart(p.id);
      if (!cart.length) return;
      const buckets = { lab:[], img:[], proc:[], diet:[], med:[] };
      cart.forEach(function(e){
        if (buckets[e.domain]) buckets[e.domain].push({ id:e.itemId, label:e.label, medData:e.medData||null });
      });
      Object.keys(buckets).forEach(function(prefix){
        if (buckets[prefix].length) placeOrders(p.id, PLACE_CATEGORY[prefix], buckets[prefix]);
      });
      STATE.orderCart[p.id] = [];
      refreshCart();
      renderPatientList();
      setSub('history');
    });

    const addCustomMedBtn = document.getElementById('addCustomMedBtn');
    addCustomMedBtn.addEventListener('click', function(){
      const drugEl = document.getElementById('customMedDrug');
      const doseEl = document.getElementById('customMedDose');
      const routeEl = document.getElementById('customMedRoute');
      const freqEl = document.getElementById('customMedFreq');
      const prnEl = document.getElementById('customMedPrnIndication');
      const errEl = document.getElementById('customMedError');
      const drug = drugEl.value.trim();
      const dose = doseEl.value.trim();
      const route = routeEl.value;
      const frequency = freqEl.value;
      const prnIndication = prnEl.value.trim();
      if (!drug || !dose){
        errEl.textContent = 'Enter at least a medication name and a dose.';
        errEl.style.display = 'block';
        return;
      }
      errEl.style.display = 'none';
      const prn = frequency==='PRN' || !!prnIndication;
      const label = drug+' '+dose+' '+route+' '+frequency+(prnIndication ? ' PRN '+prnIndication : '');
      getOrderCart(p.id).push({
        domain: 'med',
        itemId: 'custom_'+uid('med'),
        label: label,
        medData: { drug:drug, dose:dose, route:route, frequency:frequency, prn:prn, indication:prnIndication, label:label }
      });
      drugEl.value=''; doseEl.value=''; prnEl.value='';
      refreshCart();
    });

    refreshCart();
  }

  function orderResultBodyHtml(order){
    if (!order.result) return '';
    if (order.result.kind==='numeric') return '<div class="order-result">'+renderLabLinesHtml(order.result.lines)+'</div>';
    const thumbs = (order.category==='imaging' && order.result.images && order.result.images.length)
      ? imageThumbsHtml(order, PATIENT_BY_ID[STATE.currentPatientId] || {}) : '';
    return '<div class="order-result">'+escapeHtml(order.result.text)+'</div>'+thumbs;
  }

  /* ---------------------------------------------------------------
     RENDER: Trends — pivots every resulted numeric lab (prior records
     and current encounter alike) into one analyte-by-date table. This
     is the view that lets a student distinguish an acute rise from a
     long-standing chronic derangement, which a single result cannot
     show. Analytes with only one data point are listed separately so
     the trended values stay uncluttered.
  --------------------------------------------------------------- */
  function collectTrendSeries(p){
    const list = (STATE.orders[p.id]||[]).filter(function(o){
      return o.category==='lab' && o.status==='resulted' && o.result && o.result.kind==='numeric';
    }).sort(function(a,b){ return a.resultAt-b.resultAt; });

    // Build a map from calendar-date string -> earliest resultAt timestamp for that date.
    // This ensures that multiple panels resulted on the same calendar day collapse into a
    // single column rather than producing one column per panel's unique millisecond timestamp.
    const dateKeyMap = {}; // dateStr -> canonical ts (earliest on that date)
    list.forEach(function(o){
      const dateStr = fmtDate(o.resultAt);
      if (dateKeyMap[dateStr] === undefined || o.resultAt < dateKeyMap[dateStr]){
        dateKeyMap[dateStr] = o.resultAt;
      }
    });

    const byComp = {};
    const compOrder = [];
    const dateSet = {};
    list.forEach(function(o){
      // Map this order's timestamp to the canonical key for its calendar date
      const ts = dateKeyMap[fmtDate(o.resultAt)];
      dateSet[ts] = true;
      (o.result.lines||[]).forEach(function(l){
        if (!byComp[l.compId]){
          byComp[l.compId] = { compId:l.compId, label:l.label, unit:l.unit, range:l.range, points:{} };
          compOrder.push(l.compId);
        }
        byComp[l.compId].points[ts] = { value:l.value, raw:l.raw, flag:l.flag, historical:!!o.historical };
      });
    });
    // Newest date on the left → descending sort for column display.
    // The sparkline needs oldest-first so its left-to-right line reads chronologically;
    // expose a separate ascending copy for that purpose.
    const datesAsc = Object.keys(dateSet).map(Number).sort(function(a,b){ return a-b; });
    const dates    = datesAsc.slice().reverse();
    return { dates: dates, datesAsc: datesAsc, comps: compOrder.map(function(id){ return byComp[id]; }) };
  }

  function sparklineHtml(comp, dates){
    const pts = dates.map(function(d){ return comp.points[d]; }).filter(function(x){ return x && typeof x.raw==='number' && isFinite(x.raw); });
    if (pts.length < 2) return '';
    const vals = pts.map(function(x){ return x.raw; });
    let lo = Math.min.apply(null, vals), hi = Math.max.apply(null, vals);
    if (hi===lo){ hi = lo + 1; lo = lo - 1; }
    const W = 88, H = 22, pad = 3;
    const step = (W - pad*2) / (pts.length - 1);
    const coords = pts.map(function(x, i){
      const px = pad + i*step;
      const py = H - pad - ((x.raw - lo) / (hi - lo)) * (H - pad*2);
      return { x: px.toFixed(1), y: py.toFixed(1), flag: x.flag };
    });
    const path = coords.map(function(c,i){ return (i===0?'M':'L')+c.x+' '+c.y; }).join(' ');
    const dotsHtml = coords.map(function(c){
      const fill = (c.flag==='C') ? 'var(--red)' : (c.flag==='H' ? 'var(--red)' : (c.flag==='L' ? '#1d6fae' : 'var(--teal)'));
      return '<circle cx="'+c.x+'" cy="'+c.y+'" r="2" fill="'+fill+'"/>';
    }).join('');
    return '<svg class="trend-spark" width="'+W+'" height="'+H+'" viewBox="0 0 '+W+' '+H+'" aria-hidden="true">'+
      '<path d="'+path+'" fill="none" stroke="var(--ink-faint)" stroke-width="1.2" stroke-linejoin="round" stroke-linecap="round"/>'+
      dotsHtml+'</svg>';
  }

  function trendCellHtml(pt){
    if (!pt) return '<td class="trend-cell empty">\u2014</td>';
    const cls = pt.flag==='C' ? 'crit' : (pt.flag==='H' ? 'hi' : (pt.flag==='L' ? 'lo' : ''));
    const flagTxt = pt.flag==='C' ? ' CRIT' : (pt.flag ? ' '+pt.flag : '');
    return '<td class="trend-cell '+cls+'">'+pt.value+'<span class="trend-flag">'+flagTxt+'</span></td>';
  }

  /* ---------------------------------------------------------------
     Outside-records helpers — read and write priorRecords.labs for
     the currently open patient, persisting through the same override
     mechanism used for demographic edits:
       • custom patients   → mutate the object in STATE.customPatients
       • built-in patients → accumulate into STATE.patientOverrides[id]
     Both paths then re-run buildPriorOrders so the historical order
     objects in STATE.orders stay in sync with the source array.
  --------------------------------------------------------------- */
  function getPatientPriorLabs(patientId){
    const p = PATIENT_BY_ID[patientId];
    return (p && p.priorRecords && p.priorRecords.labs) ? p.priorRecords.labs : [];
  }

  function addPatientPriorLab(patientId, entry){
    // Find the mutable patient object — either custom or a writable override stub
    let mutable = STATE.customPatients.find(function(cp){ return cp.id===patientId; });
    if (!mutable){
      // Built-in patient: work through patientOverrides
      if (!STATE.patientOverrides[patientId]) STATE.patientOverrides[patientId] = {};
      const ov = STATE.patientOverrides[patientId];
      // Bootstrap priorRecords from the canonical patient if the override doesn't have it yet
      const canonical = PATIENTS.find(function(bp){ return bp.id===patientId; }) || {};
      if (!ov.priorRecords){
        const baseLabs = (canonical.priorRecords && canonical.priorRecords.labs) ? canonical.priorRecords.labs.slice() : [];
        ov.priorRecords = { labs: baseLabs, imaging: [], procedures: [] };
      }
      mutable = ov;
    }
    if (!mutable.priorRecords) mutable.priorRecords = { labs:[], imaging:[], procedures:[] };
    if (!mutable.priorRecords.labs) mutable.priorRecords.labs = [];
    mutable.priorRecords.labs.push(entry);

    // Rebuild the index so PATIENT_BY_ID reflects the new priorRecords value
    reindexPatients();
    // Rebuild prior orders from scratch and prepend them; current-encounter orders are kept
    const currentEncounterOrders = (STATE.orders[patientId]||[]).filter(function(o){ return !o.historical; });
    const freshPrior = buildPriorOrders(PATIENT_BY_ID[patientId]);
    STATE.orders[patientId] = freshPrior.concat(currentEncounterOrders);
    saveStoredState();
  }

  function removePatientPriorLab(patientId, index){
    let mutable = STATE.customPatients.find(function(cp){ return cp.id===patientId; });
    if (!mutable){
      if (!STATE.patientOverrides[patientId]) return;
      mutable = STATE.patientOverrides[patientId];
    }
    if (!mutable.priorRecords || !mutable.priorRecords.labs) return;
    mutable.priorRecords.labs.splice(index, 1);
    reindexPatients();
    const currentEncounterOrders = (STATE.orders[patientId]||[]).filter(function(o){ return !o.historical; });
    const freshPrior = buildPriorOrders(PATIENT_BY_ID[patientId]);
    STATE.orders[patientId] = freshPrior.concat(currentEncounterOrders);
    saveStoredState();
  }

  /* Build an inline outside-records entry form (mirrors the new-patient builder
     hist rows, but rendered in-place inside the Trends panel). */
  function renderOutsideRecordsFormHtml(panelId, values){
    // Reuse the existing per-component value fields renderer
    return renderLabValueFieldsHtml(panelId, values || null);
  }

  function bindOutsideRecordsPanel(p, host){
    const listEl       = host.querySelector('#orList');
    const addBtn       = host.querySelector('#orAddBtn');
    const formWrap     = host.querySelector('#orFormWrap');
    const dateInput    = host.querySelector('#orDate');
    const panelSel     = host.querySelector('#orPanel');
    const byInput      = host.querySelector('#orBy');
    const valsHost     = host.querySelector('#orValsHost');
    const saveBtn      = host.querySelector('#orSaveBtn');
    const cancelBtn    = host.querySelector('#orCancelBtn');

    function paintList(){
      const labs = getPatientPriorLabs(p.id);
      if (!labs.length){
        listEl.innerHTML = '<div style="font-size:12px;color:var(--ink-faint);padding:4px 0 8px;">No outside records entered yet.</div>';
      } else {
        listEl.innerHTML = labs.map(function(e, i){
          const panel = LAB_PANELS[e.panelId];
          return '<div class="outside-record-item">'+
            '<span class="or-date">'+escapeHtml(e.date)+'</span>'+
            '<span class="or-label">'+(panel ? escapeHtml(panel.label) : escapeHtml(e.panelId))+'</span>'+
            '<span class="or-src">'+(e.orderedBy ? escapeHtml(e.orderedBy) : 'Outside records')+'</span>'+
            '<button class="or-del" data-or-idx="'+i+'" type="button" aria-label="Remove this record">Remove</button>'+
            '</div>';
        }).join('');
        Array.prototype.forEach.call(listEl.querySelectorAll('[data-or-idx]'), function(btn){
          btn.addEventListener('click', function(){
            const idx = parseInt(btn.getAttribute('data-or-idx'), 10);
            if (!window.confirm('Remove this outside lab record? This cannot be undone.')) return;
            removePatientPriorLab(p.id, idx);
            renderTrendsPanel(p);
          });
        });
      }
    }

    function paintVals(){
      valsHost.innerHTML = renderOutsideRecordsFormHtml(panelSel.value, null);
    }

    paintList();
    panelSel.addEventListener('change', paintVals);
    paintVals();

    addBtn.addEventListener('click', function(){
      formWrap.style.display = '';
      addBtn.style.display = 'none';
      dateInput.value = '';
      byInput.value = '';
      panelSel.value = panelSel.options[0] ? panelSel.options[0].value : '';
      paintVals();
      dateInput.focus();
    });

    cancelBtn.addEventListener('click', function(){
      formWrap.style.display = 'none';
      addBtn.style.display = '';
    });

    saveBtn.addEventListener('click', function(){
      const date = dateInput.value.trim();
      const panelId = panelSel.value;
      if (!date){ dateInput.focus(); dateInput.style.outline='2px solid var(--red)'; return; }
      dateInput.style.outline='';
      if (!panelId) return;
      const ts = parseHistoryDate(date);
      if (ts===null){ dateInput.style.outline='2px solid var(--red)'; return; }
      dateInput.style.outline='';
      const panel = LAB_PANELS[panelId];
      const values = {};
      if (panel && panel.kind==='text'){
        const textEl = valsHost.querySelector('[data-labtext]');
        if (textEl && textEl.value.trim()) values.text = textEl.value.trim();
      } else {
        Array.prototype.forEach.call(valsHost.querySelectorAll('[data-comp]'), function(inp){
          const v = inp.value.trim();
          if (v!=='' && !isNaN(parseFloat(v))) values[inp.getAttribute('data-comp')] = parseFloat(v);
        });
      }
      const entry = { date: date, panelId: panelId, values: values, orderedBy: byInput.value.trim() || undefined };
      addPatientPriorLab(p.id, entry);
      renderTrendsPanel(p);  // full re-render picks up the new record
    });
  }

  function renderTrendsPanel(p){
    const host = document.getElementById('subTrends');
    if (!host) return;
    const series = collectTrendSeries(p);
    if (!series.dates.length){
      // Even with no data yet, still render the Outside Records card so
      // an instructor can enter historical labs from this very first visit.
      const numericPanelOptsEmpty = (function(){
        return buildLabOrderGroups().map(function(g){
          const opts = g.items.filter(function(it){ return LAB_PANELS[it.id] && LAB_PANELS[it.id].kind==='numeric'; })
            .map(function(it){ return '<option value="'+escapeHtml(it.id)+'">'+escapeHtml(it.label)+'</option>'; }).join('');
          return opts ? '<optgroup label="'+escapeHtml(g.category)+'">'+opts+'</optgroup>' : '';
        }).join('');
      })();
      host.innerHTML =
        '<div class="card">'+
          '<div class="outside-records-bar">'+
            '<div><h3 style="margin:0 0 2px;">Prior &amp; Outside Records</h3>'+
              '<p style="margin:0;font-size:12px;color:var(--ink-dim);">Enter historical labs from outside facilities or prior encounters to populate the trend table.</p>'+
            '</div>'+
            '<button class="btn-secondary" id="orAddBtn" type="button" style="flex-shrink:0;">+ Add Outside Lab</button>'+
          '</div>'+
          '<div class="outside-record-list" id="orList"></div>'+
          '<div class="outside-form" id="orFormWrap" style="display:none;">'+
            '<div class="outside-form-grid">'+
              '<div class="field" style="margin:0;"><label>Date of Service</label>'+
                '<input type="date" id="orDate" style="width:100%;"></div>'+
              '<div class="field" style="margin:0;"><label>Panel</label>'+
                '<select id="orPanel" style="width:100%;">'+numericPanelOptsEmpty+'</select></div>'+
              '<div class="field" style="margin:0;"><label>Source / Provider</label>'+
                '<input type="text" id="orBy" placeholder="e.g., PCP office, outside hospital" style="width:100%;"></div>'+
            '</div>'+
            '<div class="outside-form-vals" id="orValsHost"></div>'+
            '<div class="outside-form-foot">'+
              '<button class="btn-secondary" id="orCancelBtn" type="button">Cancel</button>'+
              '<button class="btn-primary" id="orSaveBtn" type="button">Save Record</button>'+
            '</div>'+
          '</div>'+
        '</div>'+
        '<div class="empty-state">No numeric lab results on file yet. Add outside records above, or order labs from the Place Orders tab.</div>';
      bindOutsideRecordsPanel(p, host);
      return;
    }
    const trended = series.comps.filter(function(c){ return Object.keys(c.points).length >= 2; });
    const single = series.comps.filter(function(c){ return Object.keys(c.points).length < 2; });

    const headHtml = '<tr><th class="trend-analyte">Analyte</th>'+
      series.dates.map(function(d){
        const anyHist = series.comps.some(function(c){ return c.points[d] && c.points[d].historical; });
        return '<th>'+fmtDate(d)+(anyHist?'<span class="trend-prior">prior</span>':'<span class="trend-prior cur">this stay</span>')+'</th>';
      }).join('')+
      '<th class="trend-spark-col">Trend</th><th class="trend-ref">Reference</th></tr>';

    function bodyRows(comps){
      return comps.map(function(c){
        return '<tr><td class="trend-analyte">'+escapeHtml(c.label)+
          '<span class="trend-unit">'+escapeHtml(c.unit||'')+'</span></td>'+
          series.dates.map(function(d){ return trendCellHtml(c.points[d]); }).join('')+
          '<td class="trend-spark-col">'+sparklineHtml(c, series.datesAsc)+'</td>'+
          '<td class="trend-ref">'+escapeHtml(c.range)+'</td></tr>';
      }).join('');
    }

    // Build the numeric lab panel options for the Outside Records panel picker
    const numericPanelOpts = (function(){
      return buildLabOrderGroups().map(function(g){
        const opts = g.items.filter(function(it){ return LAB_PANELS[it.id] && LAB_PANELS[it.id].kind==='numeric'; })
          .map(function(it){ return '<option value="'+escapeHtml(it.id)+'">'+escapeHtml(it.label)+'</option>'; }).join('');
        return opts ? '<optgroup label="'+escapeHtml(g.category)+'">'+opts+'</optgroup>' : '';
      }).join('');
    })();

    host.innerHTML =
      // ---- Outside Records entry card ----
      '<div class="card">'+
        '<div class="outside-records-bar">'+
          '<div><h3 style="margin:0 0 2px;">Prior &amp; Outside Records</h3>'+
            '<p style="margin:0;font-size:12px;color:var(--ink-dim);">Enter historical labs from outside facilities or prior encounters to populate the trend table below.</p>'+
          '</div>'+
          '<button class="btn-secondary" id="orAddBtn" type="button" style="flex-shrink:0;">+ Add Outside Lab</button>'+
        '</div>'+
        '<div class="outside-record-list" id="orList"></div>'+
        // Inline entry form — hidden until "Add Outside Lab" is clicked
        '<div class="outside-form" id="orFormWrap" style="display:none;">'+
          '<div class="outside-form-grid">'+
            '<div class="field" style="margin:0;"><label>Date of Service</label>'+
              '<input type="date" id="orDate" style="width:100%;"></div>'+
            '<div class="field" style="margin:0;"><label>Panel</label>'+
              '<select id="orPanel" style="width:100%;">'+numericPanelOpts+'</select></div>'+
            '<div class="field" style="margin:0;"><label>Source / Provider</label>'+
              '<input type="text" id="orBy" placeholder="e.g., PCP office, outside hospital" style="width:100%;"></div>'+
          '</div>'+
          '<div class="outside-form-vals" id="orValsHost"></div>'+
          '<div class="outside-form-foot">'+
            '<button class="btn-secondary" id="orCancelBtn" type="button">Cancel</button>'+
            '<button class="btn-primary" id="orSaveBtn" type="button">Save Record</button>'+
          '</div>'+
        '</div>'+
      '</div>'+
      // ---- Trend tables ----
      '<div class="card"><h3>Trended Results</h3>'+
        '<p style="font-size:12px;color:var(--ink-dim);margin-top:0;">Every resulted numeric lab for this patient, newest to oldest (left to right) \u2014 prior/outside records and this admission together. Use the interval between columns to judge whether an abnormal value is new or long-standing.</p>'+
        (trended.length
          ? '<div class="trend-wrap"><table class="trend-table"><thead>'+headHtml+'</thead><tbody>'+bodyRows(trended)+'</tbody></table></div>'
          : (series.dates.length
              ? '<div class="empty-state">Only one result on file so far \u2014 nothing to trend yet. Add an outside record above or order additional labs.</div>'
              : '<div class="empty-state">No numeric lab results on file yet. Add outside records above, or order labs from the Place Orders tab.</div>'))+
      '</div>'+
      (single.length
        ? '<div class="card"><h3>Single Data Point (no trend available)</h3>'+
            '<div class="trend-wrap"><table class="trend-table"><thead>'+headHtml+'</thead><tbody>'+bodyRows(single)+'</tbody></table></div>'+
          '</div>'
        : '');

    bindOutsideRecordsPanel(p, host);
  }

  /* ---------------------------------------------------------------
     RENDER: Order history — ONE table format for every result on every
     patient, current encounter and prior records alike. The two lists
     differ in what they contain, not in how they are read, so a student
     learns a single scanning pattern: item, source, date, status.
     Sort state is per-group because their useful default orderings
     differ (a live encounter reads newest-first; a reference archive
     reads grouped by item so repeats of one test sit together).
  --------------------------------------------------------------- */
  const ORDER_SORT = {
    current: { key:'date',  dir:'desc' },
    prior:   { key:'label', dir:'asc'  }
  };

  function orderSortComparator(state){
    return function(a, b){
      const dir = (state.dir==='asc') ? 1 : -1;
      if (state.key==='date'){
        if (a.orderedAt!==b.orderedAt) return (a.orderedAt-b.orderedAt)*dir;
        return a.label.localeCompare(b.label);
      }
      if (state.key==='source'){
        const c = (a.orderedBy||'').localeCompare(b.orderedBy||'');
        if (c!==0) return c*dir;
        return b.orderedAt-a.orderedAt;
      }
      if (state.key==='status'){
        const rank = function(o){ return o.status==='resulted' ? (o.critical?0:2) : 1; };
        if (rank(a)!==rank(b)) return (rank(a)-rank(b))*dir;
        return b.orderedAt-a.orderedAt;
      }
      const c = a.label.localeCompare(b.label);
      if (c!==0) return c*dir;
      return b.orderedAt-a.orderedAt;
    };
  }

  function orderCategoryLabel(o){
    return o.category==='lab' ? 'Lab'
      : o.category==='imaging' ? 'Imaging'
      : o.category==='procedure' ? 'Procedure' : 'Medication';
  }

  function orderStatusText(o){
    if (o.status!=='resulted') return 'Pending';
    if (o.category==='procedure') return 'Completed';
    if (o.category==='medication') return o.critical ? 'Allergy Alert' : 'Active';
    return o.critical ? 'Critical' : 'Resulted';
  }

  function ordersTableHtml(list, groupKey){
    const state = ORDER_SORT[groupKey];
    const rows = list.slice().sort(orderSortComparator(state));
    const arrow = function(key){
      if (state.key!==key) return '<span class="ord-arrow"></span>';
      return '<span class="ord-arrow on">'+(state.dir==='asc'?'\u25B2':'\u25BC')+'</span>';
    };
    let prevLabel = null;
    const bodyHtml = rows.map(function(o){
      const isResulted = o.status==='resulted';
      const statusClass = isResulted ? (o.critical?'critical':'resulted') : 'pending';
      const pulseDot = isResulted ? '' : '<span class="pulse-dot"></span>';
      const flag = (o.critical && o.category!=='medication') ? '<span class="ord-flag">Critical</span>'
        : (o.critical ? '<span class="ord-flag">Allergy</span>' : '');
      const seriesCls = (state.key==='label' && o.label===prevLabel) ? ' repeat' : '';
      prevLabel = o.label;
      const timeSub = o.historical ? '' : '<span class="ord-time">'+fmtTimeOnly(o.orderedAt)+'</span>';
      const detail = (o.expanded && isResulted)
        ? '<tr class="ord-detail"><td colspan="4">'+orderResultBodyHtml(o)+'</td></tr>'
        : '';
      const action = isResulted
        ? '<span class="ord-toggle">'+(o.expanded?'Hide':'View')+'</span>'
        : '';
      return '<tr class="ord-row'+seriesCls+(o.expanded&&isResulted?' open':'')+(isResulted?'':' is-pending')+'" '+
          'data-oid="'+o.id+'"'+(isResulted?' tabindex="0" role="button" aria-expanded="'+(o.expanded?'true':'false')+'"':'')+
          ' aria-label="'+escapeHtml(o.label)+', '+fmtDate(o.orderedAt)+', '+orderStatusText(o)+'">'+
        '<td class="ord-item"><span class="ord-cat">'+orderCategoryLabel(o)+'</span>'+escapeHtml(o.label)+flag+'</td>'+
        '<td class="ord-source">'+escapeHtml(o.orderedBy||'\u2014')+'</td>'+
        '<td class="ord-date">'+fmtDate(o.orderedAt)+timeSub+'</td>'+
        '<td class="ord-status-cell"><span class="order-status '+statusClass+'">'+pulseDot+orderStatusText(o)+'</span>'+action+'</td>'+
        '</tr>'+detail;
    }).join('');

    return '<div class="ord-wrap"><table class="ord-table" data-group="'+groupKey+'">'+
      '<colgroup>'+
        '<col class="col-item">'+
        '<col class="col-source">'+
        '<col class="col-date">'+
        '<col class="col-status">'+
      '</colgroup>'+
      '<thead><tr>'+
        '<th class="ord-sort" data-sortkey="label" data-group="'+groupKey+'" scope="col">Item'+arrow('label')+'</th>'+
        '<th class="ord-sort" data-sortkey="source" data-group="'+groupKey+'" scope="col">Source'+arrow('source')+'</th>'+
        '<th class="ord-sort" data-sortkey="date" data-group="'+groupKey+'" scope="col">Date'+arrow('date')+'</th>'+
        '<th class="ord-sort ord-status-head" data-sortkey="status" data-group="'+groupKey+'" scope="col">Status'+arrow('status')+'</th>'+
      '</tr></thead><tbody>'+bodyHtml+'</tbody></table></div>';
  }

  /* Category labels in the order they appear as headings */
  const ORDER_CATEGORIES = [
    { cat:'lab',       label:'Labs'        },
    { cat:'imaging',   label:'Imaging'     },
    { cat:'procedure', label:'Procedures'  },
    { cat:'medication',label:'Medications' }
  ];

  function renderOrderHistory(p){
    const subHistory = document.getElementById('subHistory');
    if (!subHistory) return;
    const all = (STATE.orders[p.id]||[]).slice();
    if (!all.length){ subHistory.innerHTML = '<div class="empty-state">No orders placed yet for this patient.</div>'; return; }
    const current = all.filter(function(o){ return !o.historical; });
    const prior   = all.filter(function(o){ return  o.historical; });

    function sectionHtml(pool, groupKeyPrefix){
      return ORDER_CATEGORIES.map(function(oc){
        const items = pool.filter(function(o){ return o.category===oc.cat; });
        if (!items.length) return '';
        const key = groupKeyPrefix+'_'+oc.cat;
        if (!ORDER_SORT[key]) ORDER_SORT[key] = {
          key: (groupKeyPrefix==='prior') ? 'label' : 'date',
          dir: (groupKeyPrefix==='prior') ? 'asc'   : 'desc'
        };
        return '<div class="history-group">'+
          '<h4 class="history-group-head">'+oc.label+'</h4>'+
          ordersTableHtml(items, key)+
          '</div>';
      }).join('');
    }

    const currentHtml = sectionHtml(current,'current');
    const priorHtml   = sectionHtml(prior,  'prior');

    subHistory.innerHTML =
      '<div class="hist-era">'+
        '<h3 class="hist-era-head">This Encounter</h3>'+
        (currentHtml || '<div class="empty-state">No orders placed yet this encounter.</div>')+
      '</div>'+
      (prior.length
        ? '<div class="hist-era">'+
            '<h3 class="hist-era-head prior-era">Prior &amp; Outside Records</h3>'+
            priorHtml+
          '</div>'
        : '');

    Array.prototype.forEach.call(subHistory.querySelectorAll('.ord-row:not(.is-pending)'), function(row){
      row.addEventListener('click', function(){
        const oid = row.getAttribute('data-oid');
        const order = (STATE.orders[p.id]||[]).find(function(o){ return o.id===oid; });
        if (order){
          order.expanded = !order.expanded;
          if (order.expanded && order.category==='lab' && !order.historical){
            saveStoredState();
            renderPatientList();
          }
          renderOrderHistory(p);
        }
      });
      row.addEventListener('keydown', function(e){
        if (e.key==='Enter' || e.key===' '){ e.preventDefault(); row.click(); }
      });
    });
    Array.prototype.forEach.call(subHistory.querySelectorAll('.ord-sort'), function(th){
      th.addEventListener('click', function(){
        const key = th.getAttribute('data-sortkey');
        const state = ORDER_SORT[th.getAttribute('data-group')];
        if (state.key===key){ state.dir = (state.dir==='asc') ? 'desc' : 'asc'; }
        else { state.key = key; state.dir = (key==='date') ? 'desc' : 'asc'; }
        renderOrderHistory(p);
      });
    });
  }

  /* ---------------------------------------------------------------
     RENDER: Medications tab — active drug orders + diet orders
  --------------------------------------------------------------- */
  function renderMedicationsPanel(p){
    const orders = (STATE.orders[p.id]||[]).filter(function(o){
      return (o.category==='medication' || o.category==='diet' || o.category==='procedure') && o.status==='resulted';
    });

    // Separate active diet orders (show only the most-recent one as current)
    const dietOrders = orders.filter(function(o){ return o.category==='diet'; })
      .sort(function(a,b){ return b.orderedAt-a.orderedAt; });
    const medOrders = orders.filter(function(o){ return o.category==='medication'; })
      .sort(function(a,b){ return a.label.localeCompare(b.label); });
    // Monitoring orders — all active (procedure category + Monitoring subcategory)
    const monitorOrders = orders.filter(function(o){
      return o.category==='procedure' && PROCEDURES[o.itemId] && PROCEDURES[o.itemId].category==='Monitoring';
    }).sort(function(a,b){ return b.orderedAt-a.orderedAt; });

    const currentDiet = dietOrders[0] || null;
    const dietHtml = currentDiet
      ? '<div class="card"><h3>Current Diet Order</h3>'+
          '<div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap;">'+
            '<span class="diet-chip">'+escapeHtml(currentDiet.label)+'</span>'+
            '<span style="font-size:11.5px;color:var(--ink-faint);">ordered '+fmtDateTime(currentDiet.orderedAt)+(currentDiet.historical?' · Prior record':'')+'</span>'+
          '</div>'+
          (dietOrders.length>1 ? '<p style="font-size:11.5px;color:var(--ink-faint);margin:8px 0 0;">'+
            (dietOrders.length-1)+' prior diet order'+(dietOrders.length>2?'s':'')+' superseded.</p>' : '')+
        '</div>'
      : '<div class="card"><div class="empty-state">No diet order on file. Place one from Orders &amp; Results → Place Orders → Diet &amp; Nutrition.</div></div>';

    const monitorHtml = monitorOrders.length
      ? '<div class="card"><h3>Active Monitoring Orders</h3>'+
          monitorOrders.map(function(o){
            const proc = PROCEDURES[o.itemId];
            return '<div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:6px;">'+
              '<span class="monitor-chip">&#9679; '+escapeHtml(proc ? proc.label : o.label)+'</span>'+
              '<span style="font-size:11.5px;color:var(--ink-faint);">ordered '+fmtDateTime(o.orderedAt)+'</span>'+
            '</div>';
          }).join('')+
        '</div>'
      : '';

    const medRowsHtml = medOrders.length
      ? '<div class="ord-wrap"><table class="med-mar-table"><thead><tr>'+
          '<th>Medication</th><th>Class</th><th>Ordered</th><th>PRN</th>'+
        '</tr></thead><tbody>'+
        medOrders.map(function(o){
          const m = MEDICATIONS[o.itemId];
          const cls = m ? m.class : (o.medData ? 'Custom order' : '—');
          const prn = (m && m.prn) || (o.medData && o.medData.prn);
          return '<tr>'+
            '<td><span class="ord-item">'+escapeHtml(o.label)+'</span>'+(o.critical?'<span class="ord-flag">Allergy alert</span>':'')+'</td>'+
            '<td><span class="med-class-tag">'+escapeHtml(cls)+'</span></td>'+
            '<td style="white-space:nowrap;font-size:12px;color:var(--ink-faint);">'+fmtDate(o.orderedAt)+'</td>'+
            '<td style="font-size:12px;">'+(prn?'PRN':'Scheduled')+'</td>'+
          '</tr>';
        }).join('')+
        '</tbody></table></div>'
      : '<div class="empty-state">No medication orders on file yet. Place orders from Orders &amp; Results → Place Orders → Medications.</div>';

    panelMedications.innerHTML =
      dietHtml+
      monitorHtml+
      '<div class="card"><h3>Active Medication Orders</h3>'+medRowsHtml+'</div>';
  }

  /* ---------------------------------------------------------------
     RENDER: Vitals tab — trend table + entry form
  --------------------------------------------------------------- */
  function parseVitalNum(s){ var n=parseFloat(String(s).replace(/[^\d.]/,'')); return isNaN(n)?null:n; }

  function vsFlag(param, val){
    // Returns '' | 'low' | 'high' for simple range checks
    var n = parseVitalNum(val);
    if (n===null) return '';
    if (param==='temp')  return n<97.0?'low':(n>99.5?'high':'');
    if (param==='hr')    return n<60?'low':(n>100?'high':'');
    if (param==='rr')    return n<12?'low':(n>20?'high':'');
    if (param==='spo2')  return n<95?'low':'';
    if (param==='pain')  return n>6?'high':'';
    if (param==='bp'){
      var parts=String(val).split('/');
      var sys=parseFloat(parts[0]),dia=parseFloat(parts[1]||'0');
      if (!isNaN(sys) && (sys<90||sys>160)) return sys<90?'low':'high';
      if (!isNaN(dia) && (dia<60||dia>100)) return dia<60?'low':'high';
    }
    return '';
  }

  function renderVitalsPanel(p){
    if (!STATE.vitals[p.id]) STATE.vitals[p.id] = seedAdmissionVitals(p);
    var records = STATE.vitals[p.id].slice().sort(function(a,b){ return b.timestamp-a.timestamp; });

    var PARAMS = [
      {key:'temp', label:'Temp (°F)'},
      {key:'hr',   label:'HR (bpm)'},
      {key:'bp',   label:'BP (mmHg)'},
      {key:'rr',   label:'RR (/min)'},
      {key:'spo2', label:'SpO2 (%)'},
      {key:'pain', label:'Pain (/10)'}
    ];

    var headCols = records.map(function(r){
      return '<th>'+(r.historical?'<span style="color:var(--ink-faint);font-size:9.5px;">PRIOR</span><br>':'')+
        escapeHtml(fmtDate(r.timestamp))+'<br><span style="font-size:9.5px;font-weight:400;">'+fmtTimeOnly(r.timestamp)+'</span></th>';
    }).join('');

    var bodyRows = PARAMS.map(function(param){
      var cells = records.map(function(r){
        var v = r[param.key]||'—';
        var flag = vsFlag(param.key, v);
        return '<td class="'+(flag?'vs-abnormal':'')+'">'+(flag==='low'?'▼ ':flag==='high'?'▲ ':'')+escapeHtml(String(v))+'</td>';
      }).join('');
      return '<tr><td class="vs-param">'+escapeHtml(param.label)+'</td>'+cells+'</tr>';
    }).join('');

    var noteRow = '<tr><td class="vs-param" style="color:var(--ink-faint);font-weight:400;">Note</td>'+
      records.map(function(r){ return '<td style="font-size:11px;color:var(--ink-faint);">'+escapeHtml(r.note||'')+'</td>'; }).join('')+'</tr>';

    var tableHtml = records.length
      ? '<div class="trend-wrap"><table class="vs-trend-table"><thead><tr><th class="vs-param">Parameter</th>'+headCols+'</tr></thead><tbody>'+bodyRows+noteRow+'</tbody></table></div>'
      : '<div class="empty-state">No vitals recorded yet.</div>';

    panelVitals.innerHTML =
      '<div class="card"><h3>Vital Signs Trend</h3>'+
        '<p style="font-size:12px;color:var(--ink-dim);margin-top:0;">Newest on the left. ▲ = above normal range · ▼ = below normal range. Historical (prior admission) entries are labeled <em>PRIOR</em>.</p>'+
        tableHtml+
      '</div>'+
      '<div class="card"><h3>Add Vital Signs Entry</h3>'+
        '<p style="font-size:12px;color:var(--ink-dim);margin-top:0;">Enter current or historical vitals. Historical entries are labeled as prior-admission records in the trend table above.</p>'+
        '<div class="field-row" style="grid-template-columns:200px 1fr 80px;align-items:end;">'+
          '<div class="field" style="margin:0;"><label>Date &amp; Time</label><input type="datetime-local" id="vsDateTime"></div>'+
          '<div class="field" style="margin:0;"><label>Note / context (optional)</label><input type="text" id="vsNote" placeholder="e.g., post-op check, transfer vitals"></div>'+
          '<div class="field" style="margin:0;"><label style="font-size:11px;">Historical?</label>'+
            '<div style="display:flex;align-items:center;gap:5px;padding:7px 0;"><input type="checkbox" id="vsHistorical"><label for="vsHistorical" style="margin:0;font-size:12px;">Prior admit</label></div></div>'+
        '</div>'+
        '<div class="vs-entry-grid" style="margin-top:10px;">'+
          '<div class="hist-val"><label>Temp (°F)<span class="hist-val-unit">ref 97–99.5</span></label><input type="text" id="vsTemp" placeholder="98.6"></div>'+
          '<div class="hist-val"><label>HR (bpm)<span class="hist-val-unit">ref 60–100</span></label><input type="text" id="vsHr" placeholder="80"></div>'+
          '<div class="hist-val"><label>BP (mmHg)<span class="hist-val-unit">ref 90–160/60–100</span></label><input type="text" id="vsBp" placeholder="120/80"></div>'+
          '<div class="hist-val"><label>RR (/min)<span class="hist-val-unit">ref 12–20</span></label><input type="text" id="vsRr" placeholder="16"></div>'+
          '<div class="hist-val"><label>SpO2 (%)<span class="hist-val-unit">ref ≥95</span></label><input type="text" id="vsSpo2" placeholder="98"></div>'+
          '<div class="hist-val"><label>Pain (/10)<span class="hist-val-unit">0–10</span></label><input type="text" id="vsPain" placeholder="0"></div>'+
        '</div>'+
        '<div style="display:flex;justify-content:flex-end;gap:8px;margin-top:12px;">'+
          '<button class="btn-secondary" id="vsClearBtn" type="button">Clear</button>'+
          '<button class="btn-primary" id="vsSaveBtn" type="button">Save Entry</button>'+
        '</div>'+
        '<div id="vsError" style="color:var(--red);font-size:12px;margin-top:6px;display:none;"></div>'+
      '</div>';

    // Pre-fill datetime to now
    var nowLocal = new Date(Date.now()-new Date().getTimezoneOffset()*60000).toISOString().slice(0,16);
    document.getElementById('vsDateTime').value = nowLocal;

    document.getElementById('vsClearBtn').addEventListener('click', function(){
      ['vsTemp','vsHr','vsBp','vsRr','vsSpo2','vsPain','vsNote'].forEach(function(id){ document.getElementById(id).value=''; });
      document.getElementById('vsHistorical').checked = false;
      document.getElementById('vsDateTime').value = nowLocal;
      document.getElementById('vsError').style.display='none';
    });
    document.getElementById('vsSaveBtn').addEventListener('click', function(){
      var dtVal = document.getElementById('vsDateTime').value;
      var errEl = document.getElementById('vsError');
      if (!dtVal){ errEl.textContent='Please enter a date and time.'; errEl.style.display='block'; return; }
      var ts = new Date(dtVal).getTime();
      if (isNaN(ts)){ errEl.textContent='Invalid date/time.'; errEl.style.display='block'; return; }
      errEl.style.display='none';
      var entry = {
        id: uid('vs'),
        timestamp: ts,
        temp: document.getElementById('vsTemp').value.trim() || '—',
        hr:   document.getElementById('vsHr').value.trim()   || '—',
        bp:   document.getElementById('vsBp').value.trim()   || '—',
        rr:   document.getElementById('vsRr').value.trim()   || '—',
        spo2: document.getElementById('vsSpo2').value.trim() || '—',
        pain: document.getElementById('vsPain').value.trim() || '—',
        note: document.getElementById('vsNote').value.trim(),
        historical: document.getElementById('vsHistorical').checked
      };
      if (!STATE.vitals[p.id]) STATE.vitals[p.id]=[];
      STATE.vitals[p.id].push(entry);
      saveStoredState();
      renderVitalsPanel(p);
    });

    // Wire delete buttons (added after re-render via event delegation on the table)
    panelVitals.addEventListener('click', function(e){
      var btn = e.target.closest('[data-vs-del]');
      if (!btn) return;
      var vsId = btn.getAttribute('data-vs-del');
      if (!window.confirm('Remove this vitals entry?')) return;
      STATE.vitals[p.id] = (STATE.vitals[p.id]||[]).filter(function(r){ return r.id!==vsId; });
      saveStoredState();
      renderVitalsPanel(p);
    }, { once:true });
  }

  /* ---------------------------------------------------------------
     RENDER: I/O tab — intake and output tracking
  --------------------------------------------------------------- */
  var IO_TYPES = {
    intake: ['IV Fluids','Oral Intake','Tube Feeds','Blood Products','Medications (IV volume)','Other Intake'],
    output: ['Urine Output','Emesis','Stool','Nasogastric Drainage','Drain Output','Insensible Losses (estimated)','Blood Loss','Other Output']
  };

  function renderIOPanel(p){
    if (!STATE.io[p.id]) STATE.io[p.id]=[];
    var records = STATE.io[p.id].slice().sort(function(a,b){ return b.timestamp-a.timestamp; });

    // 24h totals
    var cutoff24 = Date.now()-24*60*60*1000;
    var total24I=0, total24O=0;
    records.forEach(function(r){
      if (r.timestamp>=cutoff24){
        if (r.category==='intake') total24I+=Number(r.amount)||0;
        else total24O+=Number(r.amount)||0;
      }
    });
    var balance24=total24I-total24O;

    // All-time totals
    var totalI=0, totalO=0;
    records.forEach(function(r){
      if (r.category==='intake') totalI+=Number(r.amount)||0;
      else totalO+=Number(r.amount)||0;
    });

    var detailRows = records.map(function(r){
      return '<tr>'+
        '<td style="white-space:nowrap;font-size:12px;">'+fmtDateTime(r.timestamp)+'</td>'+
        '<td class="'+(r.category==='intake'?'io-cat-intake':'io-cat-output')+'">'+escapeHtml(r.category==='intake'?'Intake':'Output')+'</td>'+
        '<td>'+escapeHtml(r.type||'')+'</td>'+
        '<td style="text-align:right;font-family:var(--font-data);font-weight:700;">'+Number(r.amount).toLocaleString()+' mL</td>'+
        '<td style="font-size:11.5px;color:var(--ink-faint);">'+escapeHtml(r.note||'')+'</td>'+
        '<td><button class="or-del" data-io-del="'+r.id+'" type="button">Remove</button></td>'+
      '</tr>';
    }).join('');

    var intakeTypeOpts = IO_TYPES.intake.map(function(t){ return '<option>'+escapeHtml(t)+'</option>'; }).join('');
    var outputTypeOpts = IO_TYPES.output.map(function(t){ return '<option>'+escapeHtml(t)+'</option>'; }).join('');

    panelIO.innerHTML =
      '<div class="card"><h3>24-Hour Summary</h3>'+
        '<div class="io-summary-grid">'+
          '<div class="io-total-box intake"><div class="io-total-label">Total Intake (24h)</div><div class="io-total-val">'+total24I.toLocaleString()+' <span style="font-size:14px;">mL</span></div></div>'+
          '<div class="io-total-box output"><div class="io-total-label">Total Output (24h)</div><div class="io-total-val">'+total24O.toLocaleString()+' <span style="font-size:14px;">mL</span></div></div>'+
        '</div>'+
        '<div class="io-total-box balance" style="margin-bottom:0;text-align:center;padding:10px 16px;">'+
          '<div class="io-total-label">24h Net Balance</div>'+
          '<div class="io-total-val" style="color:'+(balance24>=0?'var(--teal-dark)':'var(--red)')+';">'+(balance24>=0?'+':'')+balance24.toLocaleString()+' <span style="font-size:14px;">mL</span></div>'+
        '</div>'+
      '</div>'+
      '<div class="card"><h3>Add Entry</h3>'+
        '<div class="io-entry-grid">'+
          '<div class="field" style="margin:0;"><label>Date &amp; Time</label><input type="datetime-local" id="ioDateTime"></div>'+
          '<div class="field" style="margin:0;"><label>Category</label>'+
            '<select id="ioCategory">'+
              '<option value="intake">Intake</option>'+
              '<option value="output">Output</option>'+
            '</select></div>'+
          '<div class="field" style="margin:0;"><label>Type</label>'+
            '<select id="ioType">'+intakeTypeOpts+'</select></div>'+
          '<div class="field" style="margin:0;"><label>Amount (mL)</label><input type="number" id="ioAmount" min="0" placeholder="0"></div>'+
        '</div>'+
        '<div class="field" style="margin-top:8px;"><label>Note (optional)</label><input type="text" id="ioNote" placeholder="e.g., infusing, emesis x1 after meals"></div>'+
        '<div style="display:flex;justify-content:flex-end;gap:8px;margin-top:10px;">'+
          '<button class="btn-primary" id="ioSaveBtn" type="button">Save Entry</button>'+
        '</div>'+
        '<div id="ioError" style="color:var(--red);font-size:12px;margin-top:6px;display:none;"></div>'+
      '</div>'+
      (records.length ?
        '<div class="card"><h3>All Entries <span style="font-size:12px;font-weight:400;color:var(--ink-faint);">Cumulative: Intake '+totalI.toLocaleString()+' mL &nbsp;·&nbsp; Output '+totalO.toLocaleString()+' mL &nbsp;·&nbsp; Net '+(totalI-totalO>=0?'+':'')+(totalI-totalO).toLocaleString()+' mL</span></h3>'+
          '<div class="ord-wrap"><table class="io-detail-table"><thead><tr>'+
            '<th>Time</th><th>Category</th><th>Type</th><th style="text-align:right;">Amount</th><th>Note</th><th></th>'+
          '</tr></thead><tbody>'+detailRows+'</tbody></table></div>'+
        '</div>' : '')+
      '<div class="card" style="background:var(--amber-pale);border-color:#f0dcb0;">'+
        '<h3 style="color:#6b4a0a;margin-top:0;">Facilitator: Pre-set I&amp;O Values</h3>'+
        '<p style="font-size:12px;color:#6b4a0a;margin-top:0;">Use the entry form above to enter predetermined I&amp;O for educational scenarios (e.g., oliguric patient with 200 mL urine output over 8 hours, or fluid-overloaded patient with 4 L intake). Entries persist across sessions.</p>'+
      '</div>';

    // Pre-fill datetime
    var nowLocal = new Date(Date.now()-new Date().getTimezoneOffset()*60000).toISOString().slice(0,16);
    document.getElementById('ioDateTime').value = nowLocal;

    // Update type dropdown when category changes
    var catSel = document.getElementById('ioCategory');
    var typeSel = document.getElementById('ioType');
    catSel.addEventListener('change', function(){
      var opts = IO_TYPES[catSel.value].map(function(t){ return '<option>'+escapeHtml(t)+'</option>'; }).join('');
      typeSel.innerHTML = opts;
    });

    document.getElementById('ioSaveBtn').addEventListener('click', function(){
      var errEl = document.getElementById('ioError');
      var dtVal = document.getElementById('ioDateTime').value;
      var amt   = document.getElementById('ioAmount').value;
      if (!dtVal){ errEl.textContent='Please enter a date and time.'; errEl.style.display='block'; return; }
      var ts = new Date(dtVal).getTime();
      if (isNaN(ts)){ errEl.textContent='Invalid date/time.'; errEl.style.display='block'; return; }
      if (!amt||isNaN(Number(amt))||Number(amt)<0){ errEl.textContent='Please enter a valid amount (mL).'; errEl.style.display='block'; return; }
      errEl.style.display='none';
      STATE.io[p.id].push({
        id: uid('io'),
        timestamp: ts,
        category: catSel.value,
        type: typeSel.value,
        amount: Number(amt),
        note: document.getElementById('ioNote').value.trim()
      });
      saveStoredState();
      renderIOPanel(p);
    });

    panelIO.addEventListener('click', function(e){
      var btn = e.target.closest('[data-io-del]');
      if (!btn) return;
      var ioId = btn.getAttribute('data-io-del');
      if (!window.confirm('Remove this I/O entry?')) return;
      STATE.io[p.id] = (STATE.io[p.id]||[]).filter(function(r){ return r.id!==ioId; });
      saveStoredState();
      renderIOPanel(p);
    }, { once:true });
  }

  /* ---------------------------------------------------------------
     RENDER: Facilitator Panel — pre-determine lab results for a
     progressively unfolding case. Facilitators define one or more
     "stages" per patient (Baseline plus any additional stages), enter
     the intended value for whichever labs matter for that stage, and
     mark a stage "active" to reveal it the next time a student orders
     that test. Already-resulted orders are never changed retroactively.
     Fields left blank fall back to the patient's built-in baseline
     value, so nothing has to be re-entered for tests that don't change.
  --------------------------------------------------------------- */
  function ensureLabOverrideEntry(patientId){
    if (!STATE.labOverrides[patientId]){
      STATE.labOverrides[patientId] = {
        activeStageId: 'stage_baseline',
        stages: [ { id:'stage_baseline', label:'Baseline / Admission', profile:{}, textProfile:{} } ]
      };
    }
    return STATE.labOverrides[patientId];
  }

  function getUniqueLabComponentsGrouped(){
    const seen = {};
    const groups = {};
    const order = [];
    Object.keys(LAB_PANELS).forEach(function(panelId){
      const panel = LAB_PANELS[panelId];
      if (panel.kind!=='numeric') return;
      panel.components.forEach(function(comp){
        if (seen[comp.id]) return;
        seen[comp.id] = true;
        if (!groups[panel.category]){ groups[panel.category]=[]; order.push(panel.category); }
        groups[panel.category].push(comp);
      });
    });
    return order.map(function(cat){ return { category:cat, items:groups[cat] }; });
  }

  function getTextLabPanels(){
    return Object.keys(LAB_PANELS).filter(function(id){ return LAB_PANELS[id].kind==='text'; })
      .map(function(id){ return { id:id, label: LAB_PANELS[id].label }; });
  }

  function renderLabOverrideFormHtml(stage, sex){
    const groups = getUniqueLabComponentsGrouped();
    let html = groups.map(function(g){
      return '<details class="order-group" open><summary>'+escapeHtml(g.category)+'</summary>'+
        '<div class="labov-grid">'+
        g.items.map(function(comp){
          const val = (stage.profile && stage.profile[comp.id]!==undefined) ? stage.profile[comp.id] : '';
          return '<div class="labov-field"><label>'+escapeHtml(comp.label)+' <span class="labov-unit">('+escapeHtml(comp.unit||'unitless')+', ref '+labRefText(comp, sex)+')</span></label>'+
            '<input type="text" data-comp="'+comp.id+'" value="'+escapeHtml(String(val))+'" placeholder="default '+labDefFor(comp, sex)+'"></div>';
        }).join('')+
        '</div></details>';
    }).join('');
    html += '<details class="order-group" open><summary>Text-Based Results</summary><div class="labov-grid" style="grid-template-columns:1fr;">'+
      getTextLabPanels().map(function(t){
        const val = (stage.textProfile && stage.textProfile[t.id]!==undefined) ? stage.textProfile[t.id] : '';
        return '<div class="labov-field"><label>'+escapeHtml(t.label)+'</label><textarea data-textpanel="'+t.id+'" rows="2" placeholder="leave blank to use this patient\u2019s default">'+escapeHtml(val)+'</textarea></div>';
      }).join('')+
      '</div></details>';
    return html;
  }


  /* ---------------------------------------------------------------
     RENDER: Imaging tab — every imaging study on the chart (current
     encounter and outside records), newest first, with thumbnails.
  --------------------------------------------------------------- */
  function renderImagingPanel(p){
    const list = (STATE.orders[p.id]||[]).filter(function(o){ return o.category==='imaging'; })
      .slice().sort(function(a,b){ return (b.resultAt||b.orderedAt)-(a.resultAt||a.orderedAt); });
    if (!list.length){
      panelImaging.innerHTML = '<div class="card"><h3>Imaging Studies</h3><div class="empty-state">No imaging on file. Order a study from Orders &amp; Results; it will appear here when it results.</div></div>';
      return;
    }
    const rows = list.map(function(o){
      const resulted = o.status==='resulted' && o.result;
      const refs = (resulted && o.result.images) || [];
      const status = resulted
        ? '<span class="order-status resulted">'+(o.historical?'Outside':'Resulted')+'</span>'
        : '<span class="order-status pending"><span class="pulse-dot"></span>Pending</span>';
      const imgs = !resulted ? '<span class="img-study-note">Images will appear when the study results.</span>'
        : (refs.length ? imageThumbsHtml(o, p) : '<span class="img-study-note">Report only — no images on file.</span>');
      const btn = resulted
        ? '<button type="button" class="btn-secondary img-study-open" data-pacs-order="'+o.id+'" data-pacs-idx="0">'+(refs.length?'Open viewer':'View report')+'</button>'
        : '';
      return '<div class="img-study">'+
        '<div class="img-study-meta">'+
          '<div class="img-study-label">'+escapeHtml(o.label)+'</div>'+
          '<div class="img-study-sub">'+fmtDateTime(resulted ? o.resultAt : o.orderedAt)+'</div>'+
          '<div class="img-study-sub">'+escapeHtml(o.orderedBy||'—')+'</div>'+
          '<div class="img-study-status">'+status+'</div>'+
        '</div>'+
        '<div class="img-study-images">'+imgs+'</div>'+
        '<div class="img-study-act">'+btn+'</div>'+
      '</div>';
    }).join('');
    panelImaging.innerHTML = '<div class="card"><h3>Imaging Studies ('+list.length+')</h3>'+
      '<p class="img-study-hint">Click any image to open it in the viewer (zoom with the mouse wheel, drag to pan, arrow keys to page through a series; CT/MRI stacks scroll with the mouse wheel).</p>'+
      rows+'</div>';
  }

  /* ---------------------------------------------------------------
     Facilitator Panel — per-stage imaging. Chosen images, an optional
     EKG pattern, and optional report text apply the next time a student
     orders that study while this stage is active.
  --------------------------------------------------------------- */
  let facImgShowAll = false;

  function facImgTileHtml(id, item, checked, typeId){
    const tags = (item.tags||[]);
    const matches = tags.indexOf(typeId)>=0 || tags.indexOf('local')>=0;
    return '<label class="facimg-tile'+(matches?'':' facimg-other')+(checked?' checked':'')+'">'+
      '<input type="checkbox" data-img-id="'+escapeHtml(id)+'"'+(checked?' checked':'')+'>'+
      '<span class="facimg-frame">'+(item.src ? '<img class="facimg-img" src="'+escapeHtml(item.src)+'" alt="" loading="lazy">' : '<span class="img-missing">No file</span>')+'</span>'+
      '<span class="facimg-cap"><b>'+escapeHtml(id)+'</b>'+escapeHtml(item.label||'')+(tags.length?'<i>'+escapeHtml(tags.join(', '))+'</i>':'')+'</span>'+
    '</label>';
  }

  function ekgPatternOptionsHtml(selected){
    const E = ekgEngine();
    if (!E) return '<option value="">(EKG generator not loaded)</option>';
    const pats = E.patterns();
    return '<option value="">Use this patient’s default tracing</option>'+
      E.groups().map(function(g){
        return '<optgroup label="'+escapeHtml(g)+'">'+pats.filter(function(x){ return x.group===g; }).map(function(x){
          return '<option value="'+x.id+'"'+(x.id===selected?' selected':'')+'>'+escapeHtml(x.name)+' ('+x.rate[0]+'–'+x.rate[1]+'/min)</option>';
        }).join('')+'</optgroup>';
      }).join('');
  }

  function renderImagingStageCardHtml(p, stage){
    const si = stage.imaging || {};
    const libIds = Object.keys(IMG_LIB).concat(Object.keys(LOCAL_IMAGES));
    const blocks = Object.keys(IMAGING_TYPES).map(function(typeId){
      const t = IMAGING_TYPES[typeId], cur = si[typeId] || {};
      const chosen = cur.images || [];
      // Chosen images first (in their saved order), then the rest of the library.
      const order = chosen.filter(function(id){ return libIds.indexOf(id)<0; }).concat(libIds);
      const sorted = chosen.filter(function(id){ return order.indexOf(id)>=0; })
        .concat(order.filter(function(id){ return chosen.indexOf(id)<0; }));
      const tiles = sorted.map(function(id){
        const item = imgLookup(id) || { src:null, label:'(missing from library)', tags:[typeId] };
        return facImgTileHtml(id, item, chosen.indexOf(id)>=0, typeId);
      }).join('');
      const tagged = sorted.filter(function(id){ const it=imgLookup(id); return chosen.indexOf(id)>=0 || (it && ((it.tags||[]).indexOf(typeId)>=0 || (it.tags||[]).indexOf('local')>=0)); }).length;
      const summary = [];
      if (chosen.length) summary.push(chosen.length+' image'+(chosen.length>1?'s':''));
      if (cur.tracing && cur.tracing.pattern) summary.push(ekgEngine() ? ekgEngine().name(cur.tracing.pattern) : cur.tracing.pattern);
      if (cur.findings || cur.impression) summary.push('custom report');
      const ekgRow = typeId==='ekg'
        ? '<div class="field-row"><div class="field"><label>Generated tracing</label><select data-ekg-pattern>'+ekgPatternOptionsHtml(cur.tracing && cur.tracing.pattern)+'</select></div>'+
          '<div class="field"><label>Rate (/min, blank = admission HR)</label><input type="number" min="20" max="250" data-ekg-rate value="'+escapeHtml(String((cur.tracing && cur.tracing.rate) || ''))+'"></div></div>'+
          '<p class="facimg-help">Pick a pattern to change the tracing for this stage. Leave the report fields blank to get a matching computer read. Checking a library image below replaces the generated tracing with that image.</p>'
        : '';
      return '<details class="order-group facimg-block" data-img-type="'+typeId+'"'+(summary.length?' open':'')+'>'+
        '<summary>'+escapeHtml(t.label)+(summary.length?' <span class="chip attn">'+escapeHtml(summary.join(' · '))+'</span>':'')+'</summary>'+
        '<div class="facimg-body">'+ekgRow+
          '<div class="facimg-grid">'+(tiles || '')+'</div>'+
          (tagged ? '' : '<p class="facimg-empty">No library images tagged “'+typeId+'” yet. Add them in imaging-library.js, tick “Show every library image”, or load one from this computer.</p>')+
          '<div class="field-row">'+
            '<div class="field"><label>Findings (optional)</label><textarea rows="3" data-img-findings placeholder="blank = this patient’s default report">'+escapeHtml(cur.findings||'')+'</textarea></div>'+
            '<div class="field"><label>Impression (optional)</label><textarea rows="3" data-img-impression placeholder="blank = this patient’s default report">'+escapeHtml(cur.impression||'')+'</textarea></div>'+
          '</div>'+
        '</div></details>';
    }).join('');
    return '<div class="card'+(facImgShowAll?' facimg-showall':'')+'" id="facImagingCard"><h3>Imaging — '+escapeHtml(stage.label)+'</h3>'+
      '<p style="font-size:12px;color:var(--ink-dim);margin-top:0;">Choose the images (and, optionally, the report) a student receives when they order each study while this stage is active. Patient ID for <code>imaging-library.js</code>: <b>'+escapeHtml(p.id)+'</b>. Library images: '+Object.keys(IMG_LIB).length+'.</p>'+
      '<div class="facimg-toolbar">'+
        '<label class="facimg-toggle"><input type="checkbox" id="facImgShowAll"'+(facImgShowAll?' checked':'')+'> Show every library image under each study</label>'+
        '<label class="btn-secondary facimg-load">Load image from this computer…<input type="file" accept="image/*" id="facImgLocal" multiple hidden></label>'+
        '<span class="facimg-help">Loaded images last until this browser tab is closed.</span>'+
      '</div>'+
      '<div class="order-groups">'+blocks+'</div>'+
      '<div class="order-submit-row"><button class="btn-primary" id="saveStageImagingBtn" type="button">Save Imaging for This Stage</button></div>'+
    '</div>';
  }

  function wireImagingStageCard(p){
    const card = document.getElementById('facImagingCard');
    if (!card) return;
    document.getElementById('facImgShowAll').addEventListener('change', function(){
      facImgShowAll = this.checked;
      card.classList.toggle('facimg-showall', facImgShowAll);
    });
    card.addEventListener('change', function(e){
      const cb = e.target;
      if (cb && cb.matches && cb.matches('input[data-img-id]')) cb.closest('.facimg-tile').classList.toggle('checked', cb.checked);
    });
    document.getElementById('facImgLocal').addEventListener('change', function(){
      const files = Array.prototype.slice.call(this.files||[]);
      files.forEach(function(f){
        if (!/^image\//.test(f.type)) return;
        const id = uid('local');
        let src = null;
        try{ src = URL.createObjectURL(f); }catch(err){ return; }
        LOCAL_IMAGES[id] = { src:src, label:f.name, tags:['local'], credit:'Loaded from this computer (session only)' };
        Array.prototype.forEach.call(card.querySelectorAll('.facimg-block'), function(block){
          const grid = block.querySelector('.facimg-grid');
          grid.insertAdjacentHTML('afterbegin', facImgTileHtml(id, LOCAL_IMAGES[id], false, block.getAttribute('data-img-type')));
          const empty = block.querySelector('.facimg-empty'); if (empty) empty.remove();
        });
      });
      this.value = '';
    });
    document.getElementById('saveStageImagingBtn').addEventListener('click', function(){
      const stage = STATE.labOverrides[p.id].stages.find(function(s){ return s.id===facilitatorEditingStageId; });
      const out = {};
      Array.prototype.forEach.call(card.querySelectorAll('.facimg-block'), function(block){
        const typeId = block.getAttribute('data-img-type');
        const entry = {};
        const ids = Array.prototype.filter.call(block.querySelectorAll('input[data-img-id]'), function(cb){ return cb.checked; })
          .map(function(cb){ return cb.getAttribute('data-img-id'); });
        if (ids.length) entry.images = ids;
        const pat = block.querySelector('[data-ekg-pattern]');
        if (pat && pat.value){
          entry.tracing = { pattern: pat.value };
          const rate = parseFloat(block.querySelector('[data-ekg-rate]').value);
          if (!isNaN(rate) && rate>0) entry.tracing.rate = rate;
        }
        const f = block.querySelector('[data-img-findings]').value.trim();
        const im = block.querySelector('[data-img-impression]').value.trim();
        if (f) entry.findings = f;
        if (im) entry.impression = im;
        if (Object.keys(entry).length) out[typeId] = entry;
      });
      stage.imaging = out;
      saveStoredState();
      renderFacilitatorPanel(p);
      const saved = document.getElementById('facImagingCard');
      if (saved && saved.scrollIntoView) saved.scrollIntoView({block:'start'});
    });
  }

  let facilitatorEditingStageId = null;

  function renderFacilitatorPanel(p){
    const entry = ensureLabOverrideEntry(p.id);
    if (!facilitatorEditingStageId || !entry.stages.some(function(s){ return s.id===facilitatorEditingStageId; })){
      facilitatorEditingStageId = entry.activeStageId;
    }
    const editingStage = entry.stages.find(function(s){ return s.id===facilitatorEditingStageId; });

    const chipsHtml = entry.stages.map(function(s){
      const isActive = s.id===entry.activeStageId;
      const isEditing = s.id===facilitatorEditingStageId;
      return '<button class="stage-chip'+(isEditing?' selected':'')+(isActive?' active-stage':'')+'" data-stage-id="'+s.id+'" type="button">'+
        escapeHtml(s.label)+(isActive?' <span class="stage-active-dot">\u25CF ACTIVE</span>':'')+
        (s.id!=='stage_baseline' ? '<span class="stage-del" data-del-stage="'+s.id+'" title="Delete stage">\u2715</span>' : '')+
        '</button>';
    }).join('');

    panelFacilitator.innerHTML =
      '<div class="disclaimer" style="background:var(--amber-pale);border-color:#f0dcb0;color:#6b4a0a;">'+
        '<b>Facilitator use only.</b> Configure the intended lab and imaging results for each stage of this unfolding case here, then mark a stage \u201cActive\u201d to reveal it the next time a student orders that test. Already-resulted orders are never changed retroactively. Students generally should not need this tab.'+
      '</div>'+
      '<div class="card"><h3>Case Stages</h3>'+
        '<div class="stage-strip">'+chipsHtml+'<button class="stage-chip stage-add" id="addStageBtn" type="button">+ Add Stage</button></div>'+
        '<div class="field" style="margin-top:12px;max-width:360px;"><label>Stage Name</label><input type="text" id="stageLabelInput" value="'+escapeHtml(editingStage.label)+'"></div>'+
        (editingStage.cue ? '<div class="field" style="max-width:640px;"><label>Facilitator cue (from the case file)</label>'+
          '<div style="font-size:12.5px;line-height:1.55;color:var(--ink);background:var(--panel-alt);border:1px solid var(--border);border-radius:7px;padding:8px 11px;">'+nl2br(editingStage.cue)+'</div></div>' : '')+
        '<div>'+(editingStage.id!==entry.activeStageId
          ? '<button class="btn-primary" id="setActiveStageBtn" type="button">Set as Active for Students</button>'
          : '<span class="chip ok">Currently active for students</span>')+
          (Array.isArray(p.caseStages) && p.caseStages.length
            ? ' <button class="btn-secondary" id="restoreSeedStagesBtn" type="button" style="margin-left:8px;">Restore stages from case file</button>' : '')+
        '</div>'+
      '</div>'+
      '<div class="card"><h3>Intended Values \u2014 '+escapeHtml(editingStage.label)+'</h3>'+
        '<p style="font-size:12px;color:var(--ink-dim);margin-top:0;">Leave a field blank to fall back to this patient\u2019s baseline/default value. Values here apply the next time a student orders that test while this stage is active \u2014 orders already placed and resulted are untouched.</p>'+
        '<div class="order-groups">'+renderLabOverrideFormHtml(editingStage, p.sex)+'</div>'+
        '<div class="order-submit-row"><button class="btn-primary" id="saveStageValuesBtn" type="button">Save Lab Values for This Stage</button></div>'+
      '</div>'+
      renderImagingStageCardHtml(p, editingStage);

    Array.prototype.forEach.call(panelFacilitator.querySelectorAll('.stage-chip[data-stage-id]'), function(btn){
      btn.addEventListener('click', function(e){
        if (e.target.closest('[data-del-stage]')) return;
        facilitatorEditingStageId = btn.getAttribute('data-stage-id');
        renderFacilitatorPanel(p);
      });
    });
    Array.prototype.forEach.call(panelFacilitator.querySelectorAll('[data-del-stage]'), function(delBtn){
      delBtn.addEventListener('click', function(e){
        e.stopPropagation();
        const sid = delBtn.getAttribute('data-del-stage');
        const ok = window.confirm('Delete this stage? This cannot be undone.');
        if (!ok) return;
        const entry2 = STATE.labOverrides[p.id];
        entry2.stages = entry2.stages.filter(function(s){ return s.id!==sid; });
        if (entry2.activeStageId===sid) entry2.activeStageId = entry2.stages[0].id;
        if (facilitatorEditingStageId===sid) facilitatorEditingStageId = entry2.activeStageId;
        saveStoredState();
        renderFacilitatorPanel(p);
      });
    });
    document.getElementById('addStageBtn').addEventListener('click', function(){
      const entry2 = STATE.labOverrides[p.id];
      const newStage = { id: uid('stage'), label: 'Stage '+(entry2.stages.length+1), profile:{}, textProfile:{} };
      entry2.stages.push(newStage);
      facilitatorEditingStageId = newStage.id;
      saveStoredState();
      renderFacilitatorPanel(p);
    });
    const restoreBtn = document.getElementById('restoreSeedStagesBtn');
    if (restoreBtn){
      restoreBtn.addEventListener('click', function(){
        const ok = window.confirm('Replace this patient’s stages with the ones defined in the case file? Any stages or values you added or changed here will be lost. Results already shown to students are not changed.');
        if (!ok) return;
        STATE.labOverrides[p.id] = buildSeededLabEntry(p, null);
        facilitatorEditingStageId = null;
        saveStoredState();
        renderFacilitatorPanel(p);
      });
    }
    const setActiveBtn = document.getElementById('setActiveStageBtn');
    if (setActiveBtn){
      setActiveBtn.addEventListener('click', function(){
        STATE.labOverrides[p.id].activeStageId = facilitatorEditingStageId;
        saveStoredState();
        renderFacilitatorPanel(p);
      });
    }
    document.getElementById('saveStageValuesBtn').addEventListener('click', function(){
      const stage = STATE.labOverrides[p.id].stages.find(function(s){ return s.id===facilitatorEditingStageId; });
      stage.label = document.getElementById('stageLabelInput').value.trim() || stage.label;
      const profile = {};
      Array.prototype.forEach.call(panelFacilitator.querySelectorAll('[data-comp]'), function(input){
        const v = input.value.trim();
        if (v!==''){
          const n = parseFloat(v);
          if (!isNaN(n)) profile[input.getAttribute('data-comp')] = n;
        }
      });
      const textProfile = {};
      Array.prototype.forEach.call(panelFacilitator.querySelectorAll('[data-textpanel]'), function(ta){
        const v = ta.value.trim();
        if (v!=='') textProfile[ta.getAttribute('data-textpanel')] = v;
      });
      stage.profile = profile;
      stage.textProfile = textProfile;
      saveStoredState();
      renderFacilitatorPanel(p);
    });
    wireImagingStageCard(p);
  }

  /* ---------------------------------------------------------------
     Top bar wiring: clock, about modal, reset-all
  --------------------------------------------------------------- */
  const clockReadoutEl = document.getElementById('clockReadout');
  function updateClock(){
    const now = new Date();
    let h = now.getHours();
    const m = String(now.getMinutes()).padStart(2,'0');
    const ap = h>=12?'PM':'AM';
    h = h%12; if (h===0) h=12;
    clockReadoutEl.textContent = h+':'+m+' '+ap;
  }
  updateClock();
  setInterval(updateClock, 15000);

  const aboutModal = document.getElementById('aboutModal');
  document.getElementById('aboutBtn').addEventListener('click', function(){ aboutModal.classList.add('open'); });
  document.getElementById('aboutModalClose').addEventListener('click', function(){ aboutModal.classList.remove('open'); });
  aboutModal.addEventListener('click', function(e){ if (e.target===aboutModal) aboutModal.classList.remove('open'); });

  document.getElementById('resetAllBtn').addEventListener('click', function(){
    const ok = window.confirm('Reset ALL course data? This deletes every note and order every student has entered for every patient in this browser, and restores all charts to their original seeded state. This cannot be undone.');
    if (!ok) return;
    resetAllData();
    if (viewChart.classList.contains('active') && STATE.currentPatientId){
      setActiveTab(STATE.currentTab);
    }
    renderPatientList();
  });

  /* ---------------------------------------------------------------
     INIT
  --------------------------------------------------------------- */
  document.addEventListener('click', function(){
    const openList = document.querySelector('.newnote-list.open');
    if (openList) openList.classList.remove('open');
  });

  /* Bootstrap: runs once at the end of this file, when every function and
     the built-in patient roster above are defined. */
  function startApp(){
    wirePacsViewer();
    initState();
    renderPatientList();
    setInterval(tickOrders, 1000);
  }

  PATIENTS = PATIENTS_FALLBACK;
  startApp();

})();