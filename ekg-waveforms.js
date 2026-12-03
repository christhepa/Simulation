/* =========================================================================
   EKG WAVEFORMS — shared by Monitor-Sim.html and Telemetry-Sim.html
   -------------------------------------------------------------------------
   One rhythm engine for both monitors, so a fix here shows up in both.
   (The 12-Lead Trainer and EMR-Sim share the more detailed engine in
   ekg12-engine.js; the EKG Rhythm Trainer has its own engine built into
   its page.)

   Each rhythm is a function of time t (ms) and rate (bpm) that returns the
   voltage of one lead at that instant, built from smooth bumps for the P,
   QRS and T waves. Rhythms that need memory (AFib's irregular beats, VFib's
   drifting amplitude) keep it in a `state` object the caller owns, so every
   bed or monitor has its own independent tracing.

   window.EKGWave = {
     buildRhythms(extra) — the clinical rhythm set (label, group, pulse,
                           rate limits, sample()) with per-tool fields merged in
     clampRate(r, value) — keeps a typed rate inside that rhythm's limits
     cycleSample(t, cycleLen, events) — repeating beats; the Monitor uses it
                           to draw its pacer spikes and paced complexes
   }
   ========================================================================= */
(function(){
  'use strict';

  function gauss(x, amp, width){ return amp * Math.exp(-(x*x)/(2*width*width)); }

  function cyclicDelta(pos, center, cycleLen){
    let d = pos - center;
    d = d - cycleLen * Math.round(d/cycleLen);
    return d;
  }

  function narrowQRS(dt){ return gauss(dt+16,-0.10,7) + gauss(dt,1.15,11) + gauss(dt-16,-0.22,9); }
  function wideQRS(dt){ return gauss(dt+14,-0.12,18) + gauss(dt,0.95,32) + gauss(dt-22,0.35,26); }
  function tNarrow(dt){ return gauss(dt-170,0.28,55); }
  function tWide(dt){ return gauss(dt-230,-0.18,65); }
  function pWaveShape(dt){ return gauss(dt,0.13,38); }
  function spikeShape(dt){ return gauss(dt,0.65,4); }

  function qrsAndT(dt, wide){
    return wide ? (wideQRS(dt)+tWide(dt)) : (narrowQRS(dt)+tNarrow(dt));
  }

  /* events: [{t:'p'|'qrs'|'spike', c:center ms, w:wide?}] repeating every cycleLen ms */
  function cycleSample(t, cycleLen, events){
    const pos = ((t % cycleLen) + cycleLen) % cycleLen;
    let v = 0;
    for (let i=0;i<events.length;i++){
      const e = events[i];
      const d = cyclicDelta(pos, e.c, cycleLen);
      if (e.t==='p') v += pWaveShape(d);
      else if (e.t==='qrs') v += qrsAndT(d, !!e.w);
      else if (e.t==='spike') v += spikeShape(d);
    }
    return v;
  }

  function aflutterSample(t, ventRate){
    const atrialPeriod=200;
    const qrsPeriod=60000/ventRate;
    const posA = ((t%atrialPeriod)+atrialPeriod)%atrialPeriod;
    const phase = posA/atrialPeriod;
    const flutter = 0.16*(1-4*Math.abs(((phase+0.25)%1)-0.5));
    const qrsPos = ((t%qrsPeriod)+qrsPeriod)%qrsPeriod;
    return flutter + qrsAndT(cyclicDelta(qrsPos,0,qrsPeriod),false);
  }

  function chbSample(t, escapeRate){
    const pPeriod=650;
    const qrsPeriod=60000/escapeRate;
    const pPos=((t%pPeriod)+pPeriod)%pPeriod;
    const qPos=((t%qrsPeriod)+qrsPeriod)%qrsPeriod;
    return pWaveShape(cyclicDelta(pPos,0,pPeriod)) + qrsAndT(cyclicDelta(qPos,300,qrsPeriod),true);
  }

  /* Irregularly irregular beats generated ~3 s ahead and kept in state.beats.
     If the list is missing or stale (rhythm just selected), it restarts at t. */
  function afibSample(state, t, meanRate){
    if (!state.beats || state.beats[state.beats.length-1] < t-3000) state.beats = [t];
    const arr = state.beats;
    const meanRR = 60000/meanRate;
    let last = arr[arr.length-1];
    while (last < t + 3000){
      const rr = meanRR + (Math.random()-0.5)*meanRR*0.9;
      last = last + Math.max(meanRR*0.55, Math.min(meanRR*1.7, rr));
      arr.push(last);
    }
    while (arr.length>6 && arr[1] < t-3000) arr.shift();
    let nearest = arr[0], best=Infinity;
    for (let i=0;i<arr.length;i++){
      const d=Math.abs(arr[i]-t);
      if (d<best){ best=d; nearest=arr[i]; }
    }
    return qrsAndT(t-nearest,false)
      + 0.05*Math.sin(t*0.045) + 0.035*Math.sin(t*0.071+1.1) + 0.03*Math.sin(t*0.098+2.3);
  }

  /* Classic Wenckebach (4:3): PR 160 → 260 → 300 ms, then a dropped beat.
     The PR grows by a smaller amount each beat (+100, then +40), so the
     R-R intervals SHORTEN before the pause — matching the Rhythm Trainer. */
  function wenckebachSample(t, atrialRate){
    const ap = 60000/atrialRate;
    return cycleSample(t, ap*4, [
      {t:'p',c:0},        {t:'qrs',c:160},
      {t:'p',c:ap},       {t:'qrs',c:ap+260},
      {t:'p',c:ap*2},     {t:'qrs',c:ap*2+300},
      {t:'p',c:ap*3}
    ]);
  }

  function mobitz2Sample(t, atrialRate){
    const ap = 60000/atrialRate;
    return cycleSample(t, ap*4, [
      {t:'p',c:0},        {t:'qrs',c:180,w:true},
      {t:'p',c:ap},       {t:'qrs',c:ap+180,w:true},
      {t:'p',c:ap*2},     {t:'qrs',c:ap*2+180,w:true},
      {t:'p',c:ap*3}
    ]);
  }

  /* PAC / PJC / PVC riding on sinus rhythm: five sinus beats, one early
     beat, then the next sinus beat. PVCs get a full compensatory pause;
     PACs/PJCs reset the sinus node (shorter pause). */
  function ectopicBeatSample(t, rate, hasP, wide, compensatory){
    const RR = 60000/rate;
    const pf = 0.62;
    const preBeats = 5;
    const ectopicCenter = preBeats*RR + pf*RR;
    const nextCenter = ectopicCenter + (compensatory ? (2*RR - pf*RR) : RR);
    const events = [];
    for (let i=0;i<=preBeats;i++){
      events.push({t:'p', c:i*RR - 160});
      events.push({t:'qrs', c:i*RR});
    }
    if (hasP) events.push({t:'p', c:ectopicCenter - 90});
    events.push({t:'qrs', c:ectopicCenter, w:wide});
    events.push({t:'p', c:nextCenter - 160});
    events.push({t:'qrs', c:nextCenter});
    return cycleSample(t, nextCenter + RR, events);
  }

  function vfibSample(state, t){
    if (state.env===undefined){ state.env=0.3; state.phases=[0.7,1.3,2.1,3.3,4.7]; }
    state.env += (Math.random()-0.5)*0.02;
    if (state.env<0.15) state.env=0.15;
    if (state.env>0.55) state.env=0.55;
    const freqs=[0.031,0.047,0.065,0.083,0.11];
    let v=0;
    for (let i=0;i<freqs.length;i++){ v += Math.sin(t*freqs[i]+state.phases[i]); }
    return v*state.env*0.22;
  }

  function asystoleSample(){ return (Math.random()-0.5)*0.02; }

  const sinus = (pr)=>(t,rate)=>cycleSample(t,60000/rate,[{t:'p',c:-pr},{t:'qrs',c:0}]);
  const wideRun = (t,rate)=>cycleSample(t,60000/rate,[{t:'qrs',c:0,w:true}]);

  /* sample(t, rate, state) — `state` is a per-monitor/per-bed scratch object */
  const RHYTHM_BASE = {
    nsr:        { label:'Normal Sinus Rhythm', group:'Sinus Rhythms', pulse:true, rateLabel:'Heart Rate', defaultRate:78, minRate:60, maxRate:100, sample:sinus(160) },
    sinusbrady: { label:'Sinus Bradycardia', group:'Sinus Rhythms', pulse:true, rateLabel:'Heart Rate', defaultRate:45, minRate:20, maxRate:59, sample:sinus(160) },
    sinustach:  { label:'Sinus Tachycardia', group:'Sinus Rhythms', pulse:true, rateLabel:'Heart Rate', defaultRate:132, minRate:101, maxRate:180, sample:sinus(140) },
    afib:       { label:'Atrial Fibrillation', group:'Atrial Arrhythmias', pulse:true, rateLabel:'Ventricular Response Rate', defaultRate:110, minRate:50, maxRate:170, sample:(t,rate,st)=>afibSample(st,t,rate) },
    aflutter:   { label:'Atrial Flutter', group:'Atrial Arrhythmias', pulse:true, rateLabel:'Ventricular Response Rate', defaultRate:150, minRate:50, maxRate:180, sample:(t,rate)=>aflutterSample(t,rate) },
    svt:        { label:'Supraventricular Tachycardia (SVT)', group:'Atrial Arrhythmias', pulse:true, rateLabel:'Heart Rate', defaultRate:182, minRate:150, maxRate:250, sample:(t,rate)=>cycleSample(t,60000/rate,[{t:'qrs',c:0}]) },
    pac:        { label:'Sinus Rhythm with PACs', group:'Atrial Arrhythmias', pulse:true, rateLabel:'Underlying Sinus Rate', defaultRate:74, minRate:50, maxRate:110, sample:(t,rate)=>ectopicBeatSample(t,rate,true,false,false) },
    avb1:       { label:'First-Degree AV Block', group:'AV Conduction Blocks', pulse:true, rateLabel:'Heart Rate', defaultRate:76, minRate:50, maxRate:100, sample:sinus(280) },
    wenckebach: { label:'2° AV Block, Type I (Wenckebach)', group:'AV Conduction Blocks', pulse:true, rateLabel:'Atrial Rate', defaultRate:86, minRate:60, maxRate:130, sample:(t,rate)=>wenckebachSample(t,rate) },
    mobitz2:    { label:'2° AV Block, Type II (Mobitz II)', group:'AV Conduction Blocks', pulse:true, rateLabel:'Atrial Rate', defaultRate:75, minRate:60, maxRate:130, sample:(t,rate)=>mobitz2Sample(t,rate) },
    chb:        { label:'Third-Degree (Complete) AV Block', group:'AV Conduction Blocks', pulse:true, rateLabel:'Escape Rate', defaultRate:35, minRate:15, maxRate:50, sample:(t,rate)=>chbSample(t,rate) },
    pjc:        { label:'Sinus Rhythm with PJCs', group:'Junctional Rhythms', pulse:true, rateLabel:'Underlying Sinus Rate', defaultRate:74, minRate:50, maxRate:110, sample:(t,rate)=>ectopicBeatSample(t,rate,false,false,false) },
    vt:         { label:'Ventricular Tachycardia (with pulse)', group:'Ventricular Arrhythmias', pulse:true, rateLabel:'Heart Rate', defaultRate:168, minRate:100, maxRate:250, sample:wideRun },
    pvc:        { label:'Sinus Rhythm with PVCs', group:'Ventricular Arrhythmias', pulse:true, rateLabel:'Underlying Sinus Rate', defaultRate:72, minRate:50, maxRate:110, sample:(t,rate)=>ectopicBeatSample(t,rate,false,true,true) },
    vtpulseless:{ label:'Ventricular Tachycardia (pulseless)', group:'Ventricular Arrhythmias', pulse:false, rateLabel:'Heart Rate', defaultRate:195, minRate:100, maxRate:250, sample:wideRun },
    vfib:       { label:'Ventricular Fibrillation', group:'Ventricular Arrhythmias', pulse:false, rateLabel:null, defaultRate:null, minRate:null, maxRate:null, sample:(t,rate,st)=>vfibSample(st,t) },
    asystole:   { label:'Asystole', group:'Pulseless / Lethal Rhythms', pulse:false, rateLabel:null, defaultRate:null, minRate:null, maxRate:null, sample:()=>asystoleSample() },
    pea:        { label:'Pulseless Electrical Activity (PEA)', group:'Pulseless / Lethal Rhythms', pulse:false, rateLabel:'Heart Rate', defaultRate:42, minRate:20, maxRate:100, sample:sinus(160) }
  };

  function buildRhythms(extra){
    const out = {};
    Object.keys(RHYTHM_BASE).forEach(function(id){
      out[id] = Object.assign({}, RHYTHM_BASE[id], (extra && extra[id]) || {});
    });
    return out;
  }

  /* A typed rate of 0, a negative number or text would otherwise make the
     tracing vanish; keep it inside the rhythm's own limits. */
  function clampRate(r, value){
    const v = Number(value);
    if (!r || !r.rateLabel) return r ? r.defaultRate : null;
    if (!isFinite(v)) return r.defaultRate;
    return Math.max(r.minRate, Math.min(r.maxRate, Math.round(v)));
  }

  window.EKGWave = { buildRhythms:buildRhythms, clampRate:clampRate, cycleSample:cycleSample };
})();
