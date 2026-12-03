/* =====================================================================
   TRAINER COMMON SCRIPT — shared by EKG-Rhythm-Trainer.html and
   12-Lead-Trainer.html: device detection, the seeded random-number and
   noise helpers, and the shared Study / Quiz engine (questions, scoring,
   timer, feedback, review). Change them here, once, then bump the ?v= tag
   where both pages load this file.
   Each page keeps its own tracing engine and view, and passes them to
   startTrainer({...}) at the end of its script (see TRAINER ENGINE below).
   Load it with a plain <script src> just before each page's own script,
   near the end of <body>, so #devNote already exists when Device starts.
   ===================================================================== */
'use strict';
/* =====================================================================
   DEVICE DETECTION
   Classifies the client (phone / tablet / desktop), its input type
   (touch / mouse) and orientation, publishes them as data-* attributes on
   <html> for the CSS above, and notifies listeners when anything changes.
   Override for previewing: add ?device=phone, ?device=tablet or ?device=desktop to the URL.
   ===================================================================== */
const Device = (function(){
  const root = document.documentElement, nav = navigator, ua = nav.userAgent || '';
  const mq = q => { try{ return !!(window.matchMedia && window.matchMedia(q).matches); }catch(e){ return false; } };
  const forced = (new URLSearchParams(location.search).get('device') || '').toLowerCase();
  const isForced = (forced==='phone' || forced==='tablet' || forced==='desktop');
  const listeners = []; let info = {}, pending = false;

  function hardware(){
    if(isForced) return forced;
    const tp = nav.maxTouchPoints || 0, shortSide = Math.min(screen.width || innerWidth, screen.height || innerHeight);
    if(/iPad/.test(ua) || (nav.platform==='MacIntel' && tp>1)) return 'tablet';   // iPadOS reports as a Mac
    if(/iPhone|iPod/.test(ua)) return 'phone';
    if(/Android/i.test(ua)) return /Mobile/i.test(ua) ? 'phone' : 'tablet';       // Android tablets omit "Mobile"
    if(nav.userAgentData && nav.userAgentData.mobile) return shortSide<600 ? 'phone' : 'tablet';
    if(mq('(pointer: coarse)') && mq('(hover: none)')) return shortSide<600 ? 'phone' : 'tablet';
    return 'desktop';
  }
  function orientation(type){
    const viewport = window.innerWidth > window.innerHeight ? 'landscape' : 'portrait';
    if(isForced || type==='desktop') return viewport;
    // Device orientation is used on handhelds so the on-screen keyboard cannot flip the layout
    if(screen.orientation && screen.orientation.type) return /landscape/.test(screen.orientation.type) ? 'landscape' : 'portrait';
    if(typeof window.orientation==='number') return Math.abs(window.orientation)===90 ? 'landscape' : 'portrait';
    return viewport;
  }
  function compute(){
    const type = hardware();
    const ui = (window.innerWidth < 600) ? 'phone' : type;      // a phone-width viewport always gets the phone layout
    const touch = isForced ? type!=='desktop' : (type!=='desktop' || mq('(pointer: coarse)'));
    return {type, ui, touch, orient:orientation(type)};
  }
  function apply(){
    const n = compute(), key = [n.type,n.ui,n.orient,n.touch].join('|'), changed = key!==info.key;
    n.key = key; info = n;
    root.dataset.device = n.type; root.dataset.ui = n.ui; root.dataset.orient = n.orient; root.dataset.input = n.touch ? 'touch' : 'mouse';
    const note = document.getElementById('devNote');
    if(note) note.textContent = 'Layout: '+({phone:'Phone',tablet:'Tablet',desktop:'Desktop'})[n.ui]+(n.ui!=='desktop' ? ' · '+n.orient : '')+(isForced ? ' (set by URL)' : ' (auto-detected)');
    if(changed) listeners.forEach(f=>f(n));
  }
  function schedule(){ if(pending) return; pending = true; requestAnimationFrame(()=>{ pending = false; apply(); }); }
  window.addEventListener('resize', schedule);
  window.addEventListener('orientationchange', ()=>setTimeout(schedule,150));
  if(screen.orientation && screen.orientation.addEventListener) screen.orientation.addEventListener('change', schedule);
  apply();
  return { get info(){ return info; }, onChange:f=>listeners.push(f) };
})();

/* =====================================================================
   RANDOM + NOISE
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
   SMALL SHARED HELPERS
   ===================================================================== */
const $=id=>document.getElementById(id);
function esc(s){ return String(s).replace(/[&<>"]/g,ch=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[ch])); }
function ms10(v){ return Math.round(v*100)*10; }   // seconds -> milliseconds, nearest 10 ms
const ART_NAMES = {tremor:'muscle tremor',ac:'60-cycle interference',wander:'wandering baseline',loose:'loose lead / motion',mixed:'mixed'};
function artifactFor(prob){ if(Math.random()>=prob) return {type:'none'}; const types=['tremor','ac','wander','loose','mixed']; const x=Math.random(); return {type:types[Math.floor(Math.random()*types.length)], sev:x<0.45?'mild':(x<0.85?'moderate':'severe')}; }

// Every tracing view registers itself here (resize on layout change, live animation)
const views=[];
let displayMode='static';
// Live-mode animation loop. Touch devices are capped at ~30 fps to save battery and keep phones cool.
let lastFrameTs=0;
function frame(ts){
  const touch=document.documentElement.dataset.input==='touch';
  if(!touch || ts-lastFrameTs>=32){ lastFrameTs=ts; for(const v of views) if((v.S||v.E) && v.mode==='live' && !v.frozen && v.visible()) v.draw(); }
  requestAnimationFrame(frame);
}

/* =====================================================================
   TRAINER ENGINE — Study tab, Quiz tab and header controls.
   Each page calls startTrainer(T) once, after its own code, where T holds:
     View        tracing view class (new View(hostElement))
     build       (id, seed, rate, art, live) -> tracing
     truthFor    (id, seed, rate, art) -> answer key used for grading
     studyTruth  true to pass the answer key to the Study view as well
     steps       systematic-quiz step keys (STEP_NAMES / OPT / truth use the same keys)
     critHTML    (R) -> criteria table rows
     feedbackNote(q) -> HTML line under the feedback heading ('' for none)
     artLabel    (q) -> artifact description for the review pane
     firstId     rhythm shown when the page opens
     catMsg      message when no quiz category is ticked
     lowAt       seconds left when the timer turns red
     dxColumn    summary column heading for the correct answer
   The page must also define RH, RH_LIST, GROUPS, CONFUSE, OPT, STEP_NAMES,
   DX_NAMES and optLabel.
   ===================================================================== */
let T=null;
const randRate=R=>R.rate ? Math.round(R.rate[0]+Math.random()*(R.rate[1]-R.rate[0])) : null;
const toggleBtn=(id,fn)=>{ $(id).onclick=()=>{ const on=!$(id).classList.contains('on'); $(id).classList.toggle('on',on); fn(on); }; };
const freezeBtn=(id,view)=>{ $(id).onclick=()=>{ const on=!$(id).classList.contains('on'); $(id).classList.toggle('on',on); $(id).textContent=on?'Resume':'Freeze'; view().setFrozen(on); }; };
const resetFreeze=id=>{ $(id).classList.toggle('hidden',displayMode!=='live'); $(id).classList.remove('on'); $(id).textContent='Freeze'; };

/* ---------- Study ---------- */
const study={id:null, seed:newSeed(), rate:null, view:null};
function buildStudyNav(){
  const nav=$('rlist'), sel=$('rselect'); let html='', shtml='';
  for(const g of GROUPS){ html+='<h3>'+g+'</h3>'; shtml+='<optgroup label="'+g+'">';
    for(const r of RH_LIST.filter(x=>x.g===g)){ html+='<button data-id="'+r.id+'">'+esc(r.name)+'</button>'; shtml+='<option value="'+r.id+'">'+esc(r.name)+'</option>'; }
    shtml+='</optgroup>'; }
  nav.innerHTML=html; sel.innerHTML=shtml;
  nav.addEventListener('click',e=>{ const b=e.target.closest('button[data-id]'); if(b) selectRhythm(b.dataset.id); });
  sel.addEventListener('change',()=>selectRhythm(sel.value));
}
function selectRhythm(id){
  study.id=id; study.seed=newSeed(); const R=RH[id];
  document.querySelectorAll('#rlist button').forEach(b=>b.classList.toggle('on',b.dataset.id===id)); $('rselect').value=id;
  $('sTitle').textContent=R.name; $('sGroup').textContent=R.g; $('sCrit').innerHTML=T.critHTML(R);
  const rr=$('sRate'), grp=$('sRateGrp');
  if(R.rate){ grp.classList.remove('hidden'); rr.min=R.rate[0]; rr.max=R.rate[1]; rr.step=1; study.rate=randRate(R); rr.value=study.rate; $('sRateLbl').textContent=R.rl||'Rate'; }
  else { grp.classList.add('hidden'); study.rate=null; }
  regenStudy();
}
function regenStudy(){
  const art={type:$('sArt').value, sev:$('sSev').value};
  $('sRateVal').textContent = study.rate!=null ? study.rate+' /min' : '';
  const S=T.build(study.id, study.seed, study.rate, art, displayMode==='live');
  study.view.setStrip(S, displayMode, T.studyTruth ? T.truthFor(study.id, study.seed, study.rate, null) : undefined);
  resetFreeze('sFreeze');
}
function initStudy(){
  study.view=new T.View($('sView'));
  buildStudyNav();
  $('sNew').onclick=()=>{ study.seed=newSeed(); const R=RH[study.id]; if(R.rate){ study.rate=randRate(R); $('sRate').value=study.rate; } regenStudy(); };
  $('sRate').oninput=()=>{ study.rate=+$('sRate').value; regenStudy(); };
  $('sArt').onchange=regenStudy; $('sSev').onchange=regenStudy;
  toggleBtn('sLabels',on=>study.view.setLabels(on));
  toggleBtn('sCal',on=>study.view.setCalipers(on));
  freezeBtn('sFreeze',()=>study.view);
  selectRhythm(T.firstId);
}

/* ---------- Quiz ---------- */
const quiz={settings:null, qs:[], cur:0, view:null, rview:null, timer:null, deadline:0, answered:false, sel:null};
function initQuiz(){
  quiz.view=new T.View($('qView')); quiz.rview=new T.View($('rvView'));
  $('qCats').innerHTML=GROUPS.map(g=>'<label class="inline"><input type="checkbox" value="'+g+'" checked> '+g+' <span style="color:var(--muted);font-size:12px">('+RH_LIST.filter(r=>r.g===g).length+')</span></label>').join('');
  $('qStart').onclick=startQuiz;
  $('qSubmit').onclick=()=>submitAnswer(false);
  $('qNext').onclick=nextQuestion;
  $('qQuit').onclick=()=>finishQuiz();
  toggleBtn('qCal',on=>quiz.view.setCalipers(on));
  toggleBtn('qLabels',on=>quiz.view.setLabels(on));
  freezeBtn('qFreeze',()=>quiz.view);
  $('qRetake').onclick=()=>startQuiz(true);
  $('qNewSetup').onclick=()=>showQuizPanel('setup');
  toggleBtn('rvLabels',on=>quiz.rview.setLabels(on));
  toggleBtn('rvCal',on=>quiz.rview.setCalipers(on));
  $('reviewList').addEventListener('click',e=>{ const b=e.target.closest('button[data-q]'); if(b) showReview(+b.dataset.q); });
}
function showQuizPanel(which){ $('qSetup').classList.toggle('hidden',which!=='setup'); $('qRun').classList.toggle('hidden',which!=='run'); $('qSummary').classList.toggle('hidden',which!=='summary'); if(which!=='run') stopTimer(); }
function readSettings(){
  return { type:document.querySelector('input[name=qtype]:checked').value, n:+$('qN').value, time:+$('qTime').value,
    fb:document.querySelector('input[name=qfb]:checked').value, art:+$('qArt').value,
    cats:[...document.querySelectorAll('#qCats input:checked')].map(x=>x.value) };
}
function startQuiz(retake){
  const st = (retake===true && quiz.settings) ? quiz.settings : readSettings();
  if(!st.cats.length){ $('qSetupMsg').textContent=T.catMsg; return; }
  $('qSetupMsg').textContent=''; quiz.settings=st;
  // Shuffled "bag" so every selected item appears once before any repeats, and never twice in a row
  const pool=RH_LIST.filter(r=>st.cats.includes(r.g)).map(r=>r.id); let bag=[], last=null; quiz.qs=[];
  for(let i=0;i<st.n;i++){
    if(!bag.length){ bag=pool.slice(); for(let k=bag.length-1;k>0;k--){ const j=Math.floor(Math.random()*(k+1)); [bag[k],bag[j]]=[bag[j],bag[k]]; } if(bag.length>1 && bag[bag.length-1]===last){ [bag[0],bag[bag.length-1]]=[bag[bag.length-1],bag[0]]; } }
    const id=bag.pop(), R=RH[id]; last=id;
    quiz.qs.push({id, seed:newSeed(), rate:randRate(R), art:artifactFor(st.art)});
  }
  quiz.cur=0; showQuizPanel('run'); showQuestion();
}
// Up to 4 wrong answers: listed look-alikes first, then the same group, then anything
function distractors(id){
  const R=RH[id], out=[], seen=new Set([R.dx]);
  const tryAdd=x=>{ const r=RH[x]; if(r && !seen.has(r.dx) && out.length<4){ seen.add(r.dx); out.push(r.dx); } };
  (CONFUSE[id]||[]).forEach(tryAdd);
  RH_LIST.filter(r=>r.g===R.g).sort(()=>Math.random()-0.5).forEach(r=>tryAdd(r.id));
  RH_LIST.slice().sort(()=>Math.random()-0.5).forEach(r=>tryAdd(r.id));
  return out;
}
function selHTML(step, opts){ return '<select data-step="'+step+'"><option value="">— select —</option>'+opts.map(o=>'<option value="'+o[0]+'">'+esc(o[1])+'</option>').join('')+'</select>'; }
function dxSelectHTML(){
  let h='<select data-step="dx"><option value="">— select interpretation —</option>'; const done=new Set();
  for(const g of GROUPS){ h+='<optgroup label="'+g+'">'; for(const r of RH_LIST.filter(x=>x.g===g)){ if(done.has(r.dx)) continue; done.add(r.dx); h+='<option value="'+r.dx+'">'+esc(DX_NAMES[r.dx])+'</option>'; } h+='</optgroup>'; }
  return h+'</select>';
}
function showQuestion(){
  const q=quiz.qs[quiz.cur], st=quiz.settings;
  q.S=T.build(q.id,q.seed,q.rate,q.art,displayMode==='live'); q.truth=T.truthFor(q.id,q.seed,q.rate,q.art);
  quiz.view.setStrip(q.S, displayMode, q.truth); quiz.view.setLabels(false);
  $('qLabels').classList.add('hidden'); $('qLabels').classList.remove('on');
  resetFreeze('qFreeze');
  $('qProg').textContent='Question '+(quiz.cur+1)+' of '+quiz.qs.length;
  updateScoreLine();
  quiz.answered=false; quiz.sel=null; $('qFeedback').innerHTML='';
  $('qSubmit').classList.remove('hidden'); $('qSubmit').disabled=false; $('qNext').classList.add('hidden');
  const box=$('qAnswers');
  if(st.type==='quick'){
    q.options=[RH[q.id].dx, ...distractors(q.id)].sort(()=>Math.random()-0.5);
    box.innerHTML='<div class="mc">'+q.options.map(dx=>'<button data-dx="'+dx+'">'+esc(DX_NAMES[dx])+'</button>').join('')+'</div>';
    box.querySelector('.mc').onclick=e=>{ const b=e.target.closest('button[data-dx]'); if(!b||quiz.answered) return; quiz.sel=b.dataset.dx; box.querySelectorAll('.mc button').forEach(x=>x.classList.toggle('sel',x===b)); };
  } else {
    box.innerHTML='<div class="sys">'+T.steps.map((k,i)=>'<div class="lbl">'+(i+1)+'. '+STEP_NAMES[k]+'</div>'+selHTML(k,OPT[k])).join('')+
      '<div class="lbl">'+(T.steps.length+1)+'. Interpretation</div>'+dxSelectHTML()+'</div>';
  }
  startTimer();
}
function updateScoreLine(){
  const done=quiz.qs.filter(x=>x.graded), ok=done.filter(x=>x.correct).length;
  $('qScore').textContent = (quiz.settings.fb==='now' && done.length) ? 'Score: '+ok+' / '+done.length : '';
}
function startTimer(){
  stopTimer(); const t=quiz.settings.time, el=$('qTimer');
  if(!t){ el.classList.add('hidden'); return; }
  el.classList.remove('hidden'); quiz.deadline=performance.now()+t*1000;
  const tick=()=>{ const left=Math.max(0,Math.ceil((quiz.deadline-performance.now())/1000)); el.textContent=left+' s'; el.classList.toggle('low',left<=T.lowAt); if(left<=0){ stopTimer(); submitAnswer(true); } };
  tick(); quiz.timer=setInterval(tick,200);
}
function stopTimer(){ if(quiz.timer){ clearInterval(quiz.timer); quiz.timer=null; } }
function submitAnswer(timedOut){
  if(quiz.answered) return;
  const q=quiz.qs[quiz.cur], st=quiz.settings, R=RH[q.id];
  if(!timedOut){
    if(st.type==='quick' && !quiz.sel){ flash('Select an answer first.'); return; }
    if(st.type==='sys' && !$('qAnswers').querySelector('select[data-step=dx]').value){ flash('Select an interpretation (step '+(T.steps.length+1)+') first.'); return; }
  }
  stopTimer(); $('qTimer').classList.add('hidden'); quiz.answered=true; q.graded=true; q.timedOut=!!timedOut;
  if(st.type==='quick'){ q.resp={dx:quiz.sel||''}; }
  else { q.resp={}; $('qAnswers').querySelectorAll('select').forEach(s=>{ q.resp[s.dataset.step]=s.value; s.disabled=true; }); }
  q.correct = q.resp.dx===R.dx;
  if(st.type==='sys'){ q.steps={}; for(const k of T.steps) q.steps[k]=q.truth[k].includes(q.resp[k]); q.steps.dx=q.correct; }
  $('qSubmit').classList.add('hidden'); $('qNext').classList.remove('hidden');
  $('qNext').textContent = quiz.cur===quiz.qs.length-1 ? 'Finish' : 'Next';
  if(st.fb==='now'){ showFeedback(q); updateScoreLine(); }
  else { nextQuestion(); }
}
function flash(msg){ $('qFeedback').innerHTML='<div style="color:var(--bad);margin-top:10px;font-size:14px">'+esc(msg)+'</div>'; }
function stepsTable(q){
  let h='<table class="steps"><colgroup><col class="c1"><col><col><col class="c4"></colgroup><tr><th>Step</th><th>Your answer</th><th>Accepted answer(s)</th><th></th></tr>';
  for(const k of T.steps){
    const ok=q.steps[k]; h+='<tr><td class="sn">'+STEP_NAMES[k]+'</td><td class="sy">'+esc(q.resp[k]?optLabel(k,q.resp[k]):'—')+'</td><td class="sa">'+q.truth[k].map(x=>esc(optLabel(k,x))).join('<br>')+'</td><td class="sm '+(ok?'mark-ok':'mark-bad')+'">'+(ok?'✓':'✗')+'</td></tr>';
  }
  h+='<tr><td class="sn">'+STEP_NAMES.dx+'</td><td class="sy">'+esc(q.resp.dx?DX_NAMES[q.resp.dx]:'—')+'</td><td class="sa">'+esc(DX_NAMES[RH[q.id].dx])+'</td><td class="sm '+(q.correct?'mark-ok':'mark-bad')+'">'+(q.correct?'✓':'✗')+'</td></tr></table>';
  return h;
}
function showFeedback(q){
  const R=RH[q.id], st=quiz.settings;
  if(st.type==='quick') $('qAnswers').querySelectorAll('.mc button').forEach(b=>{ if(b.dataset.dx===R.dx) b.classList.add('right'); else if(b.dataset.dx===q.resp.dx) b.classList.add('wrong'); });
  let h='<div class="fb '+(q.correct?'ok':'bad')+'"><h3>'+(q.timedOut?'Time expired — ':'')+(q.correct?'Correct':'Not quite')+': '+esc(R.name)+'</h3>';
  h+=T.feedbackNote(q);
  if(st.type==='sys') h+=stepsTable(q);
  h+='<table class="crit">'+T.critHTML(R)+'</table></div>';
  $('qFeedback').innerHTML=h;
  $('qLabels').classList.remove('hidden');
}
function nextQuestion(){ if(quiz.cur<quiz.qs.length-1){ quiz.cur++; showQuestion(); } else finishQuiz(); }
function finishQuiz(){
  stopTimer(); showQuizPanel('summary'); $('reviewPane').classList.add('hidden');
  const st=quiz.settings, graded=quiz.qs.filter(q=>q.graded), ok=graded.filter(q=>q.correct).length, n=graded.length;
  $('sumScore').textContent = n ? ok+' / '+n+' ('+Math.round(100*ok/n)+'%)' : '—';
  let d='<div style="font-size:14px">'+(st.type==='quick'?'Quick':'Systematic')+' quiz · '+st.cats.join(', ')+'</div>';
  if(st.type==='sys' && n){ d+='<div class="stepacc">'; for(const k of T.steps){ const c=graded.filter(q=>q.steps[k]).length; d+='<span>'+STEP_NAMES[k]+': '+c+'/'+n+'</span>'; } d+='</div>'; }
  if(n<quiz.qs.length) d+='<div style="font-size:13px;color:var(--muted);margin-top:6px">Ended early: '+n+' of '+quiz.qs.length+' answered.</div>';
  $('sumDetail').innerHTML=d;
  let h='<colgroup><col class="n"><col><col><col class="m"><col class="b"></colgroup><tr><th>#</th><th>Your answer</th><th>'+T.dxColumn+'</th><th></th><th></th></tr>';
  graded.forEach(q=>{ const i=quiz.qs.indexOf(q); h+='<tr><td class="rn">'+(i+1)+'</td><td class="ra">'+esc(q.resp.dx?DX_NAMES[q.resp.dx]:(q.timedOut?'(time expired)':'—'))+'</td><td class="rc">'+esc(RH[q.id].name)+'</td><td class="rm '+(q.correct?'mark-ok':'mark-bad')+'">'+(q.correct?'✓':'✗')+'</td><td class="rb"><button class="btn" data-q="'+i+'">Review</button></td></tr>'; });
  $('reviewList').innerHTML=h;
}
function showReview(i){
  const q=quiz.qs[i], R=RH[q.id]; $('reviewPane').classList.remove('hidden');
  $('rvTitle').textContent='Question '+(i+1)+': '+R.name; $('rvGroup').textContent=R.g;
  quiz.rview.setStrip(T.build(q.id,q.seed,q.rate,q.art,false),'static',q.truth);
  quiz.rview.setLabels($('rvLabels').classList.contains('on'));
  $('rvSteps').innerHTML = quiz.settings.type==='sys' ? stepsTable(q) : '<div style="margin:8px 0;font-size:14px">Your answer: <b>'+esc(q.resp.dx?DX_NAMES[q.resp.dx]:'—')+'</b> '+(q.correct?'<span class="mark-ok">✓</span>':'<span class="mark-bad">✗</span>')+(q.art.type!=='none'?' · artifact: '+esc(T.artLabel(q)):'')+'</div>';
  $('rvCrit').innerHTML=T.critHTML(R);
  $('reviewPane').scrollIntoView({behavior:'smooth',block:'start'});
}

/* ---------- Header controls + start-up ---------- */
function initHeader(){
  $('tabSeg').onclick=e=>{ const b=e.target.closest('button[data-tab]'); if(!b) return; $('tabSeg').querySelectorAll('button').forEach(x=>x.classList.toggle('on',x===b)); $('studyTab').classList.toggle('hidden',b.dataset.tab!=='study'); $('quizTab').classList.toggle('hidden',b.dataset.tab!=='quiz'); views.forEach(v=>v.resize(true)); window.scrollTo(0,0); };
  $('modeSeg').onclick=e=>{ const b=e.target.closest('button[data-mode]'); if(!b||b.dataset.mode===displayMode) return; displayMode=b.dataset.mode; $('modeSeg').querySelectorAll('button').forEach(x=>x.classList.toggle('on',x===b));
    regenStudy();
    if(!$('qRun').classList.contains('hidden')){ const q=quiz.qs[quiz.cur]; q.S=T.build(q.id,q.seed,q.rate,q.art,displayMode==='live'); quiz.view.setStrip(q.S,displayMode,q.truth); resetFreeze('qFreeze'); }
  };
}
function startTrainer(cfg){
  T=cfg;
  initHeader(); initStudy(); initQuiz(); requestAnimationFrame(frame);
  // Re-fit every view whenever the detected layout changes (rotation, split-view, window crossing the phone breakpoint)
  Device.onChange(()=>views.forEach(v=>v.resize(true)));
}
