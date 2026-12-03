/* =====================================================================
   TRAINER COMMON SCRIPT — shared by EKG-Rhythm-Trainer.html and
   12-Lead-Trainer.html: device detection plus the seeded random-number
   and noise helpers. Change them here, once, then bump the ?v= tag where
   both pages load this file.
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
