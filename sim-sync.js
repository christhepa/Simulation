/* =========================================================================
   SIM SYNC — shared instructor → student-display link for Monitor-Sim,
   Telemetry-Sim and Vent-Sim. One tested copy of the two-screen logic.

   How it works
   - The instructor window is authoritative. It sends a full state snapshot
     ({type:'state'}) after every control change, and on request.
   - A display window (opened with ?role=display) says hello on load and
     every 2 s. The instructor answers each hello with the current state,
     so a display opened late, or reloaded, catches up on its own.
   - The instructor shows "Student display connected." while hellos keep
     arriving (within the last 5 s).
   - Each window runs its own waveform engine; only state and simulator-
     specific events (shock flash, vent actions) cross the channel.

   Each page calls, after its app state exists:
     const sync = SimSync({
       channel:   'sim-monitor-sync',        // one channel per simulator
       windowName:'monitorStudentDisplay',   // reused so a 2nd click refocuses
       getState:  buildSyncState,            // instructor: snapshot to send
       applyState:applyRemoteState,          // display: apply a snapshot
       onMessage: function(m){ ... },        // optional: other message types
       openButton: el, statusEl: el,         // optional instructor UI
       watch: document,                      // optional: auto-send on change/input/click
       heartbeatMs: 1000                     // optional: instructor re-sends on a timer
     });
   and uses sync.broadcast(), sync.schedule(), sync.send(msg).
   ========================================================================= */
(function(){
  'use strict';

  var HELLO_MS = 2000;      // display → instructor heartbeat
  var CONNECTED_MS = 5000;  // instructor treats a display as live for this long

  function isDisplayRole(){
    try{ return new URLSearchParams(location.search).get('role') === 'display'; }
    catch(e){ return false; }
  }

  window.SimSync = function(opts){
    var isDisplay = isDisplayRole();
    var channel = (typeof BroadcastChannel !== 'undefined')
      ? new BroadcastChannel(opts.channel) : null;
    var lastHello = 0;

    function send(msg){ if (channel) channel.postMessage(msg); }

    function broadcast(){
      if (channel && !isDisplay) send({ type:'state', state: opts.getState() });
    }
    // Defer to the end of the current event so the control's own handler
    // has updated app state before the snapshot is taken.
    function schedule(){ setTimeout(broadcast, 0); }

    if (channel){
      channel.onmessage = function(e){
        var m = e.data;
        if (!m || typeof m !== 'object') return;
        if (isDisplay){
          if (m.type === 'state'){ if (m.state) opts.applyState(m.state); return; }
        } else if (m.type === 'hello'){
          lastHello = Date.now();
          broadcast();
          return;
        }
        if (opts.onMessage) opts.onMessage(m);
      };
    }

    if (isDisplay){
      if (channel){
        send({ type:'hello' });
        setInterval(function(){ send({ type:'hello' }); }, HELLO_MS);
      }
    } else {
      if (opts.watch){
        ['change','input','click'].forEach(function(type){
          opts.watch.addEventListener(type, schedule, true);
        });
      }
      if (channel && opts.heartbeatMs) setInterval(broadcast, opts.heartbeatMs);

      if (opts.openButton){
        opts.openButton.addEventListener('click', function(){
          var u = new URL(location.href);
          u.search = '?role=display';
          u.hash = '';
          window.open(u.href, opts.windowName || 'simStudentDisplay');
        });
      }
      if (opts.statusEl){
        var paint = function(){
          opts.statusEl.textContent = !channel
            ? 'Student display not supported in this browser.'
            : (connected() ? 'Student display connected.' : 'No student display connected.');
        };
        paint();
        setInterval(paint, 1000);
      }
    }

    function connected(){ return (Date.now() - lastHello) < CONNECTED_MS; }

    return {
      available: !!channel,
      isDisplay: isDisplay,
      send: send,
      broadcast: broadcast,
      schedule: schedule,
      connected: connected
    };
  };
})();
