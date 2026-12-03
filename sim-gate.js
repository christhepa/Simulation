/* =========================================================================
   SIM GATE — shared password screen for EMR-Sim, Monitor-Sim,
   Telemetry-Sim and Vent-Sim. Change the password here, once.

   This is a classroom speed bump, not security: anyone who views the page
   source can read it. Access is still controlled by running the simulators
   only on machines you manage.

   Each page calls, after its gate markup and app script:
     SimGate({ prefix:'monitor', key:'monitorSimAuth', display:'contents' });
   which wires #<prefix>Gate, #<prefix>GatePassword, #<prefix>GateError,
   #<prefix>GateSubmit and reveals #appMain. A successful entry is remembered
   for the browser tab (sessionStorage), so the student-display window
   opened from an unlocked page does not ask again.
   ========================================================================= */
(function(){
  'use strict';
  var ACCESS_PASSWORD = "12345";

  window.SimGate = function(opts){
    var gate = document.getElementById(opts.prefix + 'Gate');
    var main = document.getElementById('appMain');
    var pwInput = document.getElementById(opts.prefix + 'GatePassword');
    var errorMsg = document.getElementById(opts.prefix + 'GateError');
    var submitBtn = document.getElementById(opts.prefix + 'GateSubmit');
    if (!gate || !main || !pwInput || !submitBtn) return;

    function grantAccess(){
      try{ sessionStorage.setItem(opts.key, 'granted'); }catch(e){ /* storage blocked: gate re-prompts each load */ }
      gate.style.display = 'none';
      /* 'contents' keeps the app's own body layout; EMR-Sim uses 'block' */
      main.style.display = opts.display || 'contents';
      try{ window.dispatchEvent(new Event('resize')); }catch(e){}
    }

    function attempt(){
      if (pwInput.value === ACCESS_PASSWORD){
        grantAccess();
      } else {
        if (errorMsg) errorMsg.style.display = 'block';
        pwInput.value = '';
        pwInput.focus();
      }
    }

    submitBtn.addEventListener('click', attempt);
    pwInput.addEventListener('keydown', function(e){ if (e.key === 'Enter') attempt(); });

    var alreadyGranted = false;
    try{ alreadyGranted = sessionStorage.getItem(opts.key) === 'granted'; }catch(e){}
    if (alreadyGranted) grantAccess(); else pwInput.focus();
  };
})();
