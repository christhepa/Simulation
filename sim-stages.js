/* =========================================================================
   SIM STAGES — shared facilitator stage list for Monitor-Sim and Vent-Sim.
   One tested copy of save, load, step, reorder, rename and remove.

   Stage format (stored as a JSON array in localStorage)
     { label: 'Stage 1', note: 'facilitator note', ...simulator fields }
   Only `label` and `note` belong to this module. Everything else is the
   simulator's own snapshot (Monitor: rhythm, rate, nibp, spo2, art, co2,
   temp; Vent: patient, vent). Stages saved before this module existed
   already use this shape, so they load unchanged.

   The page supplies the markup (ids below) and calls, once:
     const stagesCtl = SimStages({
       storageKey: 'monitorSimStages',
       capture:   function(){ return {...fields}; },  // current settings
       apply:     function(stage){ ... },              // set the simulator
       summary:   function(stage){ return 'text'; },   // one-line row summary
       newLabel:  function(n){ return 'Stage '+n; },   // optional
       emptyText: 'No stages yet — ...'                // optional
     });
   Required ids: stageProgress, stageIndicator, stageNote, prevStageBtn,
   nextStageBtn, resetStageBtn, addStageBtn, stageList, clearStagesBtn.
   ========================================================================= */
(function(){
  'use strict';

  var CSS =
    '.stage-progress{font-size:10.5px;color:var(--text-dim);letter-spacing:.04em;margin-bottom:6px;}' +
    '.stage-indicator{font-size:12.5px;font-weight:700;color:#e6e8ea;background:#101214;border:1px solid #34383c;border-radius:6px;padding:8px 10px;margin-bottom:6px;min-height:17px;line-height:1.35;}' +
    '.stage-note{font-size:11.5px;color:var(--text-dim);line-height:1.5;background:#1e2023;border:1px solid #2a2d31;border-radius:6px;padding:8px 10px;margin-bottom:8px;min-height:16px;white-space:pre-wrap;}' +
    '#stageList{margin-bottom:2px;}' +
    '.stage-row{display:flex;align-items:stretch;gap:6px;background:#101214;border:1px solid #34383c;border-radius:5px;padding:7px;margin-bottom:6px;}' +
    '.stage-row.current{border-color:var(--accent);}' +
    '.stage-row-num{flex:none;width:16px;padding-top:5px;text-align:center;font-size:11px;font-weight:700;color:var(--accent);}' +
    '.stage-row-fields{flex:1;min-width:0;display:flex;flex-direction:column;gap:4px;}' +
    '.stage-row-label,.stage-row-note{width:100%;background:#181a1c;color:#e6e8ea;border:1px solid #34383c;border-radius:4px;padding:5px 6px;font-family:inherit;box-sizing:border-box;}' +
    '.stage-row-label{font-size:12px;}' +
    '.stage-row-note{font-size:11px;color:#c7cbd1;resize:vertical;min-height:32px;line-height:1.4;}' +
    '.stage-row-summary{font-size:10px;color:var(--text-dim);padding:0 1px;line-height:1.4;}' +
    '.stage-row-btns{flex:none;display:flex;flex-direction:column;gap:4px;width:22px;}' +
    '.controls .stage-row-btns button{flex:none;width:100%;padding:3px 0;font-size:10px;line-height:1.2;margin:0;}';

  function injectCss(){
    if (document.getElementById('sim-stages-css')) return;
    var s = document.createElement('style');
    s.id = 'sim-stages-css';
    s.textContent = CSS;
    document.head.appendChild(s);
  }

  function esc(s){
    return String(s == null ? '' : s)
      .replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
  }

  window.SimStages = function(opts){
    injectCss();
    var $ = function(id){ return document.getElementById(id); };
    var el = {
      progress: $('stageProgress'), indicator: $('stageIndicator'), note: $('stageNote'),
      prev: $('prevStageBtn'), next: $('nextStageBtn'), reset: $('resetStageBtn'),
      add: $('addStageBtn'), list: $('stageList'), clear: $('clearStagesBtn')
    };
    var emptyText = opts.emptyText || 'No stages yet — set the simulator below and click “+ Add Stage.”';
    var newLabel = opts.newLabel || function(n){ return 'Stage '+n; };
    var stages = load();
    var idx = 0;

    function load(){
      try{
        var raw = localStorage.getItem(opts.storageKey);
        var p = raw ? JSON.parse(raw) : [];
        if (!Array.isArray(p)) return [];
        // Keep only usable entries; give any missing label a default.
        return p.filter(function(s){ return s && typeof s === 'object'; })
                .map(function(s, i){
                  if (typeof s.label !== 'string') s.label = 'Stage '+(i+1);
                  if (typeof s.note !== 'string') s.note = '';
                  return s;
                });
      }catch(e){ return []; }
    }
    function save(){
      try{ localStorage.setItem(opts.storageKey, JSON.stringify(stages)); }catch(e){ /* storage full or blocked */ }
    }

    function summaryOf(s){
      try{ return opts.summary(s) || ''; }catch(e){ return '(settings could not be read)'; }
    }

    function refresh(){
      if (!stages.length){
        el.progress.textContent = '';
        el.indicator.textContent = emptyText;
        el.note.textContent = '';
        el.prev.disabled = el.next.disabled = el.reset.disabled = true;
        el.clear.disabled = true;
        markCurrent();
        return;
      }
      if (idx >= stages.length) idx = stages.length - 1;
      if (idx < 0) idx = 0;
      var s = stages[idx];
      el.progress.textContent = 'Stage '+(idx+1)+' of '+stages.length;
      el.indicator.textContent = s.label;
      el.note.textContent = s.note || '';
      el.prev.disabled = idx <= 0;
      el.next.disabled = idx >= stages.length - 1;
      el.reset.disabled = false;
      el.clear.disabled = false;
      markCurrent();
    }
    function markCurrent(){
      var rows = el.list.children;
      for (var i = 0; i < rows.length; i++){
        rows[i].classList.toggle('current', i === idx && stages.length > 0);
      }
    }

    function go(i){
      if (i < 0 || i >= stages.length) return;
      idx = i;
      try{ opts.apply(stages[i]); }
      catch(e){ if (window.console) console.error('Stage '+(i+1)+' could not be applied', e); }
      refresh();
    }

    function render(){
      el.list.innerHTML = '';
      stages.forEach(function(s, i){
        var row = document.createElement('div');
        row.className = 'stage-row';
        row.innerHTML =
          '<span class="stage-row-num">'+(i+1)+'</span>'+
          '<div class="stage-row-fields">'+
            '<input type="text" class="stage-row-label" value="'+esc(s.label)+'">'+
            '<div class="stage-row-summary">'+esc(summaryOf(s))+'</div>'+
            '<textarea class="stage-row-note" placeholder="Facilitator note (optional)">'+esc(s.note)+'</textarea>'+
          '</div>'+
          '<div class="stage-row-btns">'+
            '<button type="button" class="mv-up" title="Move up">↑</button>'+
            '<button type="button" class="mv-down" title="Move down">↓</button>'+
            '<button type="button" class="rm" title="Remove stage">✕</button>'+
          '</div>';
        row.querySelector('.stage-row-label').addEventListener('input', function(e){ s.label = e.target.value; save(); refresh(); });
        row.querySelector('.stage-row-note').addEventListener('input', function(e){ s.note = e.target.value; save(); refresh(); });
        row.querySelector('.mv-up').addEventListener('click', function(){ move(i, -1); });
        row.querySelector('.mv-down').addEventListener('click', function(){ move(i, 1); });
        row.querySelector('.rm').addEventListener('click', function(){ remove(i); });
        el.list.appendChild(row);
      });
      refresh();
    }

    function add(){
      var snap = opts.capture() || {};
      var s = { label: newLabel(stages.length + 1), note: '' };
      Object.keys(snap).forEach(function(k){ if (k !== 'label' && k !== 'note') s[k] = snap[k]; });
      stages.push(s);
      if (stages.length === 1) idx = 0;
      save(); render();
    }
    function move(i, d){
      var j = i + d;
      if (j < 0 || j >= stages.length) return;
      var t = stages[i]; stages[i] = stages[j]; stages[j] = t;
      if (idx === i) idx = j; else if (idx === j) idx = i;
      save(); render();
    }
    function remove(i){
      stages.splice(i, 1);
      if (i < idx) idx--;
      save(); render();
    }
    function clearAll(){
      if (!stages.length) return;
      if (!confirm('Remove all '+stages.length+' stage'+(stages.length === 1 ? '' : 's')+'? This cannot be undone.')) return;
      stages = []; idx = 0;
      save(); render();
    }

    el.prev.addEventListener('click', function(){ go(idx - 1); });
    el.next.addEventListener('click', function(){ go(idx + 1); });
    el.reset.addEventListener('click', function(){ go(0); });
    el.add.addEventListener('click', add);
    el.clear.addEventListener('click', clearAll);
    render();

    return {
      list: function(){ return stages.slice(); },
      current: function(){ return idx; },
      go: go,
      render: render
    };
  };
})();
