/* Logic Lab — UI layer. Builds the DOM, paints the four section views
 * (truth table / DPLL search tree / resolution derivation / Wumpus cave) on
 * one canvas, replays the solver trace event by event and keeps everything
 * bilingual (fa/rtl default, en/ltr toggle). Depends only on LabCore and the
 * embedded meta. */
(function (global) {
  'use strict';

  /* ---------------- tiny runtime ---------------- */
  var meta = global.LAB_META;
  var LANG_KEY = meta.slug + ':lang', THEME_KEY = meta.slug + ':theme', SET_KEY = meta.slug + ':settings';
  var lang = 'fa';
  var strings = {};

  function t(key, params) {
    var s = (strings[lang] && strings[lang][key] !== undefined) ? strings[lang][key] : key;
    if (params) {
      Object.keys(params).forEach(function (k) {
        s = s.split('{' + k + '}').join(String(params[k]));
      });
    }
    return s;
  }
  function store(k, v) {
    try { if (v === undefined) { return JSON.parse(localStorage.getItem(k)); } localStorage.setItem(k, JSON.stringify(v)); } catch (e) { return null; }
  }
  function el(tag, attrs, children) {
    var node = document.createElement(tag);
    if (attrs) {
      Object.keys(attrs).forEach(function (k) {
        if (k === 'class') { node.className = attrs[k]; }
        else if (k === 'text') { node.textContent = attrs[k]; }
        else if (k.indexOf('on') === 0) { node.addEventListener(k.slice(2), attrs[k]); }
        else if (attrs[k] !== null && attrs[k] !== undefined) { node.setAttribute(k, attrs[k]); }
      });
    }
    (children || []).forEach(function (c) {
      if (c === null || c === undefined) { return; }
      node.appendChild(typeof c === 'string' ? document.createTextNode(c) : c);
    });
    return node;
  }
  function seg(options, getValue, setValue) {
    var wrap = el('div', { class: 'seg' });
    var btns = options.map(function (opt) {
      var b = el('button', {
        type: 'button', text: opt.label, 'aria-pressed': String(opt.value === getValue()),
        onclick: function () { setValue(opt.value); btns.forEach(function (x) { x.setAttribute('aria-pressed', String(x === b)); }); }
      });
      return b;
    });
    btns.forEach(function (b) { wrap.appendChild(b); });
    return wrap;
  }

  /* ---------------- state ---------------- */
  var S = {
    view: meta.defaultView, instance: meta.defaultInstance, method: meta.defaultMethod, speed: meta.defaultSpeed
  };
  function saveSettings() {
    store(SET_KEY, { view: S.view, instance: S.instance, method: S.method });
  }
  function instanceKeys(view) {
    if (view === 'table') { return Object.keys(global.LabCore.formulas); }
    if (view === 'sat') { return Object.keys(global.LabCore.satInstances); }
    if (view === 'entail') { return Object.keys(global.LabCore.entailInstances); }
    return Object.keys(global.LabCore.wumpusWorlds);
  }
  function familyOf() {
    if (S.view === 'wumpus') { return 'wumpus'; }
    if (S.method === 'resolution') { return 'clauses'; }
    if (S.method === 'tt') { return 'table'; }
    return 'tree';
  }

  var run = null;      // {trace, result, cursor, playing, finished, family, st, problem}
  var canvas = null, ctx = null, timer = null, playBtn = null;

  function freshReplay() {
    var fam = familyOf();
    var st;
    if (fam === 'table') {
      st = { rows: [], current: -1, verdict: null, counterRow: -1, entail: S.view === 'entail' };
    } else if (fam === 'tree') {
      st = { nodes: [], currentId: -1, nextId: 0, assign: {}, phaseIdx: 0, phases: [], modelFound: false, unsat: false };
    } else if (fam === 'clauses') {
      st = { clauses: [], nextY: 0, recent: null, skip: null, empty: false, saturated: false };
    } else {
      st = {
        pos: 0, visited: {}, breeze: {}, stench: {}, know: null, trail: [],
        gold: true, wumpusDead: false, wumpusAt: -1, grabbed: false, climbed: false, score: null
      };
    }
    return { fam: fam, st: st };
  }

  function currentScenario() {
    return { view: S.view, instance: S.instance, method: S.method, budget: 50000, maxSteps: 10000 };
  }

  function resetRun() {
    if (timer) { clearInterval(timer); timer = null; }
    var rep = freshReplay();
    run = {
      trace: [], result: null, cursor: 0, playing: false, finished: false,
      fam: rep.fam, st: rep.st, problem: problemInfo()
    };
    if (canvas) { canvas.removeAttribute('data-done'); }
    if (playBtn) { playBtn.textContent = t('solve'); playBtn.setAttribute('aria-pressed', 'false'); }
  }

  function problemInfo() {
    var C = global.LabCore;
    if (S.view === 'table') {
      var src = C.formulas[S.instance];
      return { kind: 'table', src: src, vars: C.varsOf(C.parse(src)) };
    }
    if (S.view === 'sat') {
      var src2 = C.satInstances[S.instance];
      return { kind: 'sat', src: src2, vars: C.varsOf(C.parse(src2)), clauses: C.toCNF(src2) };
    }
    if (S.view === 'entail') {
      var inst = C.entailInstances[S.instance];
      var pv = [];
      inst.premises.forEach(function (p) { pv = pv.concat(C.varsOf(C.parse(p))); });
      var all = pv.concat(C.varsOf(C.parse(inst.conclusion)));
      var uniq = {};
      all.forEach(function (v) { uniq[v] = true; });
      return { kind: 'entail', inst: inst, vars: Object.keys(uniq).sort() };
    }
    return { kind: 'wumpus', world: C.worldOf(S.instance) };
  }

  /* ---------------- stats & log ---------------- */
  var chips = {};
  var CHIP_SETS = {
    table: {
      tt: [['status', 'stats.status'], ['rows', 'stats.rows'], ['models', 'stats.models'], ['events', 'stats.events']],
      search: [['status', 'stats.status'], ['decisions', 'stats.decisions'], ['propagations', 'stats.propagations'],
               ['pures', 'stats.pures'], ['conflicts', 'stats.conflicts'], ['backtracks', 'stats.backtracks'], ['events', 'stats.events']]
    },
    entail: {
      tt: [['status', 'stats.status'], ['rows', 'stats.rows'], ['counterexamples', 'stats.counterexamples'], ['events', 'stats.events']],
      resolution: [['status', 'stats.status'], ['clauses', 'stats.clauses'], ['resolvents', 'stats.resolvents'],
                   ['attempts', 'stats.attempts'], ['length', 'stats.length'], ['events', 'stats.events']]
    },
    wumpus: [['status', 'stats.status'], ['moves', 'stats.moves'], ['cells', 'stats.cells'],
             ['inferences', 'stats.inferences'], ['models', 'stats.models'], ['shot', 'stats.shot'],
             ['score', 'stats.score'], ['events', 'stats.events']]
  };
  function chipSet() {
    if (S.view === 'wumpus') { return CHIP_SETS.wumpus; }
    if (S.view === 'entail') { return CHIP_SETS.entail[S.method === 'tt' ? 'tt' : 'resolution']; }
    return CHIP_SETS.table[S.method === 'tt' ? 'tt' : 'search'];
  }
  function setChip(id, val, cls) {
    if (!chips[id]) { return; }
    chips[id].textContent = String(val);
    chips[id].className = cls || '';
  }

  var logEl = null, logLines = [];
  function addLog(text, cls) {
    logLines.push({ text: text, cls: cls || '' });
    if (logLines.length > 9) { logLines.shift(); }
    logEl.innerHTML = '';
    logLines.forEach(function (l) { logEl.appendChild(el('div', { class: l.cls, text: l.text })); });
    logEl.scrollTop = logEl.scrollHeight;
  }
  var lastLogOp = null;

  function fmtBits(bits) { return bits.join(' '); }
  function fmtClause(clause) {
    return clause.map(function (l) { return l.charAt(0) === '~' ? '¬' + l.slice(1) : l; }).join(' ∨ ');
  }
  function fmtModel(model) {
    var vs = Object.keys(model).sort();
    return vs.map(function (v) { return v + '=' + model[v]; }).join(', ');
  }
  function fmtCell(idx) { return '(' + (idx % 4) + ',' + Math.floor(idx / 4) + ')'; }
  function fmtVal(v) { return v === 1 ? '⊤' : '⊥'; }

  function logEvent(ev) {
    var cls = '', text = '';
    switch (ev.op) {
      case 'row': return;  // rows are drawn, not logged
      case 'verdict':
        if (S.view === 'entail') {
          text = t('status.entailed');
          cls = 'ok';
        } else {
          var verd = ev.valid ? 'status.valid' : (ev.satisfiable ? 'status.contingent' : 'status.unsat');
          text = t('log.verdict', { models: ev.models, rows: Math.pow(2, (run.problem.vars || []).length), verdict: t(verd) });
          cls = ev.valid ? 'ok' : (ev.satisfiable ? '' : 'bad');
        }
        break;
      case 'counterexample': text = t('log.counterexample', { bits: fmtBits(ev.bits) }); cls = 'bad'; break;
      case 'branch': text = t('log.branch', { var: ev.var, val: fmtVal(ev.val) }); cls = 'ev'; break;
      case 'propagate': text = t('log.propagate', { clause: fmtClause(ev.clause), var: ev.var, val: fmtVal(ev.val) }); cls = 'ev'; break;
      case 'pure': text = t('log.pure', { var: ev.var, val: fmtVal(ev.val) }); cls = 'ev'; break;
      case 'flip': text = t('log.flip', { var: ev.var, val: fmtVal(ev.val) }); cls = 'warn'; break;
      case 'conflict': text = t('log.conflict', { clause: fmtClause(ev.clause) }); cls = 'bad'; break;
      case 'back': text = t('log.back', { var: ev.var }); break;
      case 'model': text = t('log.model', { model: fmtModel(ev.model) }); cls = 'ok'; break;
      case 'unsat': text = t('log.unsat'); cls = 'bad'; break;
      case 'phase': text = t('log.phase', { which: ev.which === 'phi' ? 'φ' : '¬φ' }); break;
      case 'init': text = t('log.init', { n: ev.clauses.length }); break;
      case 'add': text = t('log.add', { i: ev.i, j: ev.j, clause: fmtClause(ev.clause) }); cls = 'ev'; break;
      case 'taut': text = t('log.taut', { i: ev.i, j: ev.j }); break;
      case 'dup': text = t('log.dup', { i: ev.i, j: ev.j }); break;
      case 'empty': text = t('log.empty', { i: ev.i, j: ev.j }); cls = 'ok'; break;
      case 'saturate': text = t('log.saturate'); cls = 'warn'; break;
      case 'move': text = t('log.move', { from: fmtCell(ev.from), to: fmtCell(ev.to) }); cls = 'ev'; break;
      case 'perceive': {
        var parts = [];
        if (ev.breeze) { parts.push(t('w.breeze')); }
        if (ev.stench) { parts.push(t('w.stench')); }
        if (ev.glitter) { parts.push(t('w.glitter')); }
        if (!parts.length) { parts.push(t('w.calm')); }
        text = t('log.perceive', { at: fmtCell(ev.at), percepts: parts.join(lang === 'fa' ? '، ' : ', ') });
        break;
      }
      case 'infer':
        text = ev.proven !== -1 ? t('log.inferproven', { models: ev.models }) : t('log.infer', { models: ev.models });
        break;
      case 'shoot': text = t('log.shoot', { target: fmtCell(ev.target) }); cls = 'warn'; break;
      case 'grab': text = t('log.grab', { at: fmtCell(ev.at) }); cls = 'ok'; break;
      case 'stuck': text = t('log.stuck'); cls = 'warn'; break;
      case 'climb':
        text = t('log.climb', { gold: ev.gold ? t('cmp.yes') : t('cmp.no'), score: ev.score });
        cls = ev.gold ? 'ok' : 'warn';
        break;
      case 'cap': text = t('log.cap'); cls = 'warn'; break;
      default: return;
    }
    if (ev.op === 'back' || ev.op === 'taut' || ev.op === 'dup' || ev.op === 'move') {
      if (lastLogOp === ev.op) { return; }
    }
    lastLogOp = ev.op;
    addLog(text, cls);
  }

  /* ---------------- trace application ---------------- */
  function applyEvent(ev) {
    var st = run.st;
    switch (run.fam) {
      case 'table':
        if (ev.op === 'row') {
          st.rows.push({ i: ev.i, bits: ev.bits, v: ev.v, prem: ev.prem, c: ev.c });
          st.current = st.rows.length - 1;
        } else if (ev.op === 'verdict') { st.verdict = ev; }
        else if (ev.op === 'counterexample') { st.counterRow = st.rows.length - 1; st.verdict = { entailed: false }; }
        else if (ev.op === 'cap') { st.verdict = { capped: true }; }
        break;
      case 'tree': {
        if (ev.op === 'branch' || ev.op === 'propagate' || ev.op === 'pure') {
          var node = {
            id: st.nextId++, parent: st.currentId, var: ev.var, val: ev.val,
            kind: ev.op, depth: 0, phase: st.phaseIdx, status: 'active', clause: ev.clause || null
          };
          if (st.currentId !== -1) {
            var pn = st.nodes[st.currentId];
            node.depth = pn.depth + 1;
          }
          st.nodes.push(node);
          st.currentId = node.id;
          st.assign[ev.var] = ev.val;
        } else if (ev.op === 'flip') {
          // go back to the parent of the flipped decision, then branch again
          var parentId = st.currentId;   // 'back' events already walked up to it
          var n2 = { id: st.nextId++, parent: parentId, var: ev.var, val: ev.val, kind: 'branch', phase: st.phaseIdx, depth: parentId === -1 ? 0 : st.nodes[parentId].depth + 1, status: 'active' };
          st.nodes.push(n2);
          st.currentId = n2.id;
          st.assign[ev.var] = ev.val;
        } else if (ev.op === 'back') {
          delete st.assign[ev.var];
          if (st.currentId !== -1) {
            st.nodes[st.currentId].status = 'undone';
            st.currentId = st.nodes[st.currentId].parent;
          }
        } else if (ev.op === 'conflict') {
          if (st.currentId !== -1) {
            st.nodes[st.currentId].status = 'conflict';
            st.nodes[st.currentId].conflictClause = ev.clause;
          }
        } else if (ev.op === 'model') {
          if (st.currentId !== -1) { st.nodes[st.currentId].status = 'model'; }
          st.modelFound = true;
        } else if (ev.op === 'unsat') { st.unsat = true; }
        else if (ev.op === 'phase') {
          st.phases.push({ at: st.nodes.length, which: ev.which, sat: ev.sat });
          st.phaseIdx += 1;
          st.currentId = -1;
          st.assign = {};
        }
        break;
      }
      case 'clauses':
        if (ev.op === 'init') {
          st.clauses = ev.clauses.map(function (c) { return { lits: c, parents: null }; });
        } else if (ev.op === 'add') {
          st.clauses.push({ lits: ev.clause, parents: [ev.i, ev.j] });
          st.recent = st.clauses.length - 1;
          st.skip = null;
        } else if (ev.op === 'taut' || ev.op === 'dup') {
          st.skip = { i: ev.i, j: ev.j, op: ev.op };
        } else if (ev.op === 'empty') {
          st.clauses.push({ lits: [], parents: ev.j === -1 ? null : [ev.i, ev.j] });
          st.recent = st.clauses.length - 1;
          st.empty = true;
        } else if (ev.op === 'saturate') { st.saturated = true; }
        break;
      case 'wumpus':
        if (ev.op === 'start') { st.pos = 0; st.visited = {}; st.know = null; }
        else if (ev.op === 'move') {
          st.pos = ev.to;
          st.trail.push([ev.from, ev.to]);
        }
        else if (ev.op === 'perceive') {
          st.visited[ev.at] = true;
          st.breeze[ev.at] = ev.breeze;
          st.stench[ev.at] = ev.stench;
        }
        else if (ev.op === 'infer') {
          var know = {};
          ev.cells.forEach(function (c) { know[c.c] = c; });
          st.know = know;
          st.proven = ev.proven;
        }
        else if (ev.op === 'shoot') { st.wumpusDead = true; st.wumpusAt = ev.target; }
        else if (ev.op === 'grab') { st.grabbed = true; st.gold = true; }
        else if (ev.op === 'climb') { st.climbed = true; st.score = ev.score; }
        break;
    }
  }

  function tickMs() { return Math.max(20, Math.round(220 / parseFloat(S.speed))); }
  function eventsPerTick() { return Math.max(1, Math.ceil(run.trace.length / 180)); }

  function advance(batches) {
    var per = eventsPerTick(), applied = 0, i, ev;
    for (i = 0; i < per * batches && run.cursor < run.trace.length; i++) {
      ev = run.trace[run.cursor];
      run.cursor += 1;
      applyEvent(ev);
      logEvent(ev);
      applied += 1;
    }
    paint();
    refreshChips();
    if (run.cursor >= run.trace.length) { finishPlayback(); }
  }
  function finishPlayback() {
    if (run.finished) { return; }
    run.finished = true;
    if (timer) { clearInterval(timer); timer = null; }
    run.playing = false;
    if (canvas) { canvas.setAttribute('data-done', '1'); }
    if (playBtn) { playBtn.textContent = t('solve'); playBtn.setAttribute('aria-pressed', 'false'); }
    var resultKey = run.result.capped ? 'log.result.capped' : (run.result.solved ? 'log.result.solved' : 'log.result.unsolved');
    addLog(t('log.done', { result: t(resultKey), events: run.trace.length }),
      run.result.solved ? 'ok' : (run.result.capped ? 'warn' : 'bad'));
    if (run.trace.length >= 9500) { addLog(t('status.window'), 'warn'); }
    refreshChips();
    paint();
  }
  function stopTimer() { if (timer) { clearInterval(timer); timer = null; } }

  function beginRun() {
    stopTimer();
    var C = global.LabCore;
    var t0 = (global.performance && global.performance.now) ? global.performance.now() : Date.now();
    var result = C.runScenario(currentScenario());
    var t1 = (global.performance && global.performance.now) ? global.performance.now() : Date.now();
    result.ms = Math.max(0, Math.round(t1 - t0));
    resetRun();
    run.trace = result.trace;
    run.result = result;
    addLog(t('log.new', { method: t('m.' + S.method), instance: t('inst.' + S.instance) }));
    if (run.trace.length === 0) { finishPlayback(); return; }
    run.playing = true;
    playBtn.textContent = t('pause');
    playBtn.setAttribute('aria-pressed', 'true');
    timer = setInterval(function () { advance(1); }, tickMs());
  }
  function startSolve() {
    if (run.playing) {
      stopTimer(); run.playing = false;
      playBtn.textContent = t('solve'); playBtn.setAttribute('aria-pressed', 'false');
      return;
    }
    if (run.result && run.cursor >= run.trace.length) { beginRun(); return; }
    if (run.result) {
      run.playing = true;
      playBtn.textContent = t('pause'); playBtn.setAttribute('aria-pressed', 'true');
      timer = setInterval(function () { advance(1); }, tickMs());
      return;
    }
    beginRun();
  }
  function stepOnce() {
    if (!run.result) {
      beginRun();
      stopTimer();
      run.playing = false;
      playBtn.textContent = t('solve');
      playBtn.setAttribute('aria-pressed', 'false');
    }
    advance(1);
  }

  /* ---------------- chips refresh ---------------- */
  function statusInfo() {
    if (!run.result) {
      return run.playing ? [t('status.running'), 'warn'] : [t('status.idle'), ''];
    }
    var r = run.result;
    if (r.capped) { return [t('status.capped'), 'warn']; }
    if (S.view === 'table') {
      var res = r.result;
      if (res.valid) { return [t('status.valid'), 'ok']; }
      if (res.satisfiable) { return [t('status.contingent'), '']; }
      return [t('status.unsat'), 'bad'];
    }
    if (S.view === 'sat') { return r.result.sat ? [t('status.sat'), 'ok'] : [t('status.unsat'), 'bad']; }
    if (S.view === 'entail') { return r.result.entailed ? [t('status.entailed'), 'ok'] : [t('status.notentailed'), 'bad']; }
    return r.result.gold ? [t('status.gold'), 'ok'] : [t('status.nogold'), 'bad'];
  }
  function refreshChips() {
    if (!run) { return; }
    var set = chipSet();
    var si = statusInfo();
    setChip('status', si[0], si[1]);
    var total = run.trace.length;
    if (run.result && run.cursor >= total && run.finished) {
      var stt = run.result.stats;
      set.forEach(function (pair) {
        var id = pair[0];
        if (id === 'status' || id === 'events') { return; }
        if (id === 'score') { setChip('score', run.result.result.score !== undefined ? run.result.result.score : '—'); return; }
        if (stt[id] !== undefined) { setChip(id, stt[id]); }
      });
      setChip('events', run.cursor + '/' + total);
      return;
    }
    set.forEach(function (pair) {
      var id = pair[0];
      if (id === 'status') { return; }
      if (id === 'events') { setChip('events', run.cursor + '/' + total); return; }
      var v = liveStat(id);
      setChip(id, v === null ? '…' : v, null);
    });
  }
  function liveStat(id) {
    var st = run.st;
    if (run.fam === 'table') {
      if (id === 'rows') { return st.rows.length; }
      if (id === 'models') { return st.rows.filter(function (r) { return r.v === 1; }).length; }
      if (id === 'counterexamples') { return st.rows.filter(function (r) { return r.prem === 1 && r.c === 0; }).length; }
    } else if (run.fam === 'tree') {
      var count = 0;
      st.nodes.forEach(function (n) {
        if (id === 'decisions' && n.kind === 'branch') { count++; }
        else if (id === 'propagations' && n.kind === 'propagate') { count++; }
        else if (id === 'pures' && n.kind === 'pure') { count++; }
      });
      if (id === 'conflicts') { return null; }
      if (id === 'backtracks') { return null; }
      return count;
    } else if (run.fam === 'clauses') {
      if (id === 'clauses') { return st.clauses.filter(function (c) { return c.parents === null; }).length; }
      if (id === 'resolvents') { return st.clauses.filter(function (c) { return c.parents !== null; }).length; }
      if (id === 'length') { return st.empty ? st.clauses.filter(function (c) { return c.parents !== null; }).length : null; }
      if (id === 'attempts') { return null; }
    } else {
      if (id === 'moves') { return st.trail.length; }
      if (id === 'cells') { var n = 0; Object.keys(st.visited).forEach(function (k) { n++; }); return n; }
      if (id === 'shot') { return st.wumpusDead ? 1 : 0; }
      if (id === 'score') { return st.score === null ? '—' : st.score; }
      if (id === 'inferences' || id === 'models') { return null; }
    }
    return null;
  }

  /* ---------------- canvas ---------------- */
  function cssVar(name, fallback) {
    var v = getComputedStyle(document.documentElement).getPropertyValue(name).trim();
    return v || fallback;
  }
  function computeSize() {
    if (!canvas) { return; }
    var box = canvas.parentElement.getBoundingClientRect();
    var w = Math.max(280, Math.floor(box.width - 2));
    var h;
    if (run.fam === 'wumpus') { h = Math.min(Math.max(w, 380), 560); }
    else if (run.fam === 'table') { h = Math.min(Math.max(w * 0.62, 320), 520); }
    else { h = Math.min(Math.max(w * 0.66, 340), 540); }
    var dpr = global.devicePixelRatio || 1;
    canvas.width = w * dpr; canvas.height = h * dpr;
    canvas.style.height = h + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    canvas._w = w; canvas._h = h;
  }

  function paint() {
    if (!ctx || !run) { return; }
    ctx.direction = 'ltr';   // the document is RTL; canvas glyphs are Latin/logic
    ctx.clearRect(0, 0, canvas._w, canvas._h);
    if (run.fam === 'table') { paintTable(); }
    else if (run.fam === 'tree') { paintTree(); }
    else if (run.fam === 'clauses') { paintClauses(); }
    else { paintWumpus(); }
  }

  function fillWrapped(text, cx, cy, maxWidth, font) {
    var words = text.split(' ');
    var lines = [], cur = '';
    ctx.font = font;
    words.forEach(function (wd) {
      var tryLine = cur ? cur + ' ' + wd : wd;
      if (ctx.measureText(tryLine).width > maxWidth && cur) { lines.push(cur); cur = wd; }
      else { cur = tryLine; }
    });
    if (cur) { lines.push(cur); }
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    var lh = parseInt(font, 10) + 6 || 18;
    lines.slice(0, 4).forEach(function (ln, i) {
      ctx.fillText(ln, cx, cy + (i - (Math.min(lines.length, 4) - 1) / 2) * lh);
    });
  }

  /* ---- painter: truth table ---- */
  function paintTable() {
    var st = run.st, w = canvas._w, h = canvas._h;
    var isEntail = st.entail;
    var vars = run.problem.kind === 'entail' ? run.problem.vars : run.problem.vars;
    var nVars = vars.length;
    var cols = nVars + 1 + (isEntail ? 2 : 0);   // + result, + prem/concl
    var pad = 14;
    var headH = 30;
    var nRowsDrawn = Math.max(1, st.rows.length);
    var rowH = Math.min(30, Math.max(16, (h - headH - pad * 2 - 22) / nRowsDrawn));
    var labelW = 44;
    var colW = Math.min(64, (w - pad * 2 - labelW) / cols);
    var tableW = labelW + colW * cols;
    var offX = (w - tableW) / 2;
    var tableH = rowH * nRowsDrawn;
    var offY = headH + Math.max(0, (h - headH - pad - 22 - tableH) / 2);

    var line = cssVar('--line', '#dfe1ea'), text = cssVar('--text', '#1c2030');
    var muted = cssVar('--muted', '#5b6172'), accent = cssVar('--accent', '#0d9488');
    var cellBg = cssVar('--panel-2', '#f0f1f6'), bad = cssVar('--bad', '#dc2626');

    // header
    ctx.font = '700 12px ' + cssVar('--mono', 'monospace');
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.fillStyle = muted;
    ctx.fillText('#', offX + labelW / 2, headH / 2 + 2);
    for (var c = 0; c < nVars; c++) {
      ctx.fillStyle = text;
      ctx.fillText(vars[c], offX + labelW + (c + 0.5) * colW, headH / 2 + 2);
    }
    if (isEntail) {
      ctx.fillStyle = accent; ctx.fillText('Γ', offX + labelW + (nVars + 0.5) * colW, headH / 2 + 2);
      ctx.fillStyle = text; ctx.fillText('φ', offX + labelW + (nVars + 1.5) * colW, headH / 2 + 2);
    } else {
      ctx.fillStyle = accent; ctx.fillText('φ', offX + labelW + (nVars + 0.5) * colW, headH / 2 + 2);
    }

    // rows (windowed)
    var rows = st.rows;
    var maxRows = Math.max(1, Math.floor((h - offY - pad) / rowH));
    var windowStart = 0, ellipsis = false;
    if (rows.length > maxRows) {
      windowStart = rows.length - maxRows + 1;
      ellipsis = true;
    }
    ctx.strokeStyle = line; ctx.lineWidth = 1;
    var startIdx = windowStart - (ellipsis ? 1 : 0);
    for (var r = 0; r < rows.length; r++) {
      if (r < windowStart && ellipsis) { continue; }
      var row = rows[r];
      var yRow = offY + (r - startIdx) * rowH;
      var isCounter = isEntail && row.prem === 1 && row.c === 0;
      var isModel = !isEntail && row.v === 1;
      if (isCounter) {
        ctx.fillStyle = bad; ctx.globalAlpha = 0.14;
        ctx.fillRect(offX, yRow, tableW, rowH - 2);
        ctx.globalAlpha = 1;
      } else if (isModel) {
        ctx.fillStyle = accent; ctx.globalAlpha = 0.10;
        ctx.fillRect(offX, yRow, tableW, rowH - 2);
        ctx.globalAlpha = 1;
      }
      ctx.fillStyle = muted;
      ctx.font = '11px ' + cssVar('--mono', 'monospace');
      ctx.fillText(String(row.i), offX + labelW / 2, yRow + rowH / 2);
      for (c = 0; c < nVars; c++) {
        ctx.fillStyle = row.bits[c] ? text : muted;
        ctx.fillText(row.bits[c] ? '1' : '0', offX + labelW + (c + 0.5) * colW, yRow + rowH / 2);
      }
      if (isEntail) {
        ctx.fillStyle = row.prem ? accent : muted;
        ctx.fillText(row.prem ? '1' : '·', offX + labelW + (nVars + 0.5) * colW, yRow + rowH / 2);
        ctx.fillStyle = row.c ? accent : muted;
        ctx.fillText(row.c ? '1' : '0', offX + labelW + (nVars + 1.5) * colW, yRow + rowH / 2);
      } else {
        ctx.fillStyle = row.v ? accent : muted;
        ctx.font = '700 11px ' + cssVar('--mono', 'monospace');
        ctx.fillText(row.v ? '1' : '0', offX + labelW + (nVars + 0.5) * colW, yRow + rowH / 2);
      }
      if (r === st.current) {
        ctx.strokeStyle = accent; ctx.lineWidth = 2;
        ctx.strokeRect(offX + 1, yRow + 1, tableW - 2, rowH - 4);
      }
    }
    if (ellipsis) {
      ctx.fillStyle = muted;
      ctx.font = '12px ' + cssVar('--mono', 'monospace');
      ctx.fillText('⋮', offX + labelW / 2, offY + (windowStart - startIdx - 1) * rowH + rowH / 2);
    }
    // frame
    ctx.strokeStyle = line; ctx.lineWidth = 1;
    ctx.strokeRect(offX + 0.5, offY - 4, tableW - 1, tableH + 8);
    // verdict banner
    if (st.verdict) {
      var label, color;
      if (st.verdict.capped) { label = t('status.capped'); color = cssVar('--warn', '#d97706'); }
      else if (isEntail) {
        label = st.verdict.entailed === false ? t('status.notentailed') : t('status.entailed');
        color = st.verdict.entailed === false ? bad : cssVar('--ok', '#059669');
      } else if (st.verdict.valid) { label = t('status.valid'); color = cssVar('--ok', '#059669'); }
      else if (st.verdict.satisfiable) { label = t('status.contingent'); color = accent; }
      else { label = t('status.unsat'); color = bad; }
      ctx.fillStyle = color;
      ctx.font = '700 13px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center';
      ctx.fillText(label + '  ·  ' + rows.filter(function (x) { return isEntail ? (x.prem === 1 && x.c === 0) : x.v === 1; }).length + ' / ' + rows.length, w / 2, h - 11);
    }
  }

  /* ---- painter: search tree ---- */
  function paintTree() {
    var st = run.st, w = canvas._w, h = canvas._h;
    var nodes = st.nodes;
    var accent = cssVar('--accent', '#0d9488'), line = cssVar('--line', '#dfe1ea');
    var bad = cssVar('--bad', '#dc2626'), ok = cssVar('--ok', '#059669');
    var warn = cssVar('--warn', '#d97706'), muted = cssVar('--muted', '#5b6172');
    var text = cssVar('--text', '#1c2030');

    if (!nodes.length) {
      ctx.fillStyle = muted;
      fillWrapped(t('hint.editor'), w / 2, h / 2, w - 80, '13px ' + cssVar('--mono', 'monospace'));
      return;
    }

    // group nodes by phase (the table view runs phi then negphi)
    var phaseCount = st.phaseIdx + 1;
    var groups = [];
    for (var g = 0; g < phaseCount; g++) { groups.push([]); }
    nodes.forEach(function (n) {
      while (groups.length <= n.phase) { groups.push([]); }
      groups[n.phase].push(n);
    });

    // per-phase leaf-slot layout, phases stacked vertically
    var padX = 30, padTop = 44, padBottom = 26, phaseGap = 0.55;
    var maxDepthTotal = 0;
    groups.forEach(function (grp) {
      var md = 0;
      grp.forEach(function (n) { md = Math.max(md, n.depth); });
      maxDepthTotal += md;
    });
    maxDepthTotal += (groups.length - 1) * phaseGap;
    var unitY = maxDepthTotal > 0 ? (h - padTop - padBottom) / maxDepthTotal : 0;
    var yBase = padTop;
    groups.forEach(function (grp, gi) {
      var nextX = 0;
      var md = 0;
      function assign(n) {
        var kids = grp.filter(function (m) { return m.parent === n.id; });
        md = Math.max(md, n.depth);
        if (!kids.length) { n.x = nextX; nextX += 1; return n.x; }
        var xs = kids.map(assign);
        n.x = (Math.min.apply(null, xs) + Math.max.apply(null, xs)) / 2;
        return n.x;
      }
      grp.filter(function (n) { return n.parent === -1; }).forEach(assign);
      var slots = Math.max(1, nextX);
      var useOrder = slots <= 2 || grp.length <= 4;   // chains: spread by creation order
      grp.forEach(function (n, i) {
        if (useOrder) {
          n._x = padX + ((i + 0.5) / grp.length) * (w - padX * 2);
        } else {
          n._x = padX + (n.x / (slots - 1)) * (w - padX * 2);
        }
        n._y = yBase + n.depth * unitY;
        n._grpLen = grp.length;
      });
      yBase += md * unitY + phaseGap * unitY;
      // phase label + separator
      if (groups.length > 1 && gi < groups.length) {
        var ph = st.phases[gi];
        var label = ph ? (ph.which === 'phi' ? 'φ' : '¬φ') : '';
        ctx.fillStyle = muted;
        ctx.font = '700 12px ' + cssVar('--mono', 'monospace');
        ctx.textAlign = 'left';
        var ly = yBase - phaseGap * unitY / 2;
        if (gi < groups.length - 1) {
          ctx.strokeStyle = line; ctx.setLineDash([4, 4]); ctx.lineWidth = 1;
          ctx.beginPath(); ctx.moveTo(10, ly); ctx.lineTo(w - 10, ly); ctx.stroke();
          ctx.setLineDash([]);
        }
        if (label) { ctx.fillText(label, 12, ly - 8); }
      }
    });

    // current assignment header
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    var assignKeys = Object.keys(st.assign).sort();
    if (assignKeys.length) {
      ctx.font = '700 11.5px ' + cssVar('--mono', 'monospace');
      var gap = 58;
      var startX = w / 2 - (assignKeys.length - 1) * gap / 2;
      assignKeys.forEach(function (v, i) {
        var x = startX + i * gap;
        ctx.fillStyle = muted; ctx.fillText(v, x - 9, 14);
        ctx.fillStyle = st.assign[v] ? ok : bad;
        ctx.fillText(st.assign[v] ? '1' : '0', x + 9, 14);
      });
    }

    // edges
    nodes.forEach(function (n) {
      if (n.parent === -1) { return; }
      var p = nodes[n.parent];
      ctx.strokeStyle = line;
      ctx.lineWidth = 1.5;
      if (n.status === 'active' || n.status === 'model') { ctx.strokeStyle = accent; }
      if (n.status === 'conflict') { ctx.strokeStyle = bad; }
      ctx.globalAlpha = (n.status === 'undone') ? 0.45 : 1;
      ctx.beginPath();
      ctx.moveTo(p._x, p._y);
      ctx.lineTo(n._x, n._y);
      ctx.stroke();
      ctx.globalAlpha = 1;
    });

    // nodes
    nodes.forEach(function (n) {
      var x = n._x, y = n._y;
      var r = n.kind === 'branch' ? 8 : (n.kind === 'pure' ? 7 : 6);
      var fill = accent, stroke = accent;
      if (n.kind === 'propagate') { fill = ok; stroke = ok; }
      if (n.kind === 'pure') { fill = warn; stroke = warn; }
      if (n.status === 'conflict') { fill = bad; stroke = bad; }
      if (n.status === 'model') { fill = ok; stroke = ok; }
      ctx.globalAlpha = (n.status === 'undone') ? 0.4 : 1;
      if (n.status === 'conflict') {
        ctx.strokeStyle = bad; ctx.lineWidth = 2.5;
        ctx.beginPath();
        ctx.moveTo(x - r, y - r); ctx.lineTo(x + r, y + r);
        ctx.moveTo(x + r, y - r); ctx.lineTo(x - r, y + r);
        ctx.stroke();
      } else {
        ctx.beginPath();
        ctx.arc(x, y, r, 0, Math.PI * 2);
        ctx.fillStyle = n.status === 'undone' ? cssVar('--panel-2', '#f0f1f6') : fill;
        ctx.fill();
        ctx.strokeStyle = stroke; ctx.lineWidth = 1.6;
        ctx.stroke();
      }
      if (n.status === 'model') {
        ctx.beginPath(); ctx.arc(x, y, r + 4, 0, Math.PI * 2);
        ctx.strokeStyle = ok; ctx.lineWidth = 2; ctx.stroke();
      }
      if ((n._grpLen || 0) <= 40) {
        ctx.fillStyle = text; ctx.globalAlpha = (n.status === 'undone') ? 0.4 : 0.9;
        ctx.font = '10px ' + cssVar('--mono', 'monospace');
        ctx.fillText(n.var, x, y + r + 9);
        ctx.globalAlpha = 1;
      }
      if (n.id === st.currentId) {
        ctx.beginPath(); ctx.arc(x, y, r + 5, 0, Math.PI * 2);
        ctx.strokeStyle = accent; ctx.lineWidth = 2; ctx.setLineDash([3, 3]);
        ctx.stroke(); ctx.setLineDash([]);
      }
    });

    // footer verdict
    var footer = '';
    if (st.modelFound) { footer = 'SAT — model'; ctx.fillStyle = ok; }
    else if (st.unsat) { footer = 'UNSAT'; ctx.fillStyle = bad; }
    if (footer) {
      ctx.font = '700 12px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center';
      ctx.fillText(footer, w / 2, h - 10);
    }
  }

  /* ---- painter: resolution clauses ---- */
  function paintClauses() {
    var st = run.st, w = canvas._w, h = canvas._h;
    var clauses = st.clauses;
    var accent = cssVar('--accent', '#0d9488'), line = cssVar('--line', '#dfe1ea');
    var bad = cssVar('--bad', '#dc2626'), ok = cssVar('--ok', '#059669');
    var warn = cssVar('--warn', '#d97706'), muted = cssVar('--muted', '#5b6172');

    if (!clauses.length) {
      ctx.fillStyle = muted;
      fillWrapped(t('hint.editor'), w / 2, h / 2, w - 80, '13px ' + cssVar('--mono', 'monospace'));
      return;
    }

    // layout: flow of boxes, initial ones first (marked), resolvents after
    var pad = 16;
    var boxW = Math.min(132, Math.max(90, (w - pad * 2 - 18 * 3) / 4));
    var boxH = 34;
    var gapX = 18, gapY = 24;
    var perRow = Math.max(1, Math.floor((w - pad * 2) / (boxW + gapX)));
    var rowsTotal = Math.ceil(clauses.length / perRow);
    var visibleRows = Math.floor((h - pad * 2) / (boxH + gapY));
    var startRow = Math.max(0, rowsTotal - visibleRows);
    // vertically centre short derivations
    var yShift = rowsTotal < visibleRows ? ((visibleRows - rowsTotal) * (boxH + gapY)) / 2 : 0;
    var positions = [];
    clauses.forEach(function (c, i) {
      var row = Math.floor(i / perRow), col = i % perRow;
      var cols = Math.min(perRow, clauses.length - row * perRow) || perRow;
      var rowW = cols * boxW + (cols - 1) * gapX;
      positions.push({
        row: row, col: col,
        x: (w - rowW) / 2 + col * (boxW + gapX),
        y: pad + yShift + (row - startRow) * (boxH + gapY)
      });
    });

    function drawBox(i, highlight, isNew) {
      var c = clauses[i], p = positions[i];
      if (p.row < startRow) { return; }
      var isInitial = c.parents === null;
      var isEmpty = c.lits.length === 0;
      // opaque background so parent curves never show through
      ctx.fillStyle = cssVar('--panel', '#ffffff');
      if (isEmpty) { ctx.fillStyle = bad; }
      ctx.fillRect(p.x, p.y, boxW, boxH);
      if (st.recent === i || (st.skip && (st.skip.i === i || st.skip.j === i))) {
        ctx.fillStyle = warn; ctx.globalAlpha = 0.22;
        ctx.fillRect(p.x, p.y, boxW, boxH);
        ctx.globalAlpha = 1;
      }
      ctx.strokeStyle = isInitial ? line : accent;
      if (isNew) { ctx.strokeStyle = ok; ctx.lineWidth = 2.4; } else { ctx.lineWidth = 1.4; }
      ctx.beginPath();
      ctx.roundRect ? ctx.roundRect(p.x, p.y, boxW, boxH, 7) : ctx.rect(p.x, p.y, boxW, boxH);
      ctx.stroke();
      ctx.fillStyle = isEmpty ? '#ffffff' : cssVar('--text', '#1c2030');
      ctx.font = '11.5px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      var txt = isEmpty ? '⊥' : fmtClause(c.lits);
      while (ctx.measureText(txt).width > boxW - 10 && txt.length > 4) { txt = txt.slice(0, -2) + '…'; }
      ctx.fillText(txt, p.x + boxW / 2, p.y + boxH / 2);
      ctx.fillStyle = muted; ctx.font = '9.5px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'start';
      ctx.fillText(String(i), p.x + 3, p.y + 9);
    }

    // edges from parents to child (only if both visible)
    clauses.forEach(function (c, i) {
      if (!c.parents) { return; }
      var p = positions[i];
      if (p.row < startRow) { return; }
      c.parents.forEach(function (pi) {
        var pp = positions[pi];
        if (pp.row < startRow) { return; }
        ctx.strokeStyle = accent; ctx.lineWidth = 1.2;
        ctx.globalAlpha = 0.7;
        ctx.beginPath();
        ctx.moveTo(pp.x + boxW / 2, pp.y + boxH);
        ctx.bezierCurveTo(pp.x + boxW / 2, pp.y + boxH + gapY / 2, p.x + boxW / 2, p.y - gapY / 2, p.x + boxW / 2, p.y);
        ctx.stroke();
        ctx.globalAlpha = 1;
      });
    });
    clauses.forEach(function (c, i) { drawBox(i, false, st.recent === i); });

    if (startRow > 0) {
      ctx.fillStyle = muted; ctx.font = '12px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center';
      ctx.fillText('⋮ + ' + (startRow * perRow), w / 2, pad - 6);
    }
    // verdict
    var footer = '', color = muted;
    if (st.empty) { footer = '⊥ — ' + t('status.entailed'); color = ok; }
    else if (st.saturated) { footer = t('status.notentailed'); color = warn; }
    if (footer) {
      ctx.fillStyle = color; ctx.font = '700 12px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center';
      ctx.fillText(footer, w / 2, h - 10);
    }
  }

  /* ---- painter: wumpus cave ---- */
  function paintWumpus() {
    var st = run.st, w = canvas._w, h = canvas._h;
    var world = run.problem.world;
    var pad = Math.max(26, Math.min(44, w * 0.05));
    var size = Math.min(w - pad * 2, h - pad * 2);
    var offX = (w - size) / 2, offY = (h - size) / 2 + 4;
    var cell = size / 4;
    var line = cssVar('--line', '#dfe1ea'), muted = cssVar('--muted', '#5b6172');
    var accent = cssVar('--accent', '#0d9488'), text = cssVar('--text', '#1c2030');
    var bad = cssVar('--bad', '#dc2626'), ok = cssVar('--ok', '#059669');
    var warn = cssVar('--warn', '#d97706'), cellBg = cssVar('--cell', '#e9ebf3');

    // trail lines first
    ctx.strokeStyle = accent; ctx.globalAlpha = 0.35; ctx.lineWidth = 2.5;
    st.trail.forEach(function (seg) {
      var a = seg[0], b = seg[1];
      ctx.beginPath();
      ctx.moveTo(offX + (a % 4 + 0.5) * cell, offY + (Math.floor(a / 4) + 0.5) * cell);
      ctx.lineTo(offX + (b % 4 + 0.5) * cell, offY + (Math.floor(b / 4) + 0.5) * cell);
      ctx.stroke();
    });
    ctx.globalAlpha = 1;

    for (var i = 0; i < 16; i++) {
      var cx = i % 4, cy = Math.floor(i / 4);
      var x0 = offX + cx * cell, y0 = offY + cy * cell;
      var isVisited = st.visited[i] === true;
      var k = st.know ? st.know[i] : null;

      // base by knowledge state
      var fill = cellBg;
      if (isVisited) { fill = cssVar('--panel-2', '#f0f1f6'); }
      else if (k) {
        if (k.pc) { fill = bad; ctx.globalAlpha = 0.22; }
        else if (k.wc) { fill = bad; ctx.globalAlpha = 0.30; }
        else if (k.np && k.nw) { fill = ok; ctx.globalAlpha = 0.18; }
        else if (k.pit && k.wum) { fill = warn; ctx.globalAlpha = 0.25; }
        else if (k.pit) { fill = warn; ctx.globalAlpha = 0.20; }
        else if (k.wum) { fill = bad; ctx.globalAlpha = 0.16; }
        ctx.fillStyle = fill;
        ctx.fillRect(x0, y0, cell + 0.5, cell + 0.5);
        ctx.globalAlpha = 1;
        fill = null;
      } else {
        fill = cssVar('--cell-alt', '#dde0ec');
      }
      if (fill) {
        ctx.fillStyle = fill;
        ctx.fillRect(x0, y0, cell + 0.5, cell + 0.5);
      }
      ctx.strokeStyle = line; ctx.lineWidth = 1;
      ctx.strokeRect(x0 + 0.5, y0 + 0.5, cell - 1, cell - 1);

      // proven-wumpus marker
      if (k && k.wc && !st.wumpusDead) {
        ctx.fillStyle = bad;
        ctx.font = '700 ' + Math.round(cell * 0.24) + 'px ' + cssVar('--mono', 'monospace');
        ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillText('W', x0 + cell / 2, y0 + cell / 2);
      }
      // proven pit marker
      if (k && k.pc) {
        ctx.fillStyle = bad;
        ctx.font = '700 ' + Math.round(cell * 0.24) + 'px ' + cssVar('--mono', 'monospace');
        ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillText('P', x0 + cell / 2, y0 + cell / 2);
      }

      // percepts on visited cells: breeze waves / stench arcs
      if (isVisited) {
        var r = Math.max(3.5, cell * 0.045);
        if (st.breeze[i]) {
          ctx.strokeStyle = muted; ctx.lineWidth = 1.6;
          for (var bwave = 0; bwave < 3; bwave++) {
            var by = y0 + cell * 0.20 + bwave * (cell * 0.09);
            ctx.beginPath();
            ctx.moveTo(x0 + cell * 0.10, by);
            ctx.quadraticCurveTo(x0 + cell * 0.16, by - cell * 0.05, x0 + cell * 0.22, by);
            ctx.quadraticCurveTo(x0 + cell * 0.28, by + cell * 0.05, x0 + cell * 0.34, by);
            ctx.stroke();
          }
        }
        if (st.stench[i]) {
          ctx.strokeStyle = bad; ctx.lineWidth = 1.6;
          var sx = x0 + cell * 0.80, sy = y0 + cell * 0.22;
          for (var arc = 1; arc <= 3; arc++) {
            ctx.beginPath();
            ctx.arc(sx, sy, r * 0.55 + arc * (r * 0.5), -Math.PI * 0.35, Math.PI * 0.35);
            ctx.stroke();
          }
        }
      }
    }

    // gold (if not grabbed): diamond
    var goldCell = world.gold;
    if (!st.grabbed && goldCell !== -1) {
      var gx = offX + (goldCell % 4 + 0.5) * cell, gy = offY + (Math.floor(goldCell / 4) + 0.5) * cell;
      var gr = cell * 0.16;
      ctx.save();
      ctx.translate(gx, gy);
      ctx.rotate(Math.PI / 4);
      ctx.fillStyle = warn;
      ctx.fillRect(-gr, -gr, gr * 2, gr * 2);
      ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 1.5;
      ctx.strokeRect(-gr, -gr, gr * 2, gr * 2);
      ctx.restore();
    }

    // dead wumpus: skull cross
    if (st.wumpusDead && st.wumpusAt !== -1) {
      var dx = offX + (st.wumpusAt % 4 + 0.5) * cell, dy = offY + (Math.floor(st.wumpusAt / 4) + 0.5) * cell;
      var dr = cell * 0.18;
      ctx.strokeStyle = bad; ctx.lineWidth = 3;
      ctx.beginPath();
      ctx.moveTo(dx - dr, dy - dr); ctx.lineTo(dx + dr, dy + dr);
      ctx.moveTo(dx + dr, dy - dr); ctx.lineTo(dx - dr, dy + dr);
      ctx.stroke();
    }

    // agent
    var ax = offX + (st.pos % 4 + 0.5) * cell, ay = offY + (Math.floor(st.pos / 4) + 0.5) * cell;
    var ar = cell * 0.22;
    ctx.beginPath(); ctx.arc(ax, ay, ar, 0, Math.PI * 2);
    ctx.fillStyle = accent; ctx.fill();
    ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 2; ctx.stroke();
    ctx.beginPath(); ctx.arc(ax, ay, ar * 0.4, 0, Math.PI * 2);
    ctx.fillStyle = '#ffffff'; ctx.fill();
    if (st.grabbed) {
      ctx.fillStyle = warn;
      ctx.font = '700 ' + Math.round(cell * 0.16) + 'px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText('$', ax, ay - ar - cell * 0.12);
    }

    // coordinates on the edges
    ctx.fillStyle = muted;
    ctx.font = '10px ' + cssVar('--mono', 'monospace');
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    for (var c2 = 0; c2 < 4; c2++) {
      ctx.fillText(String(c2), offX + (c2 + 0.5) * cell, offY - 10);
    }
    for (var r2 = 0; r2 < 4; r2++) {
      ctx.fillText(String(r2), offX - 10, offY + (r2 + 0.5) * cell);
    }

    // entrance marker
    ctx.fillStyle = muted;
    ctx.font = '9.5px ' + cssVar('--mono', 'monospace');
    ctx.textAlign = 'center';
    ctx.fillText('⌂', offX + cell * 0.5, offY + cell * 4 + 11);

    // verdict
    if (st.climbed) {
      ctx.fillStyle = st.score !== null && st.score > 0 ? ok : warn;
      ctx.font = '700 12px ' + cssVar('--mono', 'monospace');
      ctx.textAlign = 'center';
      ctx.fillText((st.score !== null && st.score > 0 ? '★ ' : '') + t('stats.score') + ': ' + (st.score === null ? '—' : st.score), w / 2, h - 9);
    }
  }

  /* ---------------- compare ---------------- */
  function runCompare(tableHost) {
    var C = global.LabCore;
    var methods = C.methodsFor(S.view);
    var results = [];
    methods.forEach(function (m) {
      var scen = currentScenario();
      scen.method = m;
      var t0 = (global.performance && global.performance.now) ? global.performance.now() : Date.now();
      var res = C.runScenario(scen);
      var t1 = (global.performance && global.performance.now) ? global.performance.now() : Date.now();
      results.push({ method: m, res: res, ms: Math.max(0, Math.round(t1 - t0)) });
    });

    var cols;
    if (S.view === 'table') {
      cols = ['cmp.verdict', 'cmp.steps', 'cmp.time'];
    } else if (S.view === 'sat') {
      cols = ['cmp.result', 'cmp.decisions', 'cmp.propg', 'cmp.conflicts', 'cmp.time'];
    } else if (S.view === 'entail') {
      cols = ['cmp.result', 'cmp.length', 'cmp.attempts', 'cmp.time'];
    } else {
      cols = ['cmp.result', 'cmp.score', 'cmp.moves', 'cmp.shot', 'cmp.time'];
    }
    tableHost.innerHTML = '';
    var headRow = [el('th', { text: t('compare.method') })];
    cols.forEach(function (c) { headRow.push(el('th', { text: t(c) })); });
    tableHost.appendChild(el('thead', null, [el('tr', null, headRow)]));
    var body = el('tbody');
    var bestScore = null;
    results.forEach(function (r) {
      if (S.view === 'wumpus') {
        if (r.res.solved && (bestScore === null || r.res.result.score > bestScore)) { bestScore = r.res.result.score; }
      } else if (S.view === 'table' && r.res.capped !== true) {
        var stw = r.res.stats;
        var work = (stw.rows || 0) + (stw.decisions || 0) + (stw.propagations || 0) + (stw.pures || 0);
        if (bestScore === null || work < bestScore) { bestScore = work; }
      }
    });
    results.forEach(function (r) {
      var st = r.res.stats || {};
      var row, cells = [];
      if (S.view === 'table') {
        var verdictKey = r.res.capped ? 'cmp.verdict.cap'
          : (r.res.result.valid ? 'cmp.verdict.valid' : (r.res.result.satisfiable ? 'cmp.verdict.contingent' : 'cmp.verdict.unsat'));
        var steps = r.method === 'tt' ? st.rows : ((st.decisions || 0) + (st.propagations || 0) + (st.pures || 0));
        var work = r.method === 'tt' ? st.rows : ((st.decisions || 0) + (st.propagations || 0) + (st.pures || 0));
        row = el('tr', { class: (!r.res.capped && work === bestScore) ? 'best' : '' }, [
          el('td', { text: t('m.' + r.method) }),
          el('td', { class: r.res.capped ? 'st-cap' : (r.res.result.valid ? 'st-ok' : (r.res.result.satisfiable ? '' : 'st-no')), text: t(verdictKey) }),
          el('td', { class: 'num', text: String(steps) }),
          el('td', { class: 'num', text: r.ms + 'ms' })
        ]);
      } else if (S.view === 'sat') {
        var satKey = r.res.capped ? 'status.capped' : (r.res.result.sat ? 'status.sat' : 'status.unsat');
        var satCls = r.res.capped ? 'st-cap' : (r.res.result.sat ? 'st-ok' : 'st-no');
        row = el('tr', { class: '' }, [
          el('td', { text: t('m.' + r.method) }),
          el('td', { class: satCls, text: t(satKey) }),
          el('td', { class: 'num', text: String(st.decisions || 0) }),
          el('td', { class: 'num', text: String(st.propagations || 0) }),
          el('td', { class: 'num', text: String(st.conflicts || 0) }),
          el('td', { class: 'num', text: r.ms + 'ms' })
        ]);
      } else if (S.view === 'entail') {
        var entKey = r.res.result.entailed ? 'status.entailed' : 'status.notentailed';
        var entCls = r.res.result.entailed ? 'st-ok' : 'st-no';
        row = el('tr', { class: '' }, [
          el('td', { text: t('m.' + r.method) }),
          el('td', { class: entCls, text: t(entKey) }),
          el('td', { class: 'num', text: r.method === 'resolution' ? String(st.length || 0) : '—' }),
          el('td', { class: 'num', text: String(st.attempts || st.rows || 0) }),
          el('td', { class: 'num', text: r.ms + 'ms' })
        ]);
      } else {
        var goldCls = r.res.result.gold ? 'st-ok' : 'st-no';
        row = el('tr', { class: (r.res.solved && r.res.result.score === bestScore) ? 'best' : '' }, [
          el('td', { text: t('m.' + r.method) }),
          el('td', { class: goldCls, text: r.res.result.gold ? t('cmp.yes') : t('cmp.no') }),
          el('td', { class: 'num', text: String(r.res.result.score) }),
          el('td', { class: 'num', text: String(st.moves || 0) }),
          el('td', { class: 'num', text: String(st.shot || 0) }),
          el('td', { class: 'num', text: r.ms + 'ms' })
        ]);
      }
      body.appendChild(row);
    });
    tableHost.appendChild(body);
  }

  /* ---------------- info / legend / theory ---------------- */
  function infoLine() {
    var p = run.problem;
    if (S.view === 'table') { return t('info.table', { vars: p.vars.length, rows: Math.pow(2, p.vars.length) }); }
    if (S.view === 'sat') { return t('info.sat', { clauses: p.clauses.length, vars: p.vars.length, budget: 50000 }); }
    if (S.view === 'entail') {
      return t('info.entail', { premises: p.inst.premises.length, clauses: entailClauseCount(p.inst) });
    }
    return t('info.wumpus', { world: S.instance, method: t('m.' + S.method) });
  }
  function entailClauseCount(inst) {
    var raw = [];
    var C = global.LabCore;
    inst.premises.forEach(function (p) { raw = raw.concat(C.toCNF(p)); });
    var neg = C.toCNF('¬(' + C.canon(inst.conclusion) + ')');
    raw = raw.concat(neg);
    var uniq = raw.map(function (c) { return c.join('|'); });
    return new Set(uniq).size;
  }

  function legendFor() {
    if (S.view === 'wumpus') {
      return [
        ['var(--accent)', 'legend.agent'], ['color-mix(in srgb, var(--ok) 25%, transparent)', 'legend.safe'],
        ['color-mix(in srgb, var(--warn) 35%, transparent)', 'legend.pitMaybe'],
        ['color-mix(in srgb, var(--bad) 25%, transparent)', 'legend.wumpusMaybe'],
        ['var(--cell-alt)', 'legend.unknown'], ['var(--panel-2)', 'legend.visited'],
        ['var(--warn)', 'legend.gold']
      ];
    }
    if (familyOf() === 'clauses') {
      return [
        ['var(--cell)', 'legend.initial'], ['var(--accent)', 'legend.resolvent'],
        ['var(--ok)', 'legend.parents'], ['var(--bad)', 'legend.empty']
      ];
    }
    if (familyOf() === 'tree') {
      return [
        ['var(--accent)', 'legend.decision'], ['var(--ok)', 'legend.propagate'],
        ['var(--warn)', 'legend.pure'], ['var(--bad)', 'legend.conflict']
      ];
    }
    return [
      ['color-mix(in srgb, var(--accent) 20%, transparent)', 'legend.true'],
      ['var(--panel-2)', 'legend.false'], ['var(--accent)', 'legend.rowCurrent']
    ];
  }

  function theoryKeys() {
    var keys;
    if (S.view === 'table') { keys = ['logic', 'tt', 'cnf']; }
    else if (S.view === 'sat') { keys = ['cnf', 'bt', 'dpll']; }
    else if (S.view === 'entail') { keys = ['logic', 'resolution']; }
    else { keys = ['wumpus', 'enum', 'fc', 'hunt']; }
    return keys.concat(['try']);
  }

  /* ---------------- mount ---------------- */
  function setLanguage(next) {
    lang = next;
    strings = meta.i18n;
    document.documentElement.setAttribute('lang', lang === 'fa' ? 'fa' : 'en');
    document.documentElement.setAttribute('dir', lang === 'fa' ? 'rtl' : 'ltr');
    store(LANG_KEY, lang);
    buildChrome();
  }
  function setTheme(next) {
    document.documentElement.setAttribute('data-theme', next);
    store(THEME_KEY, next);
    paint();
  }

  var root;
  function buildChrome() {
    if (timer) { clearInterval(timer); timer = null; }
    root.innerHTML = '';
    if (run && run.playing) { run.playing = false; }

    // normalise state for the current view
    var C = global.LabCore;
    if (instanceKeys(S.view).indexOf(S.instance) === -1) {
      S.instance = C.defaultInstance(S.view);
    }
    if (C.methodsFor(S.view).indexOf(S.method) === -1) {
      S.method = S.view === 'wumpus' ? 'enum' : (S.view === 'entail' ? 'resolution' : 'tt');
    }

    var brand = el('div', { class: 'brand' }, [
      el('h1', { text: t('title') }), el('span', { class: 'subtitle', text: t('subtitle') })
    ]);
    var topbar = el('div', { class: 'topbar' }, [
      brand, el('span', { class: 'tag', text: t('concept') }), el('span', { class: 'spacer' }),
      el('button', { class: 'iconbtn', type: 'button', id: 'btn-lang', text: t('langSwitch'), onclick: function () { setLanguage(lang === 'fa' ? 'en' : 'fa'); } }),
      el('button', { class: 'iconbtn', type: 'button', id: 'btn-theme', text: document.documentElement.getAttribute('data-theme') === 'dark' ? t('themeLight') : t('themeDark'), onclick: function () { setTheme(document.documentElement.getAttribute('data-theme') === 'dark' ? 'light' : 'dark'); } })
    ]);

    /* ----- controls ----- */
    var viewSeg = seg(
      C.views.map(function (v) { return { value: v, label: t('prob.' + v) }; }),
      function () { return S.view; },
      function (v) { S.view = v; saveSettings(); buildChrome(); }
    );

    var instSel = el('select', { id: 'f-inst' });
    instanceKeys(S.view).forEach(function (k) {
      instSel.appendChild(el('option', { value: k, text: t('inst.' + k) }));
    });
    instSel.value = S.instance;
    instSel.addEventListener('change', function () { S.instance = instSel.value; saveSettings(); resetRun(); refreshChips(); paint(); updateFormulaBox(); });

    var methodSel = el('select', { id: 'f-method' });
    C.methodsFor(S.view).forEach(function (m) {
      methodSel.appendChild(el('option', { value: m, text: t('m.' + m) }));
    });
    methodSel.value = S.method;
    methodSel.addEventListener('change', function () { S.method = methodSel.value; saveSettings(); resetRun(); refreshChips(); paint(); refreshPseudo(); updateFormulaBox(); });

    var speedSel = el('select', { id: 'f-speed' });
    ['0.5', '1', '2', '4', '8'].forEach(function (s) { speedSel.appendChild(el('option', { value: s, text: '×' + s })); });
    speedSel.value = S.speed;
    speedSel.addEventListener('change', function () {
      S.speed = speedSel.value;
      if (run.playing) { stopTimer(); timer = setInterval(function () { advance(1); }, tickMs()); }
    });

    resetRun();

    var formulaBox = el('div', { class: 'formula', id: 'formula-box' });
    function updateFormulaBox() {
      var p = run.problem;
      if (p.kind === 'table' || p.kind === 'sat') {
        formulaBox.textContent = C.canon(p.src);
      } else if (p.kind === 'entail') {
        formulaBox.textContent = p.inst.premises.map(function (x) { return C.canon(x); }).join(' , ') + '  ⊢  ' + C.canon(p.inst.conclusion);
      } else {
        var g = p.world.grid;
        var rows = [];
        for (var r = 0; r < 4; r++) { rows.push(g.slice(r * 4, r * 4 + 4).split('').join(' ')); }
        formulaBox.textContent = rows.join('  /  ');
      }
    }
    updateFormulaBox();

    var info = el('p', { class: 'info-line', text: infoLine() });

    var legend = el('div', { class: 'legend' });
    legendFor().forEach(function (it) {
      legend.appendChild(el('span', null, [el('span', { class: 'sw', style: 'background:' + it[0] }), t(it[1])]));
    });

    var controlsBody = el('div', { class: 'body' }, [
      el('div', { class: 'field' }, [el('label', { text: t('prob.label') }), viewSeg]),
      el('div', { class: 'field' }, [el('label', { text: t('inst.label') }), instSel]),
      el('div', { class: 'field' }, [el('label', { text: t('methodLabel') }), methodSel]),
      el('div', { class: 'field' }, [el('label', { text: t('speed') }), speedSel]),
      formulaBox,
      info,
      el('div', { class: 'field' }, [el('label', { text: t('panel.legend') }), legend]),
      el('p', { class: 'hint', text: t('hint.editor') })
    ]);
    var controls = el('aside', { class: 'card' }, [el('h2', { text: t('panel.controls') }), controlsBody]);

    /* ----- stage ----- */
    canvas = el('canvas', { id: 'stage', 'aria-label': t('title') });
    ctx = canvas.getContext('2d');
    playBtn = el('button', { class: 'btn primary', type: 'button', id: 'btn-play', text: t('solve'), 'aria-pressed': 'false', onclick: startSolve });
    var stepBtn = el('button', { class: 'btn', type: 'button', id: 'btn-step', text: t('step'), onclick: stepOnce });
    var resetBtn = el('button', { class: 'btn', type: 'button', id: 'btn-new', text: t('reset'), onclick: function () { resetRun(); refreshChips(); paint(); } });

    logEl = el('div', { class: 'log' });
    chips = {};
    var chipHost = el('div', { class: 'chips' });
    chipSet().forEach(function (pair) {
      var b = el('b', { text: '—', id: 'chip-' + pair[0] });
      chips[pair[0]] = b;
      chipHost.appendChild(el('span', { class: 'chip' }, [t(pair[1]) + ': ', b]));
    });

    var pseudoPre = el('pre', { class: 'pseudo', id: 'pseudo' });
    function refreshPseudo() { pseudoPre.textContent = t('pc.' + S.method); }
    var pseudoWrap = el('div', null, [pseudoPre]);
    pseudoWrap.addEventListener('lab:repaint-pseudo', refreshPseudo);

    var cmpTable = el('table', { class: 'cmp', id: 'cmp-table' });
    var cmpBtn = el('button', { class: 'btn', type: 'button', id: 'btn-compare', text: t('compare.run'), onclick: function () { runCompare(cmpTable); } });

    var theoryInner = el('div', { class: 'inner' });
    theoryKeys().forEach(function (k) {
      theoryInner.appendChild(el('p', { text: t('theory.' + k) }));
    });
    var theory = el('details', { class: 'theory', open: true }, [
      el('summary', { text: t('theory.title') }), theoryInner
    ]);

    var stageCard = el('section', { class: 'card stage-wrap' }, [
      el('div', { class: 'stage' }, [el('div', { class: 'canvas-box' }, [canvas])]),
      chipHost,
      el('div', { class: 'transport' }, [playBtn, stepBtn, resetBtn, el('span', { class: 'kbd-hint', text: t('hint.keys') })])
    ]);

    var rightCard = el('section', { class: 'card' }, [
      el('h2', { text: t('panel.compare') }),
      el('div', { class: 'body' }, [cmpBtn, cmpTable, el('p', { class: 'cmp-note', text: t('compare.note.' + S.view) })]),
      el('h2', { text: t('panel.pseudo') }),
      el('div', { class: 'body' }, [pseudoWrap, theory])
    ]);

    var logCard = el('section', { class: 'card' }, [
      el('h2', { text: t('panel.log') }),
      el('div', { class: 'body' }, [logEl])
    ]);

    var footer = el('footer', { class: 'footer' }, [el('span', { text: t('footer') })]);

    root.appendChild(topbar);
    var main = el('div', { class: 'main' }, [controls, el('div', { class: 'stage-col' }, [stageCard, rightCard, logCard])]);
    root.appendChild(main);
    root.appendChild(footer);

    refreshPseudo();
    computeSize();
    refreshChips();
    paint();
  }

  global.LabUI = {
    mount: function (host) {
      root = host;
      strings = meta.i18n;
      var savedLang = store(LANG_KEY);
      lang = (savedLang === 'en' || savedLang === 'fa') ? savedLang : 'fa';
      var savedTheme = store(THEME_KEY);
      document.documentElement.setAttribute('data-theme', savedTheme === 'light' || savedTheme === 'dark' ? savedTheme : (global.matchMedia && global.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'));
      document.documentElement.setAttribute('lang', lang === 'fa' ? 'fa' : 'en');
      document.documentElement.setAttribute('dir', lang === 'fa' ? 'rtl' : 'ltr');
      var saved = store(SET_KEY);
      if (saved && saved.view) {
        S.view = saved.view;
        S.instance = saved.instance || S.instance;
        S.method = saved.method || S.method;
      }
      buildChrome();

      global.addEventListener('keydown', function (e) {
        var tag = (e.target && e.target.tagName) || '';
        if (tag === 'INPUT' || tag === 'SELECT' || tag === 'TEXTAREA') { return; }
        if (e.code === 'Space') { e.preventDefault(); startSolve(); }
        else if (e.key === 's' || e.key === 'S') { stepOnce(); }
        else if (e.key === 'n' || e.key === 'N') { resetRun(); refreshChips(); paint(); }
        else if (e.key === '1') { S.view = 'table'; saveSettings(); buildChrome(); }
        else if (e.key === '2') { S.view = 'sat'; saveSettings(); buildChrome(); }
        else if (e.key === '3') { S.view = 'entail'; saveSettings(); buildChrome(); }
        else if (e.key === '4') { S.view = 'wumpus'; saveSettings(); buildChrome(); }
      });
      global.addEventListener('resize', function () { computeSize(); paint(); });
    }
  };
})(typeof window !== 'undefined' ? window : globalThis);
