/* Logic Lab — pure algorithm core.
 * Contract: no DOM, no network, no clock, no Math.random. Determinism is what
 * allows the JS/Python cross-validation to be exact. The same file is loaded
 * by the page and executed by node:test (tests/js) and scripts/tools.py cross.
 *
 * A line-by-line mirror of python/ai_lab_logic/logic.py: same tokeniser, same
 * CNF normalisation order, same clause scans, same BFS neighbour order.
 *
 * Views:
 *   table  — truth-table exploration of a curated formula (methods: tt, bt, dpll)
 *   sat    — satisfiability of a curated formula        (methods: tt, bt, dpll)
 *   entail — premises ⊢ conclusion by refutation        (methods: tt, resolution)
 *   wumpus — a logical agent exploring the Wumpus cave  (methods: enum, fc)
 *
 * The solvers emit a trace of events that the UI replays step by step; every
 * state change is explicit, so replaying the trace reproduces the run exactly.
 */
(function (global) {
  'use strict';

  var VIEWS = ['table', 'sat', 'entail', 'wumpus'];
  var METHODS = {
    table: ['tt', 'bt', 'dpll'],
    sat: ['tt', 'bt', 'dpll'],
    entail: ['tt', 'resolution'],
    wumpus: ['enum', 'fc']
  };

  /* =================== curated instances =================== */
  var FORMULAS = {
    t1: '(P ∧ (P → Q)) → Q',
    t2: '¬(P ∧ Q) ↔ (¬P ∨ ¬Q)',
    t3: '(P ∧ (Q ∨ R)) ↔ ((P ∧ Q) ∨ (P ∧ R))',
    t4: '(P → Q) ∨ (Q → P)',
    t5: '(P ∨ Q) ∧ ¬P ∧ ¬Q',
    t6: '(P ∨ Q) ∧ (¬P ∨ ¬Q)',
    t7: '(P ↔ Q) ∧ (¬P ↔ R)',
    t8: '((P → Q) ∧ (Q → R)) → (P → R)'
  };

  var SAT_INSTANCES = {
    s1: 'P ∧ ¬P',
    s2: '(A1 → A2) ∧ (A2 → A3) ∧ (A3 → A4) ∧ (A4 → A5) ∧ A1',
    s3: '((P11 ∨ P12) ∧ (P21 ∨ P22) ∧ (P31 ∨ P32) ∧ (¬P11 ∨ ¬P21) ∧ (¬P11 ∨ ¬P31) ∧ (¬P21 ∨ ¬P31) ∧ (¬P12 ∨ ¬P22) ∧ (¬P12 ∨ ¬P32) ∧ (¬P22 ∨ ¬P32))',
    s4: '((P11 ∨ P12 ∨ P13) ∧ (P21 ∨ P22 ∨ P23) ∧ (P31 ∨ P32 ∨ P33) ∧ (P41 ∨ P42 ∨ P43) ∧ (¬P11 ∨ ¬P21) ∧ (¬P11 ∨ ¬P31) ∧ (¬P11 ∨ ¬P41) ∧ (¬P21 ∨ ¬P31) ∧ (¬P21 ∨ ¬P41) ∧ (¬P31 ∨ ¬P41) ∧ (¬P12 ∨ ¬P22) ∧ (¬P12 ∨ ¬P32) ∧ (¬P12 ∨ ¬P42) ∧ (¬P22 ∨ ¬P32) ∧ (¬P22 ∨ ¬P42) ∧ (¬P32 ∨ ¬P42) ∧ (¬P13 ∨ ¬P23) ∧ (¬P13 ∨ ¬P33) ∧ (¬P13 ∨ ¬P43) ∧ (¬P23 ∨ ¬P33) ∧ (¬P23 ∨ ¬P43) ∧ (¬P33 ∨ ¬P43))',
    s5: '(A1 → A2) ∧ (A2 → A3) ∧ (A3 → A4) ∧ (A4 → A5) ∧ (A5 → A6) ∧ (A6 → A7) ∧ (A7 → A8) ∧ (A8 → A9) ∧ (A9 → A10) ∧ (A10 → A11) ∧ (A11 → A12) ∧ (A12 → A13) ∧ (A13 → A14) ∧ (A14 → A15) ∧ (A15 → A16) ∧ A1',
    s6: '(A ∨ B) ∧ (¬A ∨ C) ∧ (¬B ∨ C) ∧ (¬C ∨ D) ∧ (¬D ∨ E) ∧ (¬E ∨ F) ∧ ¬F'
  };

  var ENTAIL_INSTANCES = {
    e1: { premises: ['P → Q', 'P'], conclusion: 'Q' },
    e2: { premises: ['P → Q', 'Q → R'], conclusion: 'P → R' },
    e3: { premises: ['P → Q', '¬Q'], conclusion: '¬P' },
    e4: { premises: ['P ∨ Q', '¬P'], conclusion: 'Q' },
    e5: { premises: ['W → (R ∨ S)', '¬S', 'W'], conclusion: 'R' },
    e6: { premises: ['P ∨ Q', '¬P'], conclusion: '¬Q' },
    e7: { premises: ['B ↔ (P12 ∨ P21)', '¬B'], conclusion: '¬P12 ∧ ¬P21' }
  };

  // 4x4 caves, row-major from the top-left; the agent starts at (0, 0).
  // '.' empty, 'P' pit, 'W' wumpus, 'G' gold, 'X' wumpus and gold together.
  var WUMPUS_WORLDS = {
    w1: '..P.' + '..G.' + '...P' + '.P..',
    w2: '....' + '..GP' + '....' + 'P.W.',
    w3: '...P' + '....' + '....' + '..X.'
  };

  /* =================== tokenizer & parser =================== */
  var SYM = {
    not: ['¬', '~', '!'],
    and: ['∧', '&'],
    or: ['∨', '|']
  };

  function tokenize(src) {
    var toks = [];
    var i = 0;
    while (i < src.length) {
      var ch = src.charAt(i);
      if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r') { i += 1; continue; }
      if (ch === '(') { toks.push({ k: 'lp', s: ch }); i += 1; continue; }
      if (ch === ')') { toks.push({ k: 'rp', s: ch }); i += 1; continue; }
      if (ch === '⊤') { toks.push({ k: 'top', s: ch }); i += 1; continue; }
      if (ch === '⊥') { toks.push({ k: 'bot', s: ch }); i += 1; continue; }
      var three = src.substr(i, 3);
      if (three === '<->' || three === '<=>') { toks.push({ k: 'iff', s: three }); i += 3; continue; }
      if (ch === '↔') { toks.push({ k: 'iff', s: ch }); i += 1; continue; }
      if (ch === '→') { toks.push({ k: 'imp', s: ch }); i += 1; continue; }
      var two = src.substr(i, 2);
      if (two === '->' || two === '=>') { toks.push({ k: 'imp', s: two }); i += 2; continue; }
      if (SYM.not.indexOf(ch) !== -1) { toks.push({ k: 'not', s: ch }); i += 1; continue; }
      if (SYM.and.indexOf(ch) !== -1) {
        if (two === '&&') { toks.push({ k: 'and', s: '&&' }); i += 2; continue; }
        toks.push({ k: 'and', s: ch }); i += 1; continue;
      }
      if (SYM.or.indexOf(ch) !== -1) {
        if (two === '||') { toks.push({ k: 'or', s: '||' }); i += 2; continue; }
        toks.push({ k: 'or', s: ch }); i += 1; continue;
      }
      if (/[A-Za-z]/.test(ch)) {
        var j = i;
        while (j < src.length && /[A-Za-z0-9]/.test(src.charAt(j))) { j += 1; }
        var word = src.slice(i, j);
        var lower = word.toLowerCase();
        if (word === 'T' || lower === 'true') { toks.push({ k: 'top', s: word }); i = j; continue; }
        if (word === 'F' || lower === 'false') { toks.push({ k: 'bot', s: word }); i = j; continue; }
        toks.push({ k: 'var', s: word }); i = j; continue;
      }
      throw new Error('unexpected character: ' + ch);
    }
    return toks;
  }

  function parse(src) {
    var toks = tokenize(src);
    var pos = 0;
    function peek() { return toks[pos] || null; }
    function eat(k) {
      var t = peek();
      if (!t || t.k !== k) { throw new Error('parse error: expected ' + k); }
      pos += 1;
      return t;
    }
    function parseIff() {
      var node = parseImp();
      while (peek() && peek().k === 'iff') { eat('iff'); node = { k: 'iff', a: node, b: parseImp() }; }
      return node;
    }
    function parseImp() {
      var node = parseOr();
      if (peek() && peek().k === 'imp') { eat('imp'); node = { k: 'imp', a: node, b: parseImp() }; }
      return node;
    }
    function parseOr() {
      var node = parseAnd();
      while (peek() && peek().k === 'or') { eat('or'); node = { k: 'or', a: node, b: parseAnd() }; }
      return node;
    }
    function parseAnd() {
      var node = parseNot();
      while (peek() && peek().k === 'and') { eat('and'); node = { k: 'and', a: node, b: parseNot() }; }
      return node;
    }
    function parseNot() {
      if (peek() && peek().k === 'not') { eat('not'); return { k: 'not', a: parseNot() }; }
      return parseAtom();
    }
    function parseAtom() {
      var t = peek();
      if (!t) { throw new Error('parse error: unexpected end of formula'); }
      if (t.k === 'var') { eat('var'); return { k: 'var', name: t.s }; }
      if (t.k === 'top') { eat('top'); return { k: 'top' }; }
      if (t.k === 'bot') { eat('bot'); return { k: 'bot' }; }
      if (t.k === 'lp') { eat('lp'); var node = parseIff(); eat('rp'); return node; }
      throw new Error('parse error: unexpected ' + t.k);
    }
    var node = parseIff();
    if (pos !== toks.length) { throw new Error('parse error: trailing tokens'); }
    return node;
  }

  var PREC = { iff: 0, imp: 1, or: 2, and: 3, not: 4 };
  var SYMBOLS = { not: '¬', and: '∧', or: '∨', imp: '→', iff: '↔' };

  function printNode(n) {
    function go(n, ctx) {
      // ctx: minimal precedence a child must have to stay unparenthesised
      if (n.k === 'var') { return n.name; }
      if (n.k === 'top') { return '⊤'; }
      if (n.k === 'bot') { return '⊥'; }
      if (n.k === 'not') { return '¬' + go(n.a, 4); }
      var p = PREC[n.k];
      var inner;
      if (n.k === 'imp') {
        inner = go(n.a, p + 1) + ' → ' + go(n.b, p);
      } else {
        inner = go(n.a, p) + ' ' + SYMBOLS[n.k] + ' ' + go(n.b, p + 1);
      }
      return p < ctx ? '(' + inner + ')' : inner;
    }
    return go(n, 0);
  }

  function canon(src) { return printNode(parse(src)); }

  function evalNode(n, env) {
    if (n.k === 'var') { return env[n.name] === true || env[n.name] === 1; }
    if (n.k === 'top') { return true; }
    if (n.k === 'bot') { return false; }
    if (n.k === 'not') { return !evalNode(n.a, env); }
    var a = evalNode(n.a, env), b = evalNode(n.b, env);
    if (n.k === 'and') { return a && b; }
    if (n.k === 'or') { return a || b; }
    if (n.k === 'imp') { return !a || b; }
    return a === b;  // iff
  }

  function varsOf(n, acc) {
    acc = acc || {};
    if (n.k === 'var') { acc[n.name] = true; }
    else if (n.k === 'not') { varsOf(n.a, acc); }
    else if (n.k === 'and' || n.k === 'or' || n.k === 'imp' || n.k === 'iff') {
      varsOf(n.a, acc); varsOf(n.b, acc);
    }
    return Object.keys(acc).sort();
  }

  /* =================== CNF conversion =================== */
  function eliminate(n) {
    if (n.k === 'var' || n.k === 'top' || n.k === 'bot') { return n; }
    if (n.k === 'not') { return { k: 'not', a: eliminate(n.a) }; }
    var a = eliminate(n.a), b = eliminate(n.b);
    if (n.k === 'iff') {
      return { k: 'and', a: { k: 'or', a: { k: 'not', a: a }, b: b }, b: { k: 'or', a: a, b: { k: 'not', a: b } } };
    }
    if (n.k === 'imp') { return { k: 'or', a: { k: 'not', a: a }, b: b }; }
    return { k: n.k, a: a, b: b };
  }

  function pushNot(n) {
    if (n.k === 'var' || n.k === 'top' || n.k === 'bot') { return n; }
    if (n.k === 'not') {
      var a = n.a;
      if (a.k === 'top') { return { k: 'bot' }; }
      if (a.k === 'bot') { return { k: 'top' }; }
      if (a.k === 'not') { return pushNot(a.a); }
      if (a.k === 'and') { return pushNot({ k: 'or', a: { k: 'not', a: a.a }, b: { k: 'not', a: a.b } }); }
      if (a.k === 'or') { return pushNot({ k: 'and', a: { k: 'not', a: a.a }, b: { k: 'not', a: a.b } }); }
      return { k: 'not', a: pushNot(a) };
    }
    if (n.k === 'and' || n.k === 'or') {
      return { k: n.k, a: pushNot(n.a), b: pushNot(n.b) };
    }
    return n;  // imp/iff already gone
  }

  function distribute(n) {
    if (n.k !== 'and' && n.k !== 'or') { return n; }
    var a = distribute(n.a), b = distribute(n.b);
    if (n.k === 'and') { return { k: 'and', a: a, b: b }; }
    // n.k === 'or': push conjunctions outward, left operand first
    if (a.k === 'and') {
      return distribute({ k: 'and', a: { k: 'or', a: a.a, b: b }, b: { k: 'or', a: a.b, b: b } });
    }
    if (b.k === 'and') {
      return distribute({ k: 'and', a: { k: 'or', a: a, b: b.a }, b: { k: 'or', a: a, b: b.b } });
    }
    return { k: 'or', a: a, b: b };
  }

  function litString(node) {
    if (node.k === 'var') { return node.name; }
    if (node.k === 'not' && node.a.k === 'var') { return '~' + node.a.name; }
    throw new Error('literal expected');
  }

  function litVar(lit) { return lit.charAt(0) === '~' ? lit.slice(1) : lit; }
  function litNeg(lit) { return lit.charAt(0) === '~' ? lit.slice(1) : '~' + lit; }
  function litIsNeg(lit) { return lit.charAt(0) === '~'; }

  function cmpLits(x, y) {
    var xn = litVar(x), yn = litVar(y);
    if (xn < yn) { return -1; }
    if (xn > yn) { return 1; }
    return (litIsNeg(x) ? 1 : 0) - (litIsNeg(y) ? 1 : 0);
  }

  function cmpClauses(x, y) {
    var n = Math.min(x.length, y.length), i;
    for (i = 0; i < n; i++) {
      var c = cmpLits(x[i], y[i]);
      if (c !== 0) { return c; }
    }
    return x.length - y.length;
  }

  function clauseIn(c, list) {
    for (var i = 0; i < list.length; i++) {
      if (list[i].length === c.length && cmpClauses(list[i], c) === 0) { return true; }
    }
    return false;
  }

  function clauseSetFrom(node) {
    // flatten an and/or tree into raw literal lists; '⊥' marks an empty clause
    var raws = [];
    function collectAnd(n) {
      if (n.k === 'and') { collectAnd(n.a); collectAnd(n.b); return; }
      if (n.k === 'top') { return; }                 // ⊤ conjunct vanishes
      if (n.k === 'bot') { raws.push(['⊥']); return; }  // ⊥ conjunct is an empty clause
      var lits = [];
      if (collectOr(n, lits)) { return; }            // clause contains ⊤ → vanishes
      if (lits.length === 0) { raws.push(['⊥']); return; }
      raws.push(lits);
    }
    function collectOr(n, lits) {
      if (n.k === 'or') { return collectOr(n.a, lits) || collectOr(n.b, lits); }
      if (n.k === 'top') { return true; }
      if (n.k === 'bot') { return false; }
      lits.push(litString(n));
      return false;
    }
    collectAnd(node);
    return normalizeClauses(raws);
  }

  function normalizeClauses(raw) {
    var out = [], i, j;
    for (i = 0; i < raw.length; i++) {
      var lits = raw[i];
      if (lits.length === 1 && lits[0] === '⊥') {
        if (!clauseIn([], out)) { out.push([]); }
        continue;
      }
      var uniq = {};
      var order = [];
      for (j = 0; j < lits.length; j++) {
        if (!(lits[j] in uniq)) { uniq[lits[j]] = true; order.push(lits[j]); }
      }
      order.sort(cmpLits);
      var taut = false;
      for (j = 0; j < order.length; j++) {
        if (uniq[litNeg(order[j])]) { taut = true; break; }
      }
      if (taut) { continue; }
      if (!clauseIn(order, out)) { out.push(order); }
    }
    out.sort(function (x, y) {
      if (x.length !== y.length) { return x.length - y.length; }
      return cmpClauses(x, y);
    });
    return out;
  }

  function toCNF(src) {
    var n = distribute(pushNot(eliminate(parse(src))));
    return clauseSetFrom(n);
  }

  /* =================== truth-table enumeration =================== */
  function runTT(ast, budget, maxSteps) {
    var vars = varsOf(ast);
    var n = vars.length;
    var total = Math.pow(2, n);
    var trace = [], models = 0, rows = 0, firstModel = null, capped = false;
    function emit(ev) { if (trace.length < maxSteps) { trace.push(ev); } }
    var i;
    for (i = 0; i < total; i++) {
      if (rows >= budget) { capped = true; break; }
      var env = {}, bits = [], j;
      for (j = 0; j < n; j++) {
        var bit = ((i >> (n - 1 - j)) & 1) === 1;
        env[vars[j]] = bit; bits.push(bit ? 1 : 0);
      }
      var v = evalNode(ast, env) ? 1 : 0;
      rows += 1;
      emit({ op: 'row', i: i, bits: bits, v: v });
      if (v === 1) {
        models += 1;
        if (firstModel === null) { firstModel = env; }
      }
    }
    var stats = { rows: rows, models: models, checks: rows };
    if (capped) {
      emit({ op: 'cap' });
      return {
        sat: models > 0, model: firstModel, models: models, satisfiable: models > 0,
        valid: false, contingent: false, stats: stats, trace: trace, capped: true
      };
    }
    var satisfiable = models > 0;
    var valid = models === total;
    emit({ op: 'verdict', models: models, satisfiable: satisfiable, valid: valid });
    return {
      sat: satisfiable, model: firstModel, models: models,
      satisfiable: satisfiable, valid: valid, contingent: satisfiable && !valid,
      stats: stats, trace: trace, capped: false
    };
  }

  /* =================== clause-set SAT solvers =================== */
  // clauseState: 2 satisfied, 1 conflict, 0 unit, -1 open
  function clauseState(clause, assign) {
    var unassigned = 0, i;
    for (i = 0; i < clause.length; i++) {
      var lit = clause[i];
      var v = litVar(lit);
      var want = litIsNeg(lit) ? 0 : 1;
      if (!(v in assign)) { unassigned += 1; continue; }
      if (assign[v] === want) { return 2; }
    }
    if (unassigned === 1) { return 0; }
    if (unassigned === 0) { return 1; }
    return -1;
  }

  function solve(clauses, opts) {
    var useUnit = opts.unit, usePure = opts.usePure, heuristic = opts.heuristic;
    var budget = opts.budget, maxSteps = opts.maxSteps;
    var vars = [];
    var seen = {}, i, j;
    for (i = 0; i < clauses.length; i++) {
      for (j = 0; j < clauses[i].length; j++) {
        var v0 = litVar(clauses[i][j]);
        if (!(v0 in seen)) { seen[v0] = true; vars.push(v0); }
      }
    }
    vars.sort();
    var stats = { decisions: 0, propagations: 0, pures: 0, conflicts: 0, backtracks: 0, checks: 0 };
    var trace = [];
    var steps = 0;
    function emit(ev) { if (trace.length < maxSteps) { trace.push(ev); } }

    if (clauses.length === 0) {
      var m0 = {};
      for (i = 0; i < vars.length; i++) { m0[vars[i]] = 0; }
      emit({ op: 'model', model: m0 });
      return { sat: true, model: m0, stats: stats, trace: trace, capped: false };
    }
    for (i = 0; i < clauses.length; i++) {
      if (clauses[i].length === 0) {
        emit({ op: 'unsat' });
        return { sat: false, model: null, stats: stats, trace: trace, capped: false };
      }
    }

    var assign = {};
    var journal = [];   // {var, val, decision, flipped}

    function findConflict() {
      for (var k = 0; k < clauses.length; k++) {
        stats.checks += 1;
        if (clauseState(clauses[k], assign) === 1) { return k; }
      }
      return -1;
    }
    function findUnit() {
      for (var k = 0; k < clauses.length; k++) {
        stats.checks += 1;
        if (clauseState(clauses[k], assign) === 0) { return k; }
      }
      return -1;
    }
    function allSatisfied() {
      for (var k = 0; k < clauses.length; k++) {
        stats.checks += 1;
        if (clauseState(clauses[k], assign) !== 2) { return false; }
      }
      return true;
    }
    function findPure() {
      var pos = {}, neg = {}, k, j2;
      for (k = 0; k < clauses.length; k++) {
        stats.checks += 1;
        if (clauseState(clauses[k], assign) === 2) { continue; }
        var cl = clauses[k];
        for (j2 = 0; j2 < cl.length; j2++) {
          var lit = cl[j2];
          if (litIsNeg(lit)) { neg[litVar(lit)] = true; } else { pos[litVar(lit)] = true; }
        }
      }
      for (k = 0; k < vars.length; k++) {
        var v = vars[k];
        if (v in assign) { continue; }
        if (pos[v] && !neg[v]) { return [v, 1]; }
        if (neg[v] && !pos[v]) { return [v, 0]; }
      }
      return null;
    }
    function pickBranchVar() {
      // DLCS: most occurrences in unsatisfied clauses; ties by sorted order
      var counts = {}, k, j2;
      for (k = 0; k < clauses.length; k++) {
        stats.checks += 1;
        if (clauseState(clauses[k], assign) === 2) { continue; }
        var cl = clauses[k];
        for (j2 = 0; j2 < cl.length; j2++) {
          var v = litVar(cl[j2]);
          counts[v] = (counts[v] || 0) + 1;
        }
      }
      var best = null, bestN = -1;
      for (k = 0; k < vars.length; k++) {
        var v2 = vars[k];
        if (v2 in assign) { continue; }
        var c = counts[v2] || 0;
        if (c > bestN) { bestN = c; best = v2; }
      }
      return best;
    }
    function firstUnassigned() {
      for (var k = 0; k < vars.length; k++) {
        if (!(vars[k] in assign)) { return vars[k]; }
      }
      return null;
    }
    function backtrack() {
      stats.backtracks += 1;
      while (journal.length > 0) {
        var top = journal[journal.length - 1];
        if (top.decision && !top.flipped) {
          delete assign[top.var];
          journal.pop();
          emit({ op: 'back', var: top.var });
          assign[top.var] = 1 - top.val;
          journal.push({ var: top.var, val: 1 - top.val, decision: true, flipped: true });
          emit({ op: 'flip', var: top.var, val: 1 - top.val });
          return true;
        }
        delete assign[top.var];
        journal.pop();
        emit({ op: 'back', var: top.var });
      }
      return false;
    }

    while (true) {
      var c = findConflict();
      if (c !== -1) {
        stats.conflicts += 1;
        emit({ op: 'conflict', clause: clauses[c] });
        if (!backtrack()) {
          emit({ op: 'unsat' });
          return { sat: false, model: null, stats: stats, trace: trace, capped: false };
        }
        continue;
      }
      if (allSatisfied()) {
        var model = {};
        for (i = 0; i < vars.length; i++) {
          model[vars[i]] = (vars[i] in assign) ? assign[vars[i]] : 0;
        }
        emit({ op: 'model', model: model });
        return { sat: true, model: model, stats: stats, trace: trace, capped: false };
      }
      if (useUnit) {
        var u = findUnit();
        if (u !== -1) {
          var cl = clauses[u], lit = null, k2;
          for (k2 = 0; k2 < cl.length; k2++) {
            if (!(litVar(cl[k2]) in assign)) { lit = cl[k2]; break; }
          }
          var vU = litVar(lit);
          var valU = litIsNeg(lit) ? 0 : 1;
          assign[vU] = valU;
          journal.push({ var: vU, val: valU, decision: false, flipped: false });
          stats.propagations += 1;
          steps += 1;
          emit({ op: 'propagate', var: vU, val: valU, clause: cl });
          if (steps >= budget) {
            emit({ op: 'cap' });
            return { sat: false, model: null, stats: stats, trace: trace, capped: true };
          }
          continue;
        }
      }
      if (usePure) {
        var p = findPure();
        if (p) {
          assign[p[0]] = p[1];
          journal.push({ var: p[0], val: p[1], decision: false, flipped: false });
          stats.pures += 1;
          steps += 1;
          emit({ op: 'pure', var: p[0], val: p[1] });
          if (steps >= budget) {
            emit({ op: 'cap' });
            return { sat: false, model: null, stats: stats, trace: trace, capped: true };
          }
          continue;
        }
      }
      var bVar = heuristic ? pickBranchVar() : firstUnassigned();
      if (bVar === null || bVar === undefined) {
        emit({ op: 'unsat' });
        return { sat: false, model: null, stats: stats, trace: trace, capped: false };
      }
      assign[bVar] = 1;
      journal.push({ var: bVar, val: 1, decision: true, flipped: false });
      stats.decisions += 1;
      steps += 1;
      emit({ op: 'branch', var: bVar, val: 1 });
      if (steps >= budget) {
        emit({ op: 'cap' });
        return { sat: false, model: null, stats: stats, trace: trace, capped: true };
      }
    }
  }

  function solveBT(clauses, budget, maxSteps) {
    return solve(clauses, { unit: false, usePure: false, heuristic: false, budget: budget, maxSteps: maxSteps });
  }
  function solveDPLL(clauses, budget, maxSteps) {
    return solve(clauses, { unit: true, usePure: true, heuristic: true, budget: budget, maxSteps: maxSteps });
  }

  /* =================== resolution prover =================== */
  function resolvePair(ci, cj) {
    // all resolvents of ci (pivot literals taken from ci, in clause order)
    var out = [], i, j;
    for (i = 0; i < ci.length; i++) {
      var lit = ci[i];
      var neg = litNeg(lit);
      if (cj.indexOf(neg) === -1) { continue; }
      var merged = [];
      for (j = 0; j < ci.length; j++) { if (j !== i && merged.indexOf(ci[j]) === -1) { merged.push(ci[j]); } }
      for (j = 0; j < cj.length; j++) { if (cj[j] !== neg && merged.indexOf(cj[j]) === -1) { merged.push(cj[j]); } }
      merged.sort(cmpLits);
      out.push(merged);
    }
    return out;
  }

  function isTautology(clause) {
    var i;
    for (i = 0; i < clause.length; i++) {
      if (clause.indexOf(litNeg(clause[i])) !== -1) { return true; }
    }
    return false;
  }

  function runResolution(clausesIn, budget, maxSteps) {
    var S = [], i;
    for (i = 0; i < clausesIn.length; i++) { S.push(clausesIn[i].slice()); }
    var stats = { clauses: S.length, attempts: 0, resolvents: 0, dupes: 0, tautologies: 0, length: 0 };
    var trace = [];
    function emit(ev) { if (trace.length < maxSteps) { trace.push(ev); } }
    emit({ op: 'init', clauses: S.map(function (c) { return c.slice(); }) });

    for (i = 0; i < S.length; i++) {
      if (S[i].length === 0) {
        stats.length = 1;
        emit({ op: 'empty', i: i, j: -1 });
        return { entailed: true, stats: stats, trace: trace, capped: false };
      }
    }

    // one forward sweep: every clause (old or new) is scanned against all
    // earlier clauses; a full sweep without additions proves saturation
    var scanned = 0;
    while (scanned < S.length) {
      var a = scanned;
      scanned += 1;
      var j;
      for (j = 0; j < a; j++) {
        var resolvents = resolvePair(S[a], S[j]);
        var r;
        for (r = 0; r < resolvents.length; r++) {
          stats.attempts += 1;
          if (stats.attempts > budget) {
            emit({ op: 'cap' });
            return { entailed: false, stats: stats, trace: trace, capped: true };
          }
          var R = resolvents[r];
          if (R.length === 0) {
            stats.resolvents += 1;
            stats.length = stats.resolvents;
            emit({ op: 'empty', i: a, j: j });
            return { entailed: true, stats: stats, trace: trace, capped: false };
          }
          if (isTautology(R)) { stats.tautologies += 1; emit({ op: 'taut', i: a, j: j }); continue; }
          if (clauseIn(R, S)) { stats.dupes += 1; emit({ op: 'dup', i: a, j: j }); continue; }
          S.push(R);
          stats.resolvents += 1;
          emit({ op: 'add', i: a, j: j, clause: R });
        }
      }
    }
    emit({ op: 'saturate' });
    return { entailed: false, stats: stats, trace: trace, capped: false };
  }

  function entailClauses(inst) {
    var raw = [], i;
    for (i = 0; i < inst.premises.length; i++) {
      var n = distribute(pushNot(eliminate(parse(inst.premises[i]))));
      raw = raw.concat(clauseSetFrom(n));
    }
    var neg = distribute(pushNot(eliminate({ k: 'not', a: parse(inst.conclusion) })));
    raw = raw.concat(clauseSetFrom(neg));
    return normalizeClauses(raw);
  }

  function runEntailTT(inst, budget, maxSteps) {
    var asts = [], i;
    for (i = 0; i < inst.premises.length; i++) { asts.push(parse(inst.premises[i])); }
    var cAst = parse(inst.conclusion);
    var acc = {};
    for (i = 0; i < asts.length; i++) { varsOf(asts[i], acc); }
    varsOf(cAst, acc);
    var vars = Object.keys(acc).sort();
    var n = vars.length;
    var total = Math.pow(2, n);
    var trace = [], rows = 0, counter = null, capped = false;
    function emit(ev) { if (trace.length < maxSteps) { trace.push(ev); } }
    for (i = 0; i < total; i++) {
      if (rows >= budget) { capped = true; break; }
      var env = {}, bits = [], j;
      for (j = 0; j < n; j++) {
        var bit = ((i >> (n - 1 - j)) & 1) === 1;
        env[vars[j]] = bit; bits.push(bit ? 1 : 0);
      }
      rows += 1;
      var allTrue = true;
      for (j = 0; j < asts.length; j++) {
        if (!evalNode(asts[j], env)) { allTrue = false; break; }
      }
      var concl = evalNode(cAst, env);
      emit({ op: 'row', i: i, bits: bits, prem: allTrue ? 1 : 0, c: concl ? 1 : 0 });
      if (allTrue && !concl) {
        counter = env;
        emit({ op: 'counterexample', bits: bits });
        break;
      }
    }
    var stats = { rows: rows, checks: rows, counterexamples: counter === null ? 0 : 1 };
    if (capped) { emit({ op: 'cap' }); return { entailed: false, counterexample: null, stats: stats, trace: trace, capped: true }; }
    if (counter !== null) {
      return { entailed: false, counterexample: counter, stats: stats, trace: trace, capped: false };
    }
    emit({ op: 'verdict', entailed: true });
    return { entailed: true, counterexample: null, stats: stats, trace: trace, capped: false };
  }

  /* =================== Wumpus World =================== */
  var DIRS = [[1, 0], [0, -1], [-1, 0], [0, 1]];  // E, N, W, S — fixed BFS order

  function worldOf(key) {
    var g = WUMPUS_WORLDS[key] || WUMPUS_WORLDS.w1;
    var cells = [], pits = {}, wumpus = -1, gold = -1, i;
    for (i = 0; i < 16; i++) {
      var ch = g.charAt(i);
      cells.push(ch);
      if (ch === 'P') { pits[i] = true; }
      if (ch === 'W' || ch === 'X') { wumpus = i; }
      if (ch === 'G' || ch === 'X') { gold = i; }
    }
    return { key: key, grid: g, cells: cells, pits: pits, wumpus: wumpus, gold: gold };
  }

  function inBounds(x, y) { return x >= 0 && x < 4 && y >= 0 && y < 4; }
  function cellIndex(x, y) { return y * 4 + x; }

  function neighborsOf(idx) {
    var x = idx % 4, y = Math.floor(idx / 4), out = [], i;
    for (i = 0; i < DIRS.length; i++) {
      var nx = x + DIRS[i][0], ny = y + DIRS[i][1];
      if (inBounds(nx, ny)) { out.push(cellIndex(nx, ny)); }
    }
    return out;
  }

  function enumerateInference(visited, breeze, stench, wumpusDead) {
    // frontier: unvisited cells adjacent to a visited cell
    var frontier = [], i, k;
    for (i = 0; i < 16; i++) {
      if (visited[i]) { continue; }
      var nbs = neighborsOf(i), adj = false;
      for (k = 0; k < nbs.length; k++) { if (visited[nbs[k]]) { adj = true; break; } }
      if (adj) { frontier.push(i); }
    }
    var pitPossible = {}, pitCertain = {}, wumpusPossible = {}, wumpusCertain = {};
    for (i = 0; i < frontier.length; i++) {
      pitPossible[frontier[i]] = false; pitCertain[frontier[i]] = true;
      wumpusPossible[frontier[i]] = false; wumpusCertain[frontier[i]] = true;
    }
    var models = 0;
    var visitedList = [];
    for (i = 0; i < 16; i++) { if (visited[i]) { visitedList.push(i); } }
    var wumpusCandidates;
    if (wumpusDead) {
      wumpusCandidates = [-1];
    } else {
      wumpusCandidates = [-1].concat(frontier.slice());
    }
    var wIdx, mask, v, ok;
    for (wIdx = 0; wIdx < wumpusCandidates.length; wIdx++) {
      var wc = wumpusCandidates[wIdx];
      // stench observations constrain only a live wumpus; once it is dead
      // the past percepts stay valid and no longer filter models
      ok = true;
      if (!wumpusDead) {
        for (v = 0; v < visitedList.length; v++) {
          var cell = visitedList[v];
          var isAdj = wc !== -1 && neighborsOf(cell).indexOf(wc) !== -1;
          if (stench[cell] !== isAdj) { ok = false; break; }
        }
      }
      if (!ok) { continue; }
      var total = Math.pow(2, frontier.length);
      for (mask = 0; mask < total; mask++) {
        var good = true;
        for (v = 0; v < visitedList.length; v++) {
          var c2 = visitedList[v];
          var expect = false;
          for (k = 0; k < frontier.length; k++) {
            if ((mask >> k) & 1) {
              if (neighborsOf(c2).indexOf(frontier[k]) !== -1) { expect = true; break; }
            }
          }
          if (breeze[c2] !== expect) { good = false; break; }
        }
        if (!good) { continue; }
        models += 1;
        if (wc === -1) {
          for (k = 0; k < frontier.length; k++) { wumpusCertain[frontier[k]] = false; }
        } else {
          wumpusPossible[wc] = true;
          for (k = 0; k < frontier.length; k++) {
            if (frontier[k] !== wc) { wumpusCertain[frontier[k]] = false; }
          }
        }
        for (k = 0; k < frontier.length; k++) {
          if ((mask >> k) & 1) {
            pitPossible[frontier[k]] = true;
          } else {
            pitCertain[frontier[k]] = false;
          }
        }
      }
    }
    var info = { models: models, frontier: frontier, pitPossible: pitPossible, pitCertain: pitCertain, wumpusPossible: wumpusPossible, wumpusCertain: wumpusCertain };
    info.noPit = {}; info.noWumpus = {}; info.safe = {};
    for (i = 0; i < 16; i++) {
      if (visited[i]) { info.noPit[i] = true; info.noWumpus[i] = true; info.safe[i] = true; continue; }
      var inFrontier = frontier.indexOf(i) !== -1;
      info.noPit[i] = inFrontier && !pitPossible[i];
      info.noWumpus[i] = wumpusDead || (inFrontier && !wumpusPossible[i]);
      info.safe[i] = info.noPit[i] && info.noWumpus[i];
    }
    var wLoc = -1;
    if (!wumpusDead) {
      var cands = [];
      for (i = 0; i < frontier.length; i++) {
        if (wumpusPossible[frontier[i]]) { cands.push(frontier[i]); }
      }
      var anyStench = false;
      for (i = 0; i < 16; i++) { if (visited[i] && stench[i]) { anyStench = true; break; } }
      var absentPossible = !anyStench;
      if (cands.length === 1 && !absentPossible) { wLoc = cands[0]; }
    }
    info.wumpusProven = wLoc;
    return info;
  }

  function forwardChain(visited, breeze, stench, wumpusDead) {
    // definite-clause inference over NP[c] (no pit) and NW[c] (no wumpus)
    var facts = {}, i, k;
    function setFact(key) {
      if (!facts[key]) { facts[key] = true; return true; }
      return false;
    }
    var fired = 0, rounds = 0;
    for (i = 0; i < 16; i++) {
      if (!visited[i]) { continue; }
      var nbs = neighborsOf(i);
      if (!breeze[i]) { for (k = 0; k < nbs.length; k++) { if (setFact('NP' + nbs[k])) { fired += 1; } } }
      if (!stench[i]) { for (k = 0; k < nbs.length; k++) { if (setFact('NW' + nbs[k])) { fired += 1; } } }
    }
    if (wumpusDead) {
      for (i = 0; i < 16; i++) { if (setFact('NW' + i)) { fired += 1; } }
    }
    var changed = true;
    while (changed) {
      changed = false;
      rounds += 1;
      for (i = 0; i < 16; i++) {
        if (visited[i]) { continue; }
        var nbs2 = neighborsOf(i), calmB = [], calmS = [], k2;
        for (k2 = 0; k2 < nbs2.length; k2++) {
          var nb = nbs2[k2];
          if (visited[nb] && !breeze[nb]) { calmB.push(nb); }
          if (visited[nb] && !stench[nb]) { calmS.push(nb); }
        }
        var a, b;
        for (a = 0; a < calmB.length; a++) {
          for (b = a + 1; b < calmB.length; b++) {
            if (!facts['NP' + i]) { facts['NP' + i] = true; fired += 1; changed = true; }
          }
        }
        for (a = 0; a < calmS.length; a++) {
          for (b = a + 1; b < calmS.length; b++) {
            if (!facts['NW' + i]) { facts['NW' + i] = true; fired += 1; changed = true; }
          }
        }
      }
    }
    var info = { models: 0, frontier: [], fired: fired, rounds: rounds };
    info.noPit = {}; info.noWumpus = {}; info.safe = {};
    info.pitPossible = {}; info.pitCertain = {}; info.wumpusPossible = {}; info.wumpusCertain = {};
    for (i = 0; i < 16; i++) {
      if (visited[i]) { info.noPit[i] = true; info.noWumpus[i] = true; info.safe[i] = true; continue; }
      info.noPit[i] = facts['NP' + i] === true;
      info.noWumpus[i] = facts['NW' + i] === true || wumpusDead;
      info.safe[i] = info.noPit[i] && info.noWumpus[i];
      info.pitPossible[i] = !info.noPit[i];
      info.pitCertain[i] = false;
      info.wumpusPossible[i] = !info.noWumpus[i];
      info.wumpusCertain[i] = false;
    }
    info.wumpusProven = -1;
    return info;
  }

  function bfsPath(start, goal, passable) {
    if (start === goal) { return [start]; }
    var prev = {}, queue = [start], head = 0, i;
    prev[start] = start;
    while (head < queue.length) {
      var cur = queue[head];
      head += 1;
      if (cur === goal) { break; }
      var x = cur % 4, y = Math.floor(cur / 4);
      for (i = 0; i < DIRS.length; i++) {
        var nx = x + DIRS[i][0], ny = y + DIRS[i][1];
        if (!inBounds(nx, ny)) { continue; }
        var next = cellIndex(nx, ny);
        if (next in prev) { continue; }
        if (!passable(next)) { continue; }
        prev[next] = cur;
        queue.push(next);
      }
    }
    if (!(goal in prev)) { return null; }
    var path = [], at = goal;
    while (at !== start) { path.push(at); at = prev[at]; }
    path.push(start);
    path.reverse();
    return path;
  }

  function infoChanged(prev, next) {
    if (prev === null) { return true; }
    var i;
    for (i = 0; i < 16; i++) {
      if (!!prev.safe[i] !== !!next.safe[i]) { return true; }
      if (!!prev.pitPossible[i] !== !!next.pitPossible[i]) { return true; }
      if (!!prev.wumpusPossible[i] !== !!next.wumpusPossible[i]) { return true; }
      if (!!prev.pitCertain[i] !== !!next.pitCertain[i]) { return true; }
      if (!!prev.wumpusCertain[i] !== !!next.wumpusCertain[i]) { return true; }
    }
    return prev.wumpusProven !== next.wumpusProven;
  }

  function runWumpus(worldKey, method, budget, maxSteps) {
    var world = worldOf(worldKey);
    var visited = {}, breeze = {}, stench = {};
    var pos = 0;
    var trace = [];
    var stats = { moves: 0, inferences: 0, models: 0, cells: 0, shot: 0, gold: 0, score: 0 };
    var wumpusDead = false;
    var hasGold = false;
    var lastInfo = null;
    function emit(ev) { if (trace.length < maxSteps) { trace.push(ev); } }

    function perceiveAt(cell) {
      visited[cell] = true;
      stats.cells += 1;
      var nbs = neighborsOf(cell), br = false, i;
      for (i = 0; i < nbs.length; i++) { if (world.pits[nbs[i]] === true) { br = true; break; } }
      breeze[cell] = br;
      var st = !wumpusDead && world.wumpus !== -1 && nbs.indexOf(world.wumpus) !== -1;
      stench[cell] = st;
      emit({ op: 'perceive', at: cell, breeze: br, stench: st, glitter: world.gold === cell });
    }

    function infer() {
      var info = (method === 'fc') ? forwardChain(visited, breeze, stench, wumpusDead)
                                   : enumerateInference(visited, breeze, stench, wumpusDead);
      stats.inferences += 1;
      stats.models += info.models;
      if (infoChanged(lastInfo, info)) {
        var cellsInfo = [], i;
        for (i = 0; i < 16; i++) {
          if (visited[i]) { continue; }
          cellsInfo.push({
            c: i,
            np: info.noPit[i] === true, nw: info.noWumpus[i] === true,
            pit: info.pitPossible[i] === true, wum: info.wumpusPossible[i] === true,
            pc: info.pitCertain[i] === true, wc: info.wumpusCertain[i] === true
          });
        }
        emit({ op: 'infer', models: info.models, cells: cellsInfo, proven: info.wumpusProven });
      }
      lastInfo = info;
      return info;
    }

    function shootIfProven(info) {
      if (info.wumpusProven !== -1 && !wumpusDead) {
        wumpusDead = true;
        stats.shot = 1;
        emit({ op: 'shoot', at: pos, target: info.wumpusProven });
        return infer();
      }
      return info;
    }

    emit({ op: 'start', world: worldKey, method: method });
    perceiveAt(0);

    var guard = 0;
    while (guard < 100) {
      guard += 1;
      var info = shootIfProven(infer());
      if (!hasGold && world.gold === pos) {
        hasGold = true;
        stats.gold = 1;
        emit({ op: 'grab', at: pos });
      }
      if (hasGold && pos === 0) {
        stats.score = 1010 - stats.moves - 10 * stats.shot;
        emit({ op: 'climb', at: 0, gold: true, score: stats.score });
        emit({ op: 'done', solved: true, score: stats.score });
        return { solved: true, gold: true, score: stats.score, stats: stats, trace: trace, capped: false };
      }

      var target = -1;
      var best = null;
      var passable = function (c) { return info.safe[c] === true; };
      var c;
      if (hasGold) {
        target = 0;
        best = bfsPath(pos, 0, passable);
        if (best === null) { best = [pos]; }
      } else {
        for (c = 0; c < 16; c++) {
          if (visited[c] || info.safe[c] !== true) { continue; }
          var p = bfsPath(pos, c, passable);
          if (p !== null && (best === null || p.length < best.length)) { best = p; target = c; }
        }
        if (best === null) {
          emit({ op: 'stuck', at: pos });
          var home = bfsPath(pos, 0, passable);
          if (home === null) { home = [pos]; }
          var h;
          for (h = 1; h < home.length; h++) {
            pos = home[h];
            stats.moves += 1;
            emit({ op: 'move', from: home[h - 1], to: pos });
          }
          stats.score = -stats.moves - 10 * stats.shot;
          emit({ op: 'climb', at: 0, gold: false, score: stats.score });
          emit({ op: 'done', solved: false, score: stats.score });
          return { solved: false, gold: false, score: stats.score, stats: stats, trace: trace, capped: false };
        }
      }

      // walk one full path to the target, perceiving along the way
      var s;
      for (s = 1; s < best.length; s++) {
        pos = best[s];
        stats.moves += 1;
        if (stats.moves >= budget) {
          emit({ op: 'cap' });
          stats.score = -stats.moves - 10 * stats.shot;
          emit({ op: 'done', solved: false, score: stats.score });
          return { solved: false, gold: hasGold, score: stats.score, stats: stats, trace: trace, capped: true };
        }
        emit({ op: 'move', from: best[s - 1], to: pos });
        if (!visited[pos]) {
          perceiveAt(pos);
          if (world.gold === pos) {
            hasGold = true;
            stats.gold = 1;
            emit({ op: 'grab', at: pos });
          }
          info = shootIfProven(infer());
        }
      }
    }
    stats.score = -stats.moves - 10 * stats.shot;
    emit({ op: 'done', solved: false, score: stats.score });
    return { solved: false, gold: hasGold, score: stats.score, stats: stats, trace: trace, capped: false };
  }

  /* =================== scenario runner =================== */
  function defaultInstance(view) {
    if (view === 'table') { return 't2'; }
    if (view === 'sat') { return 's3'; }
    if (view === 'entail') { return 'e5'; }
    return 'w3';
  }

  function classifyBySearch(src, method, budget, maxSteps) {
    // phase 1: is φ satisfiable?  phase 2: is ¬φ satisfiable (i.e. φ invalid)?
    var trace = [];
    var stats = { decisions: 0, propagations: 0, pures: 0, conflicts: 0, backtracks: 0, checks: 0 };
    var capped = false;
    function run(phase, source) {
      var clauses = toCNF(source);
      var r = method === 'bt' ? solveBT(clauses, budget, maxSteps) : solveDPLL(clauses, budget, maxSteps);
      var i;
      for (i = 0; i < r.trace.length; i++) { trace.push(r.trace[i]); }
      trace.push({ op: 'phase', which: phase, sat: r.sat });
      var ks = Object.keys(r.stats);
      for (i = 0; i < ks.length; i++) { stats[ks[i]] += r.stats[ks[i]]; }
      if (r.capped) { capped = true; }
      return r;
    }
    var r1 = run('phi', src);
    var r2 = run('negphi', '(¬(' + canon(src) + '))');
    var satisfiable = r1.sat;
    var valid = r1.sat && !r2.sat;
    return {
      satisfiable: satisfiable, valid: valid, contingent: satisfiable && !valid,
      models: -1, stats: stats, trace: trace, capped: capped
    };
  }

  function runScenario(scen) {
    var view = scen.view || 'wumpus';
    var inst = scen.instance || defaultInstance(view);
    var method = scen.method || (view === 'wumpus' ? 'enum' : (view === 'entail' ? 'resolution' : 'tt'));
    var budget = scen.budget || 50000;
    var maxSteps = scen.maxSteps || 10000;

    if (view === 'table') {
      if (method === 'tt') {
        var r = runTT(parse(FORMULAS[inst]), budget, maxSteps);
        return {
          solved: !r.capped,
          result: { satisfiable: r.satisfiable, valid: r.valid, contingent: r.contingent, models: r.models },
          stats: r.stats, trace: r.trace, capped: r.capped
        };
      }
      if (method === 'bt' || method === 'dpll') {
        var c = classifyBySearch(FORMULAS[inst], method, budget, maxSteps);
        return {
          solved: !c.capped,
          result: { satisfiable: c.satisfiable, valid: c.valid, contingent: c.contingent, models: c.models },
          stats: c.stats, trace: c.trace, capped: c.capped
        };
      }
      throw new Error('unknown method: ' + method);
    }
    if (view === 'sat') {
      var srcS = SAT_INSTANCES[inst];
      if (method === 'tt') {
        var rt = runTT(parse(srcS), budget, maxSteps);
        return {
          solved: rt.sat === true && !rt.capped,
          result: { sat: rt.sat, model: rt.model },
          stats: rt.stats, trace: rt.trace, capped: rt.capped
        };
      }
      if (method === 'bt' || method === 'dpll') {
        var cls = toCNF(srcS);
        var rs = method === 'bt' ? solveBT(cls, budget, maxSteps) : solveDPLL(cls, budget, maxSteps);
        return {
          solved: rs.sat === true,
          result: { sat: rs.sat, model: rs.model, clauses: cls },
          stats: rs.stats, trace: rs.trace, capped: rs.capped
        };
      }
      throw new Error('unknown method: ' + method);
    }
    if (view === 'entail') {
      var eInst = ENTAIL_INSTANCES[inst];
      if (method === 'tt') {
        var re = runEntailTT(eInst, budget, maxSteps);
        return {
          solved: re.entailed === true && !re.capped,
          result: { entailed: re.entailed, counterexample: re.counterexample },
          stats: re.stats, trace: re.trace, capped: re.capped
        };
      }
      if (method === 'resolution') {
        var ecls = entailClauses(eInst);
        var rr = runResolution(ecls, budget, maxSteps);
        return {
          solved: rr.entailed === true,
          result: { entailed: rr.entailed, clauses: ecls },
          stats: rr.stats, trace: rr.trace, capped: rr.capped
        };
      }
      throw new Error('unknown method: ' + method);
    }
    if (view === 'wumpus') {
      if (method !== 'enum' && method !== 'fc') { throw new Error('unknown method: ' + method); }
      var rw = runWumpus(inst, method, budget, maxSteps);
      return {
        solved: rw.solved, result: { gold: rw.gold, score: rw.score },
        stats: rw.stats, trace: rw.trace, capped: rw.capped
      };
    }
    throw new Error('unknown view: ' + view);
  }

  function defaultState() {
    return { view: 'wumpus', instance: 'w3', method: 'enum', budget: 50000, maxSteps: 10000 };
  }

  global.LabCore = {
    runScenario: runScenario,
    defaultState: defaultState,
    defaultInstance: defaultInstance,
    views: VIEWS,
    methodsFor: function (view) { return METHODS[view].slice(); },
    parse: parse,
    canon: canon,
    printNode: printNode,
    evalNode: evalNode,
    varsOf: varsOf,
    toCNF: toCNF,
    solveBT: solveBT,
    solveDPLL: solveDPLL,
    runResolution: runResolution,
    runWumpus: runWumpus,
    worldOf: worldOf,
    neighborsOf: neighborsOf,
    formulas: FORMULAS,
    satInstances: SAT_INSTANCES,
    entailInstances: ENTAIL_INSTANCES,
    wumpusWorlds: WUMPUS_WORLDS
  };
})(typeof window !== 'undefined' ? window : globalThis);
