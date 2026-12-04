// Unit tests for the browser core (the exact code shipped in index.html),
// executed outside the browser. Mirrors the Python test suite.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { loadCore } from './extract_core.mjs';

const core = await loadCore(new URL('../../index.html', import.meta.url).pathname);

// objects created inside the vm realm have a different prototype; normalise
// everything through JSON before deep-comparing with main-realm literals
function plain(x) { return JSON.parse(JSON.stringify(x)); }

function ask(view, instance, method, override = {}) {
  return core.runScenario({ view, instance, method, budget: 50000, maxSteps: 10000, ...override });
}

// ------------------------------------------------------------------ parser
test('canonical printing round-trips ASCII and Unicode input', () => {
  const cases = [
    ['P & (P -> Q)', 'P ∧ (P → Q)'],
    ['!!P || Q', '¬¬P ∨ Q'],
    ['~P <=> Q', '¬P ↔ Q'],
    ['P -> Q -> R', 'P → Q → R'],
    ['(P | Q) & R', '(P ∨ Q) ∧ R'],
    ['((P))', 'P'],
    ['P→Q', 'P → Q']
  ];
  for (const [src, expected] of cases) {
    assert.equal(core.canon(src), expected, src);
  }
});

test('broken formulas throw', () => {
  for (const src of ['P ∧', '(P', 'P Q', '∧ P', 'P → → Q', '', 'P @ Q']) {
    assert.throws(() => core.parse(src), undefined, src);
  }
});

test('variables are sorted and unique', () => {
  assert.deepEqual([...core.varsOf(core.parse('C ∧ A ∧ C ∨ B12 ∧ A'))], ['A', 'B12', 'C']);
});

// -------------------------------------------------------------------- CNF
function bruteSat(src) {
  const ast = core.parse(src);
  const vs = core.varsOf(ast);
  const n = vs.length;
  for (let i = 0; i < 2 ** n; i++) {
    const env = {};
    for (let j = 0; j < n; j++) { env[vs[j]] = ((i >> (n - 1 - j)) & 1) === 1; }
    if (core.evalNode(ast, env)) { return true; }
  }
  return false;
}

test('CNF is semantically equivalent to the original formula', () => {
  const all = { ...core.formulas, ...core.satInstances };
  for (const key of Object.keys(all)) {
    const src = all[key];
    const clauses = core.toCNF(src);
    const ast = core.parse(src);
    const vs = core.varsOf(ast);
    for (let i = 0; i < 2 ** vs.length; i++) {
      const env = {};
      for (let j = 0; j < vs.length; j++) { env[vs[j]] = ((i >> (vs.length - 1 - j)) & 1) === 1; }
      const value = core.evalNode(ast, env);
      const sat = clauses.every(cl => cl.some(l => {
        const neg = l.charAt(0) === '~';
        const v = neg ? l.slice(1) : l;
        return neg ? !env[v] : env[v];
      }));
      assert.equal(value, sat, `${key}: CNF disagrees on ${JSON.stringify(env)}`);
    }
  }
});

test('constant edges of the CNF pipeline', () => {
  assert.deepEqual(plain(core.toCNF('⊤')), []);
  assert.deepEqual(plain(core.toCNF('⊥')), [[]]);
  assert.deepEqual(plain(core.toCNF('P ∨ ⊤')), []);
  assert.deepEqual(plain(core.toCNF('P ∧ ⊤')), [['P']]);
  assert.deepEqual(plain(core.toCNF('P ∨ ⊥')), [['P']]);
});

// --------------------------------------------------------------- solvers
test('solver verdicts agree with the truth table (or brute force when capped)', () => {
  for (const key of Object.keys(core.satInstances)) {
    const tt = ask('sat', key, 'tt');
    let expected = tt.result.sat;
    if (tt.capped) {
      expected = bruteSat(core.satInstances[key]);
      assert.equal(expected, true, `${key}: capped tt should only happen on sat instances`);
    }
    for (const method of ['bt', 'dpll']) {
      const r = ask('sat', key, method);
      assert.equal(r.result.sat, expected, `${key}/${method} disagrees with tt`);
      assert.equal(r.capped, false);
      if (expected) {
        const model = r.result.model;
        const clauses = core.toCNF(core.satInstances[key]);
        for (const clause of clauses) {
          const ok = clause.some(l => {
            const neg = l.charAt(0) === '~';
            const v = neg ? l.slice(1) : l;
            return neg ? model[v] === 0 : model[v] === 1;
          });
          assert.ok(ok, `${key}/${method} returned a non-model`);
        }
      }
    }
  }
});

test('the 16-variable chain caps tt and is instant for dpll', () => {
  const tt = ask('sat', 's5', 'tt');
  assert.equal(tt.capped, true);
  assert.equal(tt.stats.rows, 50000);
  assert.equal(tt.solved, false);
  const dpll = ask('sat', 's5', 'dpll');
  assert.equal(dpll.capped, false);
  assert.equal(dpll.result.sat, true);
  assert.equal(dpll.stats.decisions, 0);
  assert.equal(dpll.stats.propagations, 16);
});

test('the frozen numbers of the classic instances', () => {
  const s3 = ask('sat', 's3', 'dpll');
  assert.deepEqual([s3.stats.decisions, s3.stats.propagations, s3.stats.conflicts], [1, 10, 2]);
  const s4bt = ask('sat', 's4', 'bt');
  assert.equal(s4bt.stats.decisions, 98);
  const s4dpll = ask('sat', 's4', 'dpll');
  assert.deepEqual([s4dpll.stats.decisions, s4dpll.stats.pures], [5, 3]);
  const s6bt = ask('sat', 's6', 'bt');
  assert.deepEqual([s6bt.stats.decisions, s6bt.stats.conflicts], [12, 13]);
  const s6dpll = ask('sat', 's6', 'dpll');
  assert.deepEqual([s6dpll.stats.decisions, s6dpll.stats.propagations], [0, 5]);
  const s2 = ask('sat', 's2', 'dpll');
  assert.equal(s2.stats.decisions, 0);
  assert.equal(s2.stats.propagations, 5);
});

test('table classification: valid formulas of every shape', () => {
  const expect = { t1: true, t2: true, t3: true, t4: true, t8: true };
  for (const key of Object.keys(expect)) {
    for (const method of ['tt', 'bt', 'dpll']) {
      const r = ask('table', key, method);
      assert.equal(r.result.valid, expect[key], `${key}/${method}`);
      assert.equal(r.result.satisfiable, true, `${key}/${method}`);
    }
  }
  const t5 = ask('table', 't5', 'tt');
  assert.equal(t5.result.satisfiable, false);
  assert.equal(t5.result.models, 0);
  const t6 = ask('table', 't6', 'tt');
  assert.deepEqual([t6.result.models, t6.result.contingent], [2, true]);
  const t7 = ask('table', 't7', 'tt');
  assert.equal(t7.result.models, 2);
});

// -------------------------------------------------------------- entailment
test('tt and resolution agree on every entailment instance', () => {
  for (const key of Object.keys(core.entailInstances)) {
    const tt = ask('entail', key, 'tt');
    const res = ask('entail', key, 'resolution');
    assert.equal(tt.result.entailed, res.result.entailed, key);
    assert.equal(tt.result.entailed, key !== 'e6', key);
  }
});

test('the counterexample is a real counterexample', () => {
  const r = ask('entail', 'e6', 'tt');
  assert.deepEqual(plain(r.result.counterexample), { P: false, Q: true });
});

test('resolution proof shapes', () => {
  const e5 = ask('entail', 'e5', 'resolution');
  assert.equal(e5.result.entailed, true);
  assert.equal(e5.stats.resolvents, 7);
  const e6 = ask('entail', 'e6', 'resolution');
  assert.equal(e6.result.entailed, false);
  assert.ok(e6.trace.some(ev => ev.op === 'saturate'));
  const e7 = ask('entail', 'e7', 'resolution');
  assert.equal(e7.stats.resolvents, 10);
  assert.equal(e7.stats.tautologies, 4);
});

// ----------------------------------------------------------------- wumpus
test('enum and fc solve the first two worlds identically', () => {
  for (const key of ['w1', 'w2']) {
    for (const method of ['enum', 'fc']) {
      const r = ask('wumpus', key, method);
      assert.equal(r.solved, true, `${key}/${method}`);
      assert.equal(r.result.gold, true);
      assert.equal(r.stats.moves, 8);
      assert.equal(r.result.score, 1002);
    }
  }
});

test('the hunt world separates complete from Horn inference', () => {
  const en = ask('wumpus', 'w3', 'enum');
  assert.equal(en.solved, true);
  assert.equal(en.stats.shot, 1);
  assert.equal(en.result.score, 982);
  assert.deepEqual([en.stats.moves, en.stats.cells], [18, 13]);
  const fc = ask('wumpus', 'w3', 'fc');
  assert.equal(fc.solved, false);
  assert.equal(fc.result.gold, false);
  assert.equal(fc.stats.shot, 0);
  assert.equal(fc.result.score, -20);
  assert.equal(fc.stats.moves, 20);
});

test('the agent never enters a deadly cell', () => {
  for (const key of Object.keys(core.wumpusWorlds)) {
    for (const method of ['enum', 'fc']) {
      const r = ask('wumpus', key, method);
      const world = core.worldOf(key);
      let wumpusDead = false;
      for (const ev of r.trace) {
        if (ev.op === 'shoot') { wumpusDead = true; }
        if (ev.op === 'move') {
          const cell = world.cells[ev.to];
          const deadly = cell === 'P' || ((cell === 'W' || cell === 'X') && !wumpusDead);
          assert.equal(deadly, false, `${key}/${method} entered deadly cell ${ev.to}`);
        }
      }
    }
  }
});

test('the shot happens only after the location is proven, at cell 14', () => {
  const r = ask('wumpus', 'w3', 'enum');
  let provenSeen = false;
  for (const ev of r.trace) {
    if (ev.op === 'infer' && ev.proven !== -1) { provenSeen = true; }
    if (ev.op === 'shoot') {
      assert.ok(provenSeen, 'shot before any proven wumpus location');
      assert.equal(ev.target, 14);
    }
  }
});

// ------------------------------------------------------- determinism & traces
test('every scenario is reproducible', () => {
  const combos = [
    ['table', 't6', 'dpll'], ['sat', 's4', 'bt'], ['sat', 's4', 'dpll'],
    ['entail', 'e7', 'resolution'], ['wumpus', 'w3', 'enum'], ['wumpus', 'w3', 'fc']
  ];
  for (const [view, instance, method] of combos) {
    const a = ask(view, instance, method);
    const b = ask(view, instance, method);
    assert.deepEqual(a, b, `${view}/${instance}/${method} not reproducible`);
  }
});

test('dpll trace replay reconstructs the model', () => {
  const r = ask('sat', 's2', 'dpll');
  const assign = {};
  for (const ev of r.trace) {
    if (['branch', 'propagate', 'pure', 'flip'].includes(ev.op)) { assign[ev.var] = ev.val; }
    else if (ev.op === 'back') { delete assign[ev.var]; }
    else if (ev.op === 'model') {
      for (const [k, v] of Object.entries(ev.model)) {
        assert.equal(assign[k] ?? v, v, 'replay diverged from the model');
      }
    }
  }
  assert.deepEqual(plain(assign), plain(r.result.model));
});

test('default state and structure are sane', () => {
  const s = core.defaultState();
  assert.deepEqual(plain(s), { view: 'wumpus', instance: 'w3', method: 'enum', budget: 50000, maxSteps: 10000 });
  assert.equal(core.defaultInstance('table'), 't2');
  assert.deepEqual([...core.methodsFor('entail')], ['tt', 'resolution']);
  assert.deepEqual([...core.methodsFor('wumpus')], ['enum', 'fc']);
  for (const key of Object.keys(core.wumpusWorlds)) {
    assert.equal(core.wumpusWorlds[key].length, 16);
    const w = core.worldOf(key);
    assert.equal(core.neighborsOf(0).length, 2);   // corner
    assert.equal(core.neighborsOf(5).length, 4);   // interior
  }
});
