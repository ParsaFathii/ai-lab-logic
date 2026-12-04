"""Tests for the Python reference implementation of the Logic Lab.

Scientific checks (semantic verification against brute force, determinism,
trace replay) plus the frozen measured behaviour of the curated scenarios.
The same scenarios are executed by the JS unit tests and by the
cross-validation script.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from ai_lab_logic import logic  # noqa: E402

SCENARIOS = json.loads((ROOT / "tests" / "js" / "scenarios.json").read_text(encoding="utf-8"))


def scen(name: str) -> dict:
    s = dict(SCENARIOS[name])
    s.pop("$note", None)
    s.pop("$comment", None)
    return s


def ask(view: str, instance: str, method: str, **override) -> dict:
    q = {"view": view, "instance": instance, "method": method,
         "budget": 50000, "maxSteps": 10000}
    q.update(override)
    return logic.run_scenario(q)


# ------------------------------------------------------------------ parser
@pytest.mark.parametrize("src,expected", [
    ("P ∧ (P → Q)", "P ∧ (P → Q)"),
    ("P & (P -> Q)", "P ∧ (P → Q)"),
    ("!!P || Q", "¬¬P ∨ Q"),
    ("~P <=> Q", "¬P ↔ Q"),
    ("P -> Q -> R", "P → Q → R"),
    ("P <-> Q <-> R", "P ↔ Q ↔ R"),
    ("P v Q" if False else "(P | Q) & R", "(P ∨ Q) ∧ R"),
    ("((P))", "P"),
    ("P→Q", "P → Q"),
    ("A1 ∧ A10", "A1 ∧ A10"),
])
def test_canonical_printing(src: str, expected: str) -> None:
    assert logic.canon(src) == expected


@pytest.mark.parametrize("src", ["P ∧", "(P", "P Q", "∧ P", "P → → Q", "", "P @ Q"])
def test_broken_formulas_raise(src: str) -> None:
    with pytest.raises(ValueError):
        logic.parse(src)


def test_variables_are_sorted_and_unique() -> None:
    ast = logic.parse("C ∧ A ∧ C ∨ B12 ∧ A")
    assert logic.vars_of(ast) == ["A", "B12", "C"]


# -------------------------------------------------------------------- CNF
def brute_models(src: str) -> set:
    ast = logic.parse(src)
    vs = logic.vars_of(ast)
    out = set()
    for i in range(2 ** len(vs)):
        env = {v: ((i >> (len(vs) - 1 - vs.index(v))) & 1) == 1 for v in vs}
        if logic.eval_node(ast, env):
            out.add(tuple(env[v] for v in vs))
    return out


@pytest.mark.parametrize("key", sorted(logic.FORMULAS) + sorted(logic.SAT_INSTANCES))
def test_cnf_is_semantically_equivalent(key: str) -> None:
    src = logic.FORMULAS.get(key) or logic.SAT_INSTANCES[key]
    clauses = logic.to_cnf(src)
    vs = logic.vars_of(logic.parse(src))
    # every original model satisfies every clause, and vice versa
    for i in range(2 ** len(vs)):
        env = {v: ((i >> (len(vs) - 1 - vs.index(v))) & 1) == 1 for v in vs}
        value = logic.eval_node(logic.parse(src), env)
        sat = all(
            any((env[logic.lit_var(l)] if not logic.lit_is_neg(l) else not env[logic.lit_var(l)])
                for l in clause)
            for clause in clauses
        )
        assert value == sat, f"{key}: CNF disagrees on {env}"


def test_cnf_normalisation_is_stable() -> None:
    for src in list(logic.FORMULAS.values()) + list(logic.SAT_INSTANCES.values()):
        c1 = logic.to_cnf(src)
        c2 = logic.to_cnf(logic.canon(src))
        assert c1 == c2
        # clauses are sorted, deduped and tautology-free
        assert c1 == sorted(c1, key=logic._clause_sort_key)
        for clause in c1:
            assert not logic.is_tautology(clause)
            assert clause == sorted(clause, key=logic._lit_sort_key)


def test_constant_edges() -> None:
    assert logic.to_cnf("⊤") == []
    assert logic.to_cnf("⊥") == [[]]
    assert logic.to_cnf("P ∨ ⊤") == []
    assert logic.to_cnf("P ∧ ⊤") == [["P"]]
    assert logic.to_cnf("P ∨ ⊥") == [["P"]]


# --------------------------------------------------------------- solvers
def brute_sat(src: str) -> bool:
    ast = logic.parse(src)
    vs = logic.vars_of(ast)
    n = len(vs)
    for i in range(2 ** n):
        env = {vs[j]: ((i >> (n - 1 - j)) & 1) == 1 for j in range(n)}
        if logic.eval_node(ast, env):
            return True
    return False


@pytest.mark.parametrize("key", sorted(logic.SAT_INSTANCES))
def test_solver_verdicts_match_truth_table(key: str) -> None:
    src = logic.SAT_INSTANCES[key]
    tt = ask("sat", key, "tt")
    expected = tt["result"]["sat"]
    if tt["capped"]:
        # the table overflowed its budget — decide the truth by brute force
        expected = brute_sat(src)
        assert expected is True, f"{key}: capped tt should only happen on sat instances"
    for method in ("bt", "dpll"):
        r = ask("sat", key, method)
        assert r["result"]["sat"] == expected, f"{key}/{method} disagrees with tt"
        assert r["capped"] is False
        if expected:
            model = r["result"]["model"]
            clauses = logic.to_cnf(src)
            for clause in clauses:
                assert any(
                    (model[logic.lit_var(l)] == 1) if not logic.lit_is_neg(l)
                    else (model[logic.lit_var(l)] == 0)
                    for l in clause
                ), f"{key}/{method} returned a non-model"


def test_tt_budget_caps_the_16_variable_chain() -> None:
    r = ask("sat", "s5", "tt")
    assert r["capped"] is True
    assert r["stats"]["rows"] == 50000
    assert r["solved"] is False
    dpll = ask("sat", "s5", "dpll")
    assert dpll["capped"] is False
    assert dpll["result"]["sat"] is True
    assert dpll["stats"]["decisions"] == 0
    assert dpll["stats"]["propagations"] == 16


def test_inference_dominates_plain_backtracking() -> None:
    for key in ("s3", "s4", "s6"):
        bt = ask("sat", key, "bt")
        dpll = ask("sat", key, "dpll")
        assert dpll["stats"]["decisions"] < bt["stats"]["decisions"], key
        assert dpll["stats"]["checks"] < bt["stats"]["checks"], key
    s6_bt = ask("sat", "s6", "bt")
    assert (s6_bt["stats"]["decisions"], s6_bt["stats"]["conflicts"]) == (12, 13)
    s6_dpll = ask("sat", "s6", "dpll")
    assert (s6_dpll["stats"]["decisions"], s6_dpll["stats"]["propagations"]) == (0, 5)


def test_unit_propagation_cascade_never_decides() -> None:
    r = ask("sat", "s2", "dpll")
    assert r["result"]["sat"] is True
    assert r["stats"]["decisions"] == 0
    assert r["stats"]["propagations"] == 5


def test_pure_literal_cascade_on_the_de_morgan_biconditional() -> None:
    r = ask("table", "t2", "dpll")
    # phase 1 (φ) and phase 2 (¬φ) are each settled by pure unit propagation
    assert r["stats"]["decisions"] == 0
    assert r["stats"]["propagations"] == 2
    assert r["stats"]["conflicts"] == 1
    assert r["result"]["valid"] is True


# -------------------------------------------------------------- entailment
@pytest.mark.parametrize("key", sorted(logic.ENTAIL_INSTANCES))
def test_entailment_methods_agree(key: str) -> None:
    tt = ask("entail", key, "tt")
    res = ask("entail", key, "resolution")
    assert tt["result"]["entailed"] == res["result"]["entailed"], key
    expected = key != "e6"
    assert tt["result"]["entailed"] == expected, key


def test_counterexample_is_a_real_counterexample() -> None:
    r = ask("entail", "e6", "tt")
    ce = r["result"]["counterexample"]
    assert ce == {"P": False, "Q": True}
    inst = logic.ENTAIL_INSTANCES["e6"]
    for p in inst["premises"]:
        assert logic.eval_node(logic.parse(p), ce) is True
    assert logic.eval_node(logic.parse(inst["conclusion"]), ce) is False


def test_e7_is_the_wumpus_corner_rule() -> None:
    r = ask("entail", "e7", "resolution")
    assert r["result"]["entailed"] is True
    assert r["stats"]["resolvents"] == 10
    assert r["stats"]["tautologies"] == 4


# ----------------------------------------------------------------- wumpus
def test_enum_and_fc_solve_the_first_two_worlds_identically() -> None:
    for key in ("w1", "w2"):
        for method in ("enum", "fc"):
            r = ask("wumpus", key, method)
            assert r["solved"] is True, f"{key}/{method}"
            assert r["result"]["gold"] is True
            assert r["stats"]["moves"] == 8
            assert r["result"]["score"] == 1002


def test_the_hunt_world_separates_complete_from_horn_inference() -> None:
    enum = ask("wumpus", "w3", "enum")
    assert enum["solved"] is True
    assert enum["stats"]["shot"] == 1
    assert enum["result"]["score"] == 982
    assert enum["stats"]["moves"] == 18
    assert enum["stats"]["cells"] == 13
    fc = ask("wumpus", "w3", "fc")
    assert fc["solved"] is False
    assert fc["result"]["gold"] is False
    assert fc["stats"]["shot"] == 0
    assert fc["result"]["score"] == -20
    assert fc["stats"]["moves"] == 20


def test_wumpus_never_enters_a_deadly_cell() -> None:
    for key in sorted(logic.WUMPUS_WORLDS):
        for method in ("enum", "fc"):
            r = ask("wumpus", key, method)
            world = logic.world_of(key)
            wumpus_dead = False
            for ev in r["trace"]:
                if ev["op"] == "shoot":
                    wumpus_dead = True
                if ev["op"] == "move":
                    cell = world["cells"][ev["to"]]
                    deadly = cell == "P" or (cell in ("W", "X") and not wumpus_dead)
                    assert not deadly, \
                        f"{key}/{method} entered deadly cell {ev['to']}"


def test_shoot_only_after_the_location_is_proven() -> None:
    r = ask("wumpus", "w3", "enum")
    proven_seen = False
    for ev in r["trace"]:
        if ev["op"] == "infer" and ev["proven"] != -1:
            proven_seen = True
        if ev["op"] == "shoot":
            assert proven_seen, "shot before any proven wumpus location"
            assert ev["target"] == 14  # (2,3) — the X cell


# ------------------------------------------------------- determinism & traces
def test_everything_is_reproducible() -> None:
    for name in SCENARIOS:
        if name.startswith("$"):
            continue
        for method in logic.METHODS[SCENARIOS[name]["view"]]:
            s = scen(name)
            s["method"] = method
            assert logic.run_scenario(s) == logic.run_scenario(s), f"{name}/{method}"


def test_truth_table_replay_reproduces_the_verdict() -> None:
    for key in ("t5", "t6", "t7"):
        r = ask("table", key, "tt")
        models = sum(1 for ev in r["trace"] if ev["op"] == "row" and ev["v"] == 1)
        assert models == r["result"]["models"], key
        assert models == r["stats"]["models"], key


def test_dpll_trace_replay_reconstructs_the_model() -> None:
    r = ask("sat", "s3", "dpll")
    assert r["result"]["sat"] is False
    r2 = ask("sat", "s2", "dpll")
    assign = {}
    for ev in r2["trace"]:
        if ev["op"] in ("branch", "propagate", "pure", "flip"):
            assign[ev["var"]] = ev["val"]
        elif ev["op"] == "back":
            assign.pop(ev["var"], None)
        elif ev["op"] == "model":
            for k, v in ev["model"].items():
                assert assign.get(k, v) == v, "replay diverged from the model"
    assert assign == {k: v for k, v in r2["result"]["model"].items()}


def test_default_state_is_sane() -> None:
    s = logic.default_state()
    assert s["view"] == "wumpus"
    assert s["instance"] == "w3"
    assert s["method"] == "enum"
    assert logic.default_instance("table") == "t2"
    assert logic.METHODS["wumpus"] == ("enum", "fc")
    assert len(logic.WUMPUS_WORLDS["w3"]) == 16
