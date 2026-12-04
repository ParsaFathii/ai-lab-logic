"""Logic Lab — Python reference implementation.

A line-by-line mirror of ``src/core.js`` (the browser core): same tokeniser,
same CNF normalisation order, same clause scans, same BFS neighbour order.
The two implementations are cross-validated on shared scenarios
(``tests/js/scenarios.json``) and must agree exactly.

Views
  table   truth-table exploration of a curated formula (methods: tt, bt, dpll)
  sat     satisfiability of a curated formula        (methods: tt, bt, dpll)
  entail  premises ⊢ conclusion by refutation        (methods: tt, resolution)
  wumpus  a logical agent exploring the Wumpus cave  (methods: enum, fc)

bt   plain backtracking over the sorted variables (no inference) — the
     baseline every improvement is measured against
dpll  unit propagation + pure-literal elimination + DLCS branching
"""

from __future__ import annotations

from typing import Dict, List, Optional, Tuple

VIEWS = ("table", "sat", "entail", "wumpus")
METHODS: Dict[str, Tuple[str, ...]] = {
    "table": ("tt", "bt", "dpll"),
    "sat": ("tt", "bt", "dpll"),
    "entail": ("tt", "resolution"),
    "wumpus": ("enum", "fc"),
}

# ---------------------------------------------------------------- instances
FORMULAS: Dict[str, str] = {
    "t1": "(P ∧ (P → Q)) → Q",
    "t2": "¬(P ∧ Q) ↔ (¬P ∨ ¬Q)",
    "t3": "(P ∧ (Q ∨ R)) ↔ ((P ∧ Q) ∨ (P ∧ R))",
    "t4": "(P → Q) ∨ (Q → P)",
    "t5": "(P ∨ Q) ∧ ¬P ∧ ¬Q",
    "t6": "(P ∨ Q) ∧ (¬P ∨ ¬Q)",
    "t7": "(P ↔ Q) ∧ (¬P ↔ R)",
    "t8": "((P → Q) ∧ (Q → R)) → (P → R)",
}

SAT_INSTANCES: Dict[str, str] = {
    "s1": "P ∧ ¬P",
    "s2": "(A1 → A2) ∧ (A2 → A3) ∧ (A3 → A4) ∧ (A4 → A5) ∧ A1",
    "s3": "((P11 ∨ P12) ∧ (P21 ∨ P22) ∧ (P31 ∨ P32) ∧ (¬P11 ∨ ¬P21) ∧ (¬P11 ∨ ¬P31) ∧ (¬P21 ∨ ¬P31) ∧ (¬P12 ∨ ¬P22) ∧ (¬P12 ∨ ¬P32) ∧ (¬P22 ∨ ¬P32))",
    "s4": "((P11 ∨ P12 ∨ P13) ∧ (P21 ∨ P22 ∨ P23) ∧ (P31 ∨ P32 ∨ P33) ∧ (P41 ∨ P42 ∨ P43) ∧ (¬P11 ∨ ¬P21) ∧ (¬P11 ∨ ¬P31) ∧ (¬P11 ∨ ¬P41) ∧ (¬P21 ∨ ¬P31) ∧ (¬P21 ∨ ¬P41) ∧ (¬P31 ∨ ¬P41) ∧ (¬P12 ∨ ¬P22) ∧ (¬P12 ∨ ¬P32) ∧ (¬P12 ∨ ¬P42) ∧ (¬P22 ∨ ¬P32) ∧ (¬P22 ∨ ¬P42) ∧ (¬P32 ∨ ¬P42) ∧ (¬P13 ∨ ¬P23) ∧ (¬P13 ∨ ¬P33) ∧ (¬P13 ∨ ¬P43) ∧ (¬P23 ∨ ¬P33) ∧ (¬P23 ∨ ¬P43) ∧ (¬P33 ∨ ¬P43))",
    "s5": "(A1 → A2) ∧ (A2 → A3) ∧ (A3 → A4) ∧ (A4 → A5) ∧ (A5 → A6) ∧ (A6 → A7) ∧ (A7 → A8) ∧ (A8 → A9) ∧ (A9 → A10) ∧ (A10 → A11) ∧ (A11 → A12) ∧ (A12 → A13) ∧ (A13 → A14) ∧ (A14 → A15) ∧ (A15 → A16) ∧ A1",
    "s6": "(A ∨ B) ∧ (¬A ∨ C) ∧ (¬B ∨ C) ∧ (¬C ∨ D) ∧ (¬D ∨ E) ∧ (¬E ∨ F) ∧ ¬F",
}

ENTAIL_INSTANCES: Dict[str, Dict[str, object]] = {
    "e1": {"premises": ["P → Q", "P"], "conclusion": "Q"},
    "e2": {"premises": ["P → Q", "Q → R"], "conclusion": "P → R"},
    "e3": {"premises": ["P → Q", "¬Q"], "conclusion": "¬P"},
    "e4": {"premises": ["P ∨ Q", "¬P"], "conclusion": "Q"},
    "e5": {"premises": ["W → (R ∨ S)", "¬S", "W"], "conclusion": "R"},
    "e6": {"premises": ["P ∨ Q", "¬P"], "conclusion": "¬Q"},
    "e7": {"premises": ["B ↔ (P12 ∨ P21)", "¬B"], "conclusion": "¬P12 ∧ ¬P21"},
}

# 4x4 caves, row-major from the top-left; the agent starts at (0, 0).
# '.' empty, 'P' pit, 'W' wumpus, 'G' gold, 'X' wumpus and gold together.
WUMPUS_WORLDS: Dict[str, str] = {
    "w1": "..P." + "..G." + "...P" + ".P..",
    "w2": "...." + "..GP" + "...." + "P.W.",
    "w3": "...P" + "...." + "...." + "..X.",
}
