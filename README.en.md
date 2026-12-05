# Logic Lab — Propositional Reasoning, Interactively

![CI](https://github.com/ParsaFathii/ai-lab-logic/actions/workflows/ci.yml/badge.svg)
![Live Demo](https://img.shields.io/badge/Live_Demo-online-0d9488)
![License](https://img.shields.io/badge/License-MIT-green)

The fourth project of the "AI Learning Labs" collection: an interactive, bilingual (Persian/English) laboratory for the AI course that visualises **propositional logic and reasoning** in four sections — truth tables, satisfiability with DPLL search, entailment proofs by resolution, and a logical agent in the Wumpus cave — all running, comparing and replaying step by step in a single page:

- **Truth table** — eight curated formulas (modus ponens, De Morgan, the surprise tautology, …); rows fill in one by one and models light up
- **Satisfiability** — three methods on one formula: exhaustive counting, plain backtracking, and DPLL with unit propagation, pure-literal elimination and DLCS branching
- **Entailment** — proving "premises ⊢ conclusion" by resolution (clause by clause down to the empty clause) against exhaustive counting that hunts the counterexample
- **Wumpus cave** — a logical agent in a 4×4 cave with two inference engines: complete model enumeration (which pins the wumpus and shoots) and forward chaining (which climbs out empty-handed!)

The online version needs no installation: **https://parsafathii.github.io/ai-lab-logic/**

Earlier projects in this collection: [Search Lab](https://github.com/ParsaFathii/ai-lab-search), [Game Lab](https://github.com/ParsaFathii/ai-lab-game) and [CSP Lab](https://github.com/ParsaFathii/ai-lab-csp)

---

## 1. Project Overview

This repository is a "laboratory", not a code sample. The page is built as a single self-contained HTML file; no network requests, no CDN, no tracking — everything (the Persian font, the styles, the algorithm core and the UI) lives inside that one file. You can carry `index.html` on a flash drive and run it offline at full fidelity.

You pick a section (truth table, satisfiability, entailment or the Wumpus cave), a curated instance and a method, then press "Run". The algorithm core computes everything instantly, produces an event-by-event trace (table rows, decisions, unit propagations, flips and conflicts, fresh resolution clauses with their parents, percepts, inferences and agent moves) and the UI replays that trace in the exact order it happened: truth-table rows light up one by one; the DPLL search tree grows step by step and turns its conflicts red; resolution clauses get wired to their parents until the empty clause appears; and the cave agent walks cell by cell while the knowledge map beneath it (safe, possible pit, possible wumpus, unknown) keeps changing colour.

Two parallel implementations of the core exist: a pure JavaScript core that runs in the page and a Python reference implementation with line-by-line identical behaviour. The two are "cross-validated" on 62 combinations (24 scenarios × the methods applicable to each section) and must agree to the last bit — including the event traces themselves. That strictness is what lets you trust the numbers in the tables.

## 2. Educational Objective

The goal is to take a student from "memorising inference rules" to "seeing them work". When the comparison table shows that on the 16-variable chain exhaustive counting gives up after 50,000 rows while DPLL settles the same answer with 16 unit propagations and zero decisions, "unit propagation shrinks the search" stops being a slogan — it has a number. And when two agents with two inference engines enter the same cave and one returns with the gold and a well-timed arrow while the other tours its entire safe region and climbs out with nothing, you never forget the difference between "complete" and "Horn".

Three concrete goals:

1. **Structural intuition**: see formulas, models, satisfiability, validity and entailment on real instances, and watch the agent's knowledge accumulate cell by cell.
2. **Correctness and power**: know which method always answers (counting, backtracking, DPLL), which one only explains success (resolution and saturation), and which is incomplete for what (Horn forward chaining).
3. **Measurement skill**: learn to cost a run in rows, decisions, propagations, conflicts, resolution attempts — and to attribute each improvement to its cause.

## 3. University Concepts Covered

- Propositional logic: syntax (¬, ∧, ∨, →, ↔, ⊤, ⊥), models, satisfiability, validity, contingency
- Entailment, counterexamples, and its reduction to unsatisfiability of "premises ∧ ¬conclusion"
- Exhaustive model counting (truth-table enumeration) and its 2ⁿ blow-up
- Conversion to conjunctive normal form: eliminating ↔ and →, De Morgan, distributing ∧ over ∨
- Chronological backtracking over variable assignments and clause conflict detection
- The DPLL algorithm: unit propagation, pure-literal elimination, DLCS variable selection
- Resolution proofs: the resolution rule, the empty clause, tautology/duplicate filtering, saturation
- The Wumpus world: percepts as sentences, a knowledge base, proven safety, BFS over safe cells
- Complete inference by model enumeration vs. Horn forward chaining over definite clauses
- Computation budgets (row/step caps) as a hands-on feel for exponential complexity

## 4. Learning Objectives

After working with this lab you should be able to:

1. Parse a propositional formula, build its truth table by hand, and convert it to an equivalent CNF.
2. Explain why DPLL reaches a model of the 16-variable chain with zero decisions while exhaustive counting does not fit in budget.
3. Write the resolution proof of a simple entailment step by step and say what saturation means.
4. Build the knowledge base of a Wumpus cave from percepts and explain why "no breeze at two adjacent cells" proves the corner cell safe.
5. Explain why the forward-chaining agent cannot pin the wumpus in "The hunt" while the model-enumeration agent can.
6. Read the comparison-table numbers (decisions, propagations, conflicts, proof length, score) and rank the methods from them.

## 5. Prerequisites

- Basic acquaintance with propositional logic (the connectives and truth/falsity of sentences)
- Basic search concepts (backtracking, BFS) — see this collection's [Search Lab](https://github.com/ParsaFathii/ai-lab-search)
- For the Python side: elementary Python and pytest
- No prior exposure to SAT solvers or the Wumpus world is assumed; the page explains everything

## 6. Intuitive Explanation

Logic is "the calculus of talking about things you cannot see". In the Wumpus cave you only *see* breezes and stenches; the pits and the monster stay invisible. What saves you is that small percepts yield big conclusions: "no breeze here, so none of its neighbours is a pit", "two calm cells around that corner, so the corner itself is safe". The lab shows exactly that: under each cell you see the colour of the agent's current knowledge — green means proven safe, yellow means a pit is still possible, grey means not decided yet.

The first two sections scale the same intuition to algorithms: a truth table means "try every possible world, one by one"; DPLL means "conclude everything you can before you dare to branch". Resolution is inference by contradiction: to prove the premises entail the conclusion, assume the opposite and show it collapses.

## 7. Mathematical Foundations

**Syntax and models.** Formulas are built from propositional variables: every variable is a formula; if φ is, so is ¬φ; if φ and ψ are, so are (φ∧ψ), (φ∨ψ), (φ→ψ), (φ↔ψ). A **model** m maps variables to {0,1}; the valuation m ⊨ φ is standard, in particular m ⊨ (φ→ψ) whenever m ⊭ φ or m ⊨ ψ.

**The three questions.** With S = {m : m ⊨ φ}:

- satisfiable: S ≠ ∅ (at least one model)
- valid (tautology): S = all models (every assignment)
- contingent: neither; 1 ≤ |S| ≤ 2ⁿ−1

**Entailment.** Γ ⊨ φ iff every model satisfying all premises of Γ satisfies φ. Equivalently, (Γ ∧ ¬φ) is unsatisfiable — this equivalence is what makes resolution proofs possible.

**Conjunctive normal form.** Every formula converts to an equivalent CNF: (l₁∨…∨lₖ) ∧ … with each lᵢ a variable or its negation. The pipeline: (φ↔ψ) → (¬φ∨ψ)∧(φ∨¬ψ); (φ→ψ) → (¬φ∨ψ); push ¬ inward via ¬(φ∧ψ) ≡ ¬φ∨¬ψ and ¬¬φ ≡ φ; distribute φ∨(ψ∧χ) ≡ (φ∨ψ)∧(φ∨χ).

**The resolution rule.** From clauses C₁ ∪ {x} and C₂ ∪ {¬x} derive (C₁ ∪ C₂). Refutation: Γ ⊨ φ is proven if the empty clause (⊥) is derivable from CNF(Γ) ∪ CNF(¬φ); if that set saturates without producing ⊥, then Γ ⊭ φ.

**The Wumpus agent.** Cells C = {(x,y) : 0≤x,y<4}; perceiving cell v adds Breeze(v) ↔ ∃p∈N(v): Pit(p) and Stench(v) ↔ Wumpus ∈ N(v) (with a single wumpus) to the KB. A cell c is safe when KB ⊨ ¬Pit(c) ∧ ¬Wumpus(c). The complete engine checks this by enumerating every frontier world consistent with the KB; the Horn engine closes only definite-structural rules such as "no-breeze at a and no-breeze at b (both adjacent to c) → no pit at c".

## 8. The Algorithm

Seven methods live in the core:

1. **Exhaustive counting (tt)** — enumerates all 2ⁿ assignments in binary order and evaluates the formula in each; yields model count, satisfiability and validity at once.
2. **Plain backtracking (bt)** — assigns variables alphabetically, true first; after each assignment all clauses are checked, and the moment some clause has every literal false (a conflict) it undoes and flips the latest decision.
3. **DPLL (dpll)** — that same backtracking plus three rules: **unit propagation** (a clause with one free variable forces it, and forcing cascades), **pure literal** (a variable surviving with a single polarity takes that value), and **DLCS branching** (most frequent variable among unsatisfied clauses, ties by name).
4. **Resolution (resolution)** — builds CNF(Γ) ∪ CNF(¬φ) and resolves every clause against all earlier ones; tautological and duplicate resolvents are skipped, the empty clause proves entailment, and a full sweep with nothing new means saturation (not entailed).
5. **Complete inference (enum)** — for the cave: enumerates every (wumpus location × frontier pits) possibility and keeps those reproducing every breeze/stench exactly; a cell no consistent world endangers is safe, and if the wumpus sits in the same cell in every world, its location is pinned.
6. **Forward chaining (fc)** — restricts knowledge to definite clauses and closes them greedily: start from percept facts, fire every rule whose body is complete.
7. **The Wumpus agent** — the perceive → infer → pick the nearest safe unvisited cell by BFS → move loop; grabs the gold, shoots the moment the wumpus location is proven, and climbs out.

## 9. Step-by-Step Walkthrough

Watch "The hunt" (Wumpus cave, world w3, complete inference) — the cave whose gold sits with the wumpus at (2,3):

1. **Perceive (0,0)**: no breeze, no stench. First inference: cells (1,0) and (0,1) hold no pit and no wumpus in any consistent world → they turn green.
2. **Move to (1,0)**, perceive calm → (2,0) and (1,1) are proven safe too.
3. **Move to (2,0)**: now there **is a breeze** (a pit at (3,0)); inference says "at least one of (3,0) and (2,1) is a pit" → both turn yellow and the agent steps nowhere near them.
4. The agent works its way down the right side through (1,1), (2,1), (2,2), …; at (2,2) it smells a **stench**: the wumpus is among this cell's neighbours.
5. Perception by perception, the set of "possible wumpus cells" shrinks until only (2,3) remains → the **wumpus location is pinned**, the agent **shoots**, and the gold cell becomes safe.
6. The agent grabs the gold and takes the shortest safe route back to (0,0) and climbs out: **18 moves, 13 cells, score 982**.

The same cave with Horn forward chaining: the agent closes every definite clause it has and still secures a large part of the cave, but a stench only says the wumpus is *one of* these cells — a disjunction no definite clause captures. The wumpus is never pinned, no arrow flies, and after 20 moves the agent climbs out empty-handed (score −20).

## 10. Pseudocode

The DPLL core (the exact version replayed in the page):

```text
function DPLL(clauses, assign):
    loop:
        if conflict: backtrack (flip last decision)
        if all clauses satisfied: return assign
        if a clause is unit (x):
            assign x <- forced value        // unit propagation
            continue
        if literal L occurs only positively
           or only negatively:
            assign L's variable            // pure literal
            continue
        var <- most frequent variable
                 in unsatisfied clauses    // DLCS
        assign[var] <- true   (else false)
```

Refutation by resolution:

```text
S <- CNF(premises) + CNF(¬conclusion)
scan every clause i against every j < i:
    for each literal x in S[i] with ¬x in S[j]:
        R <- (S[i]-x) ∪ (S[j]-¬x)
        if R = ∅ : return ENTAILED (refutation!)
        if R tautology or already in S: skip
        S <- S ∪ {R}
a full scan with nothing new:
    return NOT ENTAILED (saturation)
```

Complete cave inference (model enumeration):

```text
frontier <- unvisited cells next to visited ones
for wumpus in {nowhere} + frontier:
    for each pit-assignment over frontier:
        if every breeze/stench percept is
           exactly reproduced:
            record which cells are pits
            record where the wumpus is
cell is safe  <=>  no consistent world
                  puts a pit or the wumpus there
```

Forward chaining:

```text
facts <- percept facts
             (no breeze at v, no stench at v)
rule: no-breeze at a, no-breeze at b,
      both adjacent to c  ->  no pit at c
rule: no-stench at a, no-stench at b,
      both adjacent to c  ->  no wumpus at c

repeat: fire every rule whose body is
        complete, add its head
safe(c) <- no-pit(c) and no-wumpus(c)
```

The full pseudocode of every method (including exhaustive counting and plain backtracking) is shown in the page itself when you select the method.

## 11. Time and Space Complexity

| Method | Time | Space |
|---|---|---|
| Exhaustive counting | Θ(2ⁿ) evaluations — e.g. 16 variables → 65,536 rows (does not fit the 50,000 budget!) | Θ(n) |
| Plain backtracking | O(2ⁿ) worst case; on unsatisfiable instances each conflict prunes a subtree | Θ(n) plus the decision stack |
| DPLL | same worst case, but unit propagation and pure literals collapse structured instances to polynomial work; the 16-variable chain: 16 steps | Θ(n) |
| Resolution | the clause count can grow exponentially (2^|initial clauses|); ≤ 22 attempts on this lab's instances | Θ(all clauses) |
| Complete cave inference | each round: O(2^|frontier| × (|frontier|+1)) models; a 4×4 frontier tops out around ~8 cells → ~2,300 models worst case | Θ(1) |
| Forward chaining | linear in rules and facts (each rule fires at most once) | Θ(|rules|) |
| Wumpus agent | one inference round plus a BFS over 16 cells per move | Θ(1) |

The teaching point: the comparison table's "steps" column puts every method's unit of work side by side — on pigeonhole 4-into-3, plain backtracking takes 98 decisions where DPLL needs 5 decisions and 40 propagations to prove the same "unsatisfiable".

## 12. Architecture and Project Structure

```text
ai-lab-logic/
├── src/
│   ├── core.js        # the pure algorithm core (no DOM/network/clock/randomness)
│   ├── ui.js          # UI layer: four canvas painters, trace replay, bilingual
│   ├── meta.json      # configuration and the fa/en string table (192 keys)
│   └── styles.css     # design system: light/dark, RTL/LTR, responsive to 390px
├── python/
│   ├── ai_lab_logic/logic.py   # the Python reference (line-by-line mirror of core.js)
│   └── tests/test_logic.py     # 61 pytest tests: semantic soundness, determinism, frozen numbers
├── tests/js/
│   ├── logic.test.mjs          # 19 node:test tests on the exact code shipped in index.html
│   ├── extract_core.mjs        # pulls #lab-core out of index.html and runs it in a vm
│   └── scenarios.json          # the 24 shared cross-validation scenarios
├── scripts/
│   ├── build.py       # builds the self-contained index.html (Vazirmatn font inlined base64)
│   └── tools.py       # serve / cross (62 combinations) / record / check
├── docs/media/        # screenshots and the GIF — produced only by tools.py record
└── index.html         # the built output (self-contained; regenerate with build.py)
```

The data flow is one-directional: `runScenario` computes the whole run instantly and returns an event trace; the UI only replays that trace and holds no algorithmic logic of its own — so what you see is exactly what the tests and the cross-validation verified.

## 13. Screenshots

Desktop view of the "Wumpus cave" section after "The hunt" finished with complete inference — the coloured knowledge map, the stat chips and the event log:

![Desktop — the Wumpus cave after the hunt](docs/media/screenshot-desktop-fa.png)

The comparison table of the two inference engines on the same cave — "gold: yes" vs "gold: no" at a glance:

![Comparison table](docs/media/screenshot-desktop-fa-compare.png)

The English (LTR) view:

![English view](docs/media/screenshot-desktop-en.png)

Mobile view (390px):

![Mobile view](docs/media/screenshot-mobile-fa.png)

## 14. Recorded GIFs

The complete run of "The hunt" by the forward-chaining agent — the same cave, but this time without the power to pin the wumpus; the agent explores its whole safe region and climbs out empty-handed (for the happy ending of the same story, run the default complete-inference playback in the online demo):

![GIF of the forward-chaining agent in the cave](docs/media/demo.gif)

## 15. Live Demo

**https://parsafathii.github.io/ai-lab-logic/**

No installation, no server, no network request after loading; works on mobile browsers too.

## 16. Using the Online Demo

1. Pick a **section** (keys 1–4): truth table, satisfiability, entailment or the Wumpus cave.
2. Choose an **instance** — from "Modus ponens" to "Pigeonhole 4 into 3" and "The hunt".
3. Switch the **method**, press "Run" (Space); step event by event with "Step" (S) and restart with "Reset" (N).
4. Tune the playback speed (×0.5–×8); long traces (like 50,000 counted rows) play back in automatic batches.
5. Press "Compare all methods" to run every method of the section on the same instance, side by side.
6. The quick-theory panel and the current method's pseudocode are always in the side column.

Cave colour legend: green = proven safe; yellow = possible pit; orange/red = possible wumpus (or a pinned hazard lettered P/W); grey = unknown; waves = breeze; red arcs = stench; golden diamond = gold; red cross = the dead wumpus.

## 17. Local Installation and Running

```bash
git clone https://github.com/ParsaFathii/ai-lab-logic.git
cd ai-lab-logic

# build the self-contained page (downloads and caches the font on first run)
python3 -I scripts/build.py

# tests
python3 -m pip install pytest
python3 -m pytest python/tests -q

# JS tests (needs Node 18+)
node --test tests/js/logic.test.mjs

# JS-vs-Python cross-validation (62 combinations)
python3 -I scripts/tools.py cross

# serve locally and open the page
python3 -I scripts/tools.py serve
# then http://127.0.0.1:8000/index.html
```

To regenerate the media (needs Playwright + Chromium + ffmpeg):

```bash
python3 -m pip install playwright
python3 -m playwright install chromium
python3 -I scripts/tools.py record
```

## 18. Worked Examples

**Example 1 — the De Morgan truth table (t2):** ¬(P ∧ Q) ↔ (¬P ∨ ¬Q) has two variables, four rows, and every row evaluates to 1; verdict: **valid**. Run the same formula with DPLL: the page draws the two phases (φ and ¬φ) stacked; phase one reaches a model with one unit propagation, phase two hits a conflict — ¬φ is unsatisfiable, so φ is valid.

**Example 2 — pigeonhole (s3):** three pigeons, two holes. The formula says every pigeon sits in one of the two holes (P11∨P12, …) and no hole holds two (¬P11∨¬P21, …). Exhaustive counting sees all 64 rows: zero models. DPLL takes a single decision, ten unit propagations and two conflicts to prove the same.

**Example 3 — the 16-variable chain (s5):** A1→A2→…→A16 plus A1. The only model is all-true. Counting stops at row 50,000 (of 65,536); DPLL propagates 16 times and never decides.

**Example 4 — the sprinkler argument (e5):** premises: "if the ground is wet, it rained or the sprinkler ran", "the sprinkler did not run", "the ground is wet"; conclusion: "it rained". Resolution reaches the empty clause keeping 7 clauses; counting finds no row with the premises true and the conclusion false.

**Example 5 — not entailed (e6):** premises "P∨Q" and "¬P", claimed conclusion "¬Q". Resolution produces one duplicate resolvent, nothing new, and **saturates**; counting exhibits the counterexample P=0, Q=1 (premises true, conclusion false) — the entailment fails, and "no proof" here means "there is a counterexample".

## 19. Suggested Experiments

1. Step "Dominoes" (s6) under plain backtracking one event at a time (S) and watch where each conflict lands in the tree; repeat with DPLL — you will feel "branching blind" versus "concluding before deciding".
2. In the truth-table section run t4, (P→Q)∨(Q→P); both halves are contingent yet the whole is valid — ask why.
3. In the satisfiability comparison, look at s4 (pigeonhole 4 into 3): 98 backtracking decisions versus 5 for DPLL — with exhaustive counting in the same table.
4. In the entailment section, follow the clause order of the e7 proof (the cave rule) in the event log: which two parents produced each clause?
5. Run "The hunt" with both engines and compare; then try world w2 — where the wumpus is so remote it is never even smelled.
6. During cave playback, press "Step" a few times and match each colour change on the knowledge map to the percept that caused it.

## 20. Student Exercises

1. Build the truth table of (P ↔ Q) ↔ R by hand and count the models; check with the lab.
2. Convert a four-variable XOR into CNF and decide its satisfiability with DPLL.
3. Show which new clauses resolution derives on e1 (modus ponens) before reaching the empty clause.
4. Design a 4×4 cave in which the complete agent must pass *beside* (not through) the wumpus cell to reach the gold; try it with the enum engine.
5. Modify world w1 (move one pit) so the forward-chaining agent can no longer reach the gold while the complete agent still can; demonstrate with both engines.
6. Prove that plain backtracking is complete (it finds a model whenever one exists) and construct a family of formulas on which its decision count grows exponentially.

## 21. Conceptual Questions

1. Why does "phase two turning out unsatisfiable" mean the formula is valid?
2. What separates unit propagation from the pure-literal rule? Which of them must be undone on a failed branch, and why?
3. If resolution saturates, what do we know about the entailment and what do we not know?
4. Why is "breeze at cell v" not a definite clause while "no breeze at v" can be the body of one?
5. The forward-chaining agent sees many safe cells in "The hunt" — is its problem incompleteness or unsoundness? What is the difference?
6. Why is counting hopeless at 16 variables while DPLL is instant — point at the structure of the chain.

## 22. Answers and Solution Hints

1. (P↔Q)↔R has three variables, an 8-row table and 4 models; the lab also shows 4/8.
2. Four-variable XOR = "an odd number of variables are true"; its standard CNF has 8 clauses of 4 literals (each clause forbids one sign pattern); satisfiable, and DPLL finds a model in a few decisions. (If you wrote 3-literal clauses, that is the three-variable XOR — 4 models.)
3. e1: clauses {¬P∨Q, P, ¬Q}; resolving P with ¬P∨Q gives Q; resolving Q with ¬Q gives ⊥; a proof with two new clauses.
4. Passing beside the wumpus needs the adjacent cell *proven* safe; with the enum engine that requires a neighbouring cell with no observed stench (no consistent world puts the wumpus there) — place the pit so the forced route goes through such a cell.
5. Hint: put the gold behind a cell whose safety needs the *shot* wumpus removed, like the w3 pattern — forward chaining can never get there.
6. Completeness: backtracking systematically walks the whole assignment space; for exponential growth, chain variables whose values are only exposed by a conflict at the end of the chain (that is exactly "Dominoes": 12 decisions for 6 variables).

## 23. Common Pitfalls and Key Points

- **"DPLL is faster" overstates it**: DPLL is exponential in the worst case; its edge is on structured instances (chains, many units). Always read the "steps" column instead of a blanket claim.
- **Resolution is for proving**: "saturation" means the entailment does **not** hold (propositional logic is decidable); saturation is an answer, not a failure.
- **Equivalent vs. equisatisfiable CNF**: this lab's conversion is *equivalent* (that is why the truth table of formula and CNF match exactly). Industrial pipelines use Tseitin, which preserves only satisfiability.
- **The budget is part of the lesson**: when counting stops at 50,000 rows on s5 that is not a bug; "capped" means "did not fit" and it *is* the exponential-growth lesson.
- **Determinism**: the core has no randomness; every run (browser, node, Python) is bit-identical — that is the cross-validation contract.
- In the cave, the agent never enters a cell that is not *proven* safe; the natural consequence: it may fail to get the gold (like fc in the hunt) but it never dies.

## 24. References

- Russell, S. & Norvig, P., *Artificial Intelligence: A Modern Approach*, 4th ed., Pearson, 2021 — chapter 7 (Logical Agents) for propositional logic, resolution and the Wumpus world, and chapter 9 for the road ahead.
- Davis, M. & Putnam, H., "A Computing Procedure for Quantification Theory", *Journal of the ACM*, 7(3), 1960 — and the Davis–Logemann–Loveland (DPLL) variant of 1962: the origin of unit propagation and pure literals.
- Robinson, J. A., "A Machine-Oriented Logic Based on the Resolution Principle", *Journal of the ACM*, 12(1), 1965 — the resolution rule.
- Biere, A., Heule, M., van Maaren, H. & Walsh, T. (eds.), *Handbook of Satisfiability*, 2nd ed., IOS Press, 2021 — for what DPLL became: CDCL and clause learning.
- Papadimitriou, C. H., *Computational Complexity*, Addison-Wesley, 1994 — SAT's place in complexity theory.

## 25. Contributing

Contributions are welcome! Ground rules:

1. **The core stays pure**: `src/core.js` and `python/ai_lab_logic/logic.py` must not touch the DOM, the network, the clock or randomness — determinism is the cross-validation contract.
2. Every UI string goes into `src/meta.json` in **both** languages; the repo check fails on missing keys.
3. Every behaviour needs a test; a bug fix comes with the test that would have caught it.
4. The curated instances (formulas, caves) live identically in the JS and Python mirrors and their measured behaviour is frozen in the tests; change them only through a PR that updates both mirrors and the frozen numbers together.
5. Media in `docs/media/` is only produced by `python3 -I scripts/tools.py record` from the real page.
6. Keep the single-file promise: `index.html` stays self-contained (no CDN, no external requests, CSP unchanged).

Before a PR, all of these must pass: `build.py`, `pytest`, `node --test`, `tools.py cross` and `tools.py check`.

## 26. License and Copyright

This project is released under the **MIT** license — full text in [LICENSE](LICENSE).

Copyright (c) 2026 Parsa Fathi

The Vazirmatn font (SIL OFL 1.1) is embedded in the page; its license text is in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and `assets/fonts/OFL.txt`.
