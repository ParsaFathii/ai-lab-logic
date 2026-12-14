# Logic Lab — from truth tables to the Wumpus World

Four parts on one page: a truth table for eight selected formulas (from modus ponens and the De Morgan dual to surprising tautologies), satisfiability with three methods (full enumeration, plain backtracking and DPLL with unit propagation, pure literal and DLIS), entailment proofs by resolution against model counting, and a logic agent in the 4×4 Wumpus World with two inference engines. I built it for the AI course to see "deriving before deciding" in action.

**Live demo:** <https://parsafathii.github.io/ai-lab-logic/>

![desktop](docs/media/screenshot-desktop-en.png)

The numbers are telling: on the pigeonhole formula (three pigeons, two holes) full enumeration checks all 64 rows while DPLL reaches the same unsatisfiability with one decision and 10 unit propagations; on a 16-variable chain, enumeration stalls at row 50,000 but DPLL finishes with 16 unit propagations and zero decisions. And in the cave: full model counting pins down the wumpus and shoots; the naive forward-chaining engine comes back empty-handed. Bilingual (Persian/English) and fully offline.

## Repo layout

- `src/` — algorithm core and demo UI
- `python/ai_lab_logic/` — Python reference implementation
- `tests/js/` and `python/tests/` — tests in both languages
- `scripts/build.py` — builds the self-contained `index.html`
- `scripts/tools.py` — `serve` / `cross` / `record` / `check`
- `docs/media/` — screenshots and the demo GIF

## Running locally

```bash
python -I scripts/build.py
python -I scripts/tools.py serve
```

The JavaScript core and the Python reference are cross-validated via `python -I scripts/tools.py cross`.

## The rest of the series

[Search](https://github.com/ParsaFathii/ai-lab-search) · [Games](https://github.com/ParsaFathii/ai-lab-game) · [CSP](https://github.com/ParsaFathii/ai-lab-csp) · [MDP](https://github.com/ParsaFathii/ai-lab-mdp)

[فارسی](README.md) · License: [MIT](LICENSE)
