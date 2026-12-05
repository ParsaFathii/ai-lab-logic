# Changelog

All notable changes to this project are documented here. The format follows
Keep a Changelog (https://keepachangelog.com/en/1.1.0/) and the project uses
Semantic Versioning (https://semver.org/).

## [1.0.0] - 2026-12-04

### Added
- A propositional-logic core: tokenizer and recursive-descent parser with
  Unicode and ASCII operators, precedence-aware canonical printing, truth
  evaluation, and an equivalence-preserving CNF pipeline (eliminate ↔ and →,
  De Morgan, distribute, deduplicate, drop tautologies).
- Three SAT methods on the same formula: exhaustive truth-table counting,
  plain chronological backtracking, and DPLL with unit propagation,
  pure-literal elimination and DLCS branching — all emitting a replayable
  event trace (row / branch / propagate / pure / flip / conflict / back /
  model / unsat / phase / cap).
- An entailment checker by refutation: resolution over CNF(premises) +
  CNF(¬conclusion) with tautology and duplicate filtering, the empty clause
  as proof, saturation as refutation — plus the truth-table alternative that
  hunts and exhibits the counterexample.
- The Wumpus cave: a 4x4 world with pits, a wumpus and gold; a logical agent
  with the perceive → infer → BFS → move loop, gold grabbing, a
  proven-location arrow shot and the climb-out, driven by two interchangeable
  inference engines — complete frontier model enumeration and Horn forward
  chaining over definite clauses.
- 24 curated instances: 8 truth-table formulas, 6 SAT instances (including
  pigeonhole 3/2 and 4/3, a 16-variable unit-propagation chain that
  overflows the 50,000-row counting budget, and the "dominoes" trap),
  7 entailment arguments (including a saturating non-entailment and the
  wumpus calm-corner rule) and 3 caves ending with "The hunt", where the
  complete agent shoots and wins (score 982) while the Horn agent tours its
  safe region and climbs out empty-handed (score −20).
- A bilingual demo (fa/rtl default, en/ltr) with light/dark themes and four
  canvas painters: the windowed truth table with model/counterexample
  highlighting, the phased DPLL search tree (decisions, propagations, pure
  literals, conflicts, model), the resolution derivation graph wired to its
  parents down to the empty clause, and the Wumpus cave with its live
  knowledge map — plus stat chips, an event log, an all-methods comparison
  table and keyboard shortcuts (Space, S, N, 1/2/3/4).
- A Python reference implementation mirroring the browser core line by line,
  61 pytest tests and 19 node:test tests on the exact shipped code, and a
  cross-validation harness asserting that all 62 scenario-method
  combinations agree bit for bit, traces included.
- Project tooling: the self-contained page builder (Vazirmatn inlined
  base64), a static server, the media recorder (4 screenshots + an animated
  GIF from the real page) and a repository hygiene checker wired into CI.

### Fixed
- Stench percepts from before the arrow shot no longer invalidate models of
  the dead-wumpus world (the past stays consistent; only live-wumpus worlds
  are filtered), which previously made every frontier cell look safe for one
  inference round.
- Canvas text is forced LTR so negated literals print as ¬X rather than
  mirroring inside the RTL document.

[1.0.0]: https://github.com/ParsaFathii/ai-lab-logic/releases/tag/v1.0.0
