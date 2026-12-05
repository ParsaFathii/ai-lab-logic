"""AI Learning Labs — Logic Lab (Python reference implementation)."""

from .logic import (ENTAIL_INSTANCES, FORMULAS, METHODS, SAT_INSTANCES, VIEWS,
                    WUMPUS_WORLDS, canon, default_instance, default_state,
                    entail_clauses, eval_node, neighbors_of, parse, print_node,
                    run_resolution, run_scenario, run_wumpus, solve_bt,
                    solve_dpll, to_cnf, tokenize, vars_of, world_of)

__all__ = ["ENTAIL_INSTANCES", "FORMULAS", "METHODS", "SAT_INSTANCES", "VIEWS",
           "WUMPUS_WORLDS", "canon", "default_instance", "default_state",
           "entail_clauses", "eval_node", "neighbors_of", "parse", "print_node",
           "run_resolution", "run_scenario", "run_wumpus", "solve_bt",
           "solve_dpll", "to_cnf", "tokenize", "vars_of", "world_of"]
__version__ = "1.0.0"
