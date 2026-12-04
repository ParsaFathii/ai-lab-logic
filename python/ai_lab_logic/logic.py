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

# ------------------------------------------------------- tokenizer & parser
_NOT = ("¬", "~", "!")
_AND = ("∧", "&")
_OR = ("∨", "|")


def _is_alpha(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z")


def _is_alnum(ch: str) -> bool:
    return _is_alpha(ch) or ("0" <= ch <= "9")


def tokenize(src: str) -> List[Dict[str, str]]:
    toks: List[Dict[str, str]] = []
    i = 0
    while i < len(src):
        ch = src[i]
        if ch in (" ", "\t", "\n", "\r"):
            i += 1
            continue
        if ch == "(":
            toks.append({"k": "lp", "s": ch})
            i += 1
            continue
        if ch == ")":
            toks.append({"k": "rp", "s": ch})
            i += 1
            continue
        if ch == "⊤":
            toks.append({"k": "top", "s": ch})
            i += 1
            continue
        if ch == "⊥":
            toks.append({"k": "bot", "s": ch})
            i += 1
            continue
        three = src[i:i + 3]
        if three == "<->" or three == "<=>":
            toks.append({"k": "iff", "s": three})
            i += 3
            continue
        if ch == "↔":
            toks.append({"k": "iff", "s": ch})
            i += 1
            continue
        if ch == "→":
            toks.append({"k": "imp", "s": ch})
            i += 1
            continue
        two = src[i:i + 2]
        if two == "->" or two == "=>":
            toks.append({"k": "imp", "s": two})
            i += 2
            continue
        if ch in _NOT:
            toks.append({"k": "not", "s": ch})
            i += 1
            continue
        if ch in _AND:
            if two == "&&":
                toks.append({"k": "and", "s": "&&"})
                i += 2
                continue
            toks.append({"k": "and", "s": ch})
            i += 1
            continue
        if ch in _OR:
            if two == "||":
                toks.append({"k": "or", "s": "||"})
                i += 2
                continue
            toks.append({"k": "or", "s": ch})
            i += 1
            continue
        if _is_alpha(ch):
            j = i
            while j < len(src) and _is_alnum(src[j]):
                j += 1
            word = src[i:j]
            lower = word.lower()
            if word == "T" or lower == "true":
                toks.append({"k": "top", "s": word})
                i = j
                continue
            if word == "F" or lower == "false":
                toks.append({"k": "bot", "s": word})
                i = j
                continue
            toks.append({"k": "var", "s": word})
            i = j
            continue
        raise ValueError(f"unexpected character: {ch}")
    return toks


def parse(src: str) -> Dict[str, object]:
    toks = tokenize(src)
    pos = [0]

    def peek() -> Optional[Dict[str, str]]:
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat(k: str) -> Dict[str, str]:
        t = peek()
        if not t or t["k"] != k:
            raise ValueError(f"parse error: expected {k}")
        pos[0] += 1
        return t

    def parse_iff() -> Dict[str, object]:
        node = parse_imp()
        while peek() and peek()["k"] == "iff":
            eat("iff")
            node = {"k": "iff", "a": node, "b": parse_imp()}
        return node

    def parse_imp() -> Dict[str, object]:
        node = parse_or()
        if peek() and peek()["k"] == "imp":
            eat("imp")
            node = {"k": "imp", "a": node, "b": parse_imp()}
        return node

    def parse_or() -> Dict[str, object]:
        node = parse_and()
        while peek() and peek()["k"] == "or":
            eat("or")
            node = {"k": "or", "a": node, "b": parse_and()}
        return node

    def parse_and() -> Dict[str, object]:
        node = parse_not()
        while peek() and peek()["k"] == "and":
            eat("and")
            node = {"k": "and", "a": node, "b": parse_not()}
        return node

    def parse_not() -> Dict[str, object]:
        if peek() and peek()["k"] == "not":
            eat("not")
            return {"k": "not", "a": parse_not()}
        return parse_atom()

    def parse_atom() -> Dict[str, object]:
        t = peek()
        if not t:
            raise ValueError("parse error: unexpected end of formula")
        if t["k"] == "var":
            eat("var")
            return {"k": "var", "name": t["s"]}
        if t["k"] == "top":
            eat("top")
            return {"k": "top"}
        if t["k"] == "bot":
            eat("bot")
            return {"k": "bot"}
        if t["k"] == "lp":
            eat("lp")
            node = parse_iff()
            eat("rp")
            return node
        raise ValueError(f"parse error: unexpected {t['k']}")

    node = parse_iff()
    if pos[0] != len(toks):
        raise ValueError("parse error: trailing tokens")
    return node


PREC = {"iff": 0, "imp": 1, "or": 2, "and": 3, "not": 4}
SYMBOLS = {"not": "¬", "and": "∧", "or": "∨", "imp": "→", "iff": "↔"}


def print_node(n: Dict[str, object]) -> str:
    def go(n: Dict[str, object], ctx: int) -> str:
        if n["k"] == "var":
            return str(n["name"])
        if n["k"] == "top":
            return "⊤"
        if n["k"] == "bot":
            return "⊥"
        if n["k"] == "not":
            return "¬" + go(n["a"], 4)  # type: ignore[arg-type]
        p = PREC[n["k"]]
        if n["k"] == "imp":
            inner = go(n["a"], p + 1) + " → " + go(n["b"], p)  # type: ignore[arg-type]
        else:
            inner = go(n["a"], p) + " " + SYMBOLS[n["k"]] + " " + go(n["b"], p + 1)  # type: ignore[arg-type]
        return "(" + inner + ")" if p < ctx else inner

    return go(n, 0)


def canon(src: str) -> str:
    return print_node(parse(src))


def eval_node(n: Dict[str, object], env: Dict[str, object]) -> bool:
    if n["k"] == "var":
        return bool(env[n["name"]])
    if n["k"] == "top":
        return True
    if n["k"] == "bot":
        return False
    if n["k"] == "not":
        return not eval_node(n["a"], env)  # type: ignore[arg-type]
    a = eval_node(n["a"], env)  # type: ignore[arg-type]
    b = eval_node(n["b"], env)  # type: ignore[arg-type]
    if n["k"] == "and":
        return a and b
    if n["k"] == "or":
        return a or b
    if n["k"] == "imp":
        return (not a) or b
    return a == b  # iff


def vars_of(n: Dict[str, object], acc: Optional[Dict[str, bool]] = None) -> List[str]:
    if acc is None:
        acc = {}
    if n["k"] == "var":
        acc[n["name"]] = True  # type: ignore[index]
    elif n["k"] == "not":
        vars_of(n["a"], acc)  # type: ignore[arg-type]
    elif n["k"] in ("and", "or", "imp", "iff"):
        vars_of(n["a"], acc)  # type: ignore[arg-type]
        vars_of(n["b"], acc)  # type: ignore[arg-type]
    return sorted(acc.keys())


# ------------------------------------------------------------ CNF conversion
def eliminate(n: Dict[str, object]) -> Dict[str, object]:
    if n["k"] in ("var", "top", "bot"):
        return n
    if n["k"] == "not":
        return {"k": "not", "a": eliminate(n["a"])}  # type: ignore[arg-type]
    a = eliminate(n["a"])  # type: ignore[arg-type]
    b = eliminate(n["b"])  # type: ignore[arg-type]
    if n["k"] == "iff":
        return {"k": "and", "a": {"k": "or", "a": {"k": "not", "a": a}, "b": b},
                "b": {"k": "or", "a": a, "b": {"k": "not", "a": b}}}
    if n["k"] == "imp":
        return {"k": "or", "a": {"k": "not", "a": a}, "b": b}
    return {"k": n["k"], "a": a, "b": b}


def push_not(n: Dict[str, object]) -> Dict[str, object]:
    if n["k"] in ("var", "top", "bot"):
        return n
    if n["k"] == "not":
        a = n["a"]  # type: ignore[assignment]
        if a["k"] == "top":
            return {"k": "bot"}
        if a["k"] == "bot":
            return {"k": "top"}
        if a["k"] == "not":
            return push_not(a["a"])  # type: ignore[arg-type]
        if a["k"] == "and":
            return push_not({"k": "or", "a": {"k": "not", "a": a["a"]}, "b": {"k": "not", "a": a["b"]}})
        if a["k"] == "or":
            return push_not({"k": "and", "a": {"k": "not", "a": a["a"]}, "b": {"k": "not", "a": a["b"]}})
        return {"k": "not", "a": push_not(a)}
    if n["k"] in ("and", "or"):
        return {"k": n["k"], "a": push_not(n["a"]), "b": push_not(n["b"])}  # type: ignore[arg-type]
    return n


def distribute(n: Dict[str, object]) -> Dict[str, object]:
    if n["k"] not in ("and", "or"):
        return n
    a = distribute(n["a"])  # type: ignore[arg-type]
    b = distribute(n["b"])  # type: ignore[arg-type]
    if n["k"] == "and":
        return {"k": "and", "a": a, "b": b}
    # n["k"] == "or": push conjunctions outward, left operand first
    if a["k"] == "and":
        return distribute({"k": "and", "a": {"k": "or", "a": a["a"], "b": b}, "b": {"k": "or", "a": a["b"], "b": b}})
    if b["k"] == "and":
        return distribute({"k": "and", "a": {"k": "or", "a": a, "b": b["a"]}, "b": {"k": "or", "a": a, "b": b["b"]}})
    return {"k": "or", "a": a, "b": b}


def lit_string(node: Dict[str, object]) -> str:
    if node["k"] == "var":
        return str(node["name"])
    if node["k"] == "not" and node["a"]["k"] == "var":  # type: ignore[index]
        return "~" + str(node["a"]["name"])  # type: ignore[index]
    raise ValueError("literal expected")


def lit_var(lit: str) -> str:
    return lit[1:] if lit[0] == "~" else lit


def lit_neg(lit: str) -> str:
    return lit[1:] if lit[0] == "~" else "~" + lit


def lit_is_neg(lit: str) -> bool:
    return lit[0] == "~"


def cmp_lits(x: str, y: str) -> int:
    xn, yn = lit_var(x), lit_var(y)
    if xn < yn:
        return -1
    if xn > yn:
        return 1
    return (1 if lit_is_neg(x) else 0) - (1 if lit_is_neg(y) else 0)


def cmp_clauses(x: List[str], y: List[str]) -> int:
    for i in range(min(len(x), len(y))):
        c = cmp_lits(x[i], y[i])
        if c != 0:
            return c
    return len(x) - len(y)


def clause_in(c: List[str], clauses: List[List[str]]) -> bool:
    for other in clauses:
        if len(other) == len(c) and cmp_clauses(other, c) == 0:
            return True
    return False


def clause_set_from(node: Dict[str, object]) -> List[List[str]]:
    raws: List[List[str]] = []

    def collect_and(n: Dict[str, object]) -> None:
        if n["k"] == "and":
            collect_and(n["a"])  # type: ignore[arg-type]
            collect_and(n["b"])  # type: ignore[arg-type]
            return
        if n["k"] == "top":
            return
        if n["k"] == "bot":
            raws.append(["⊥"])
            return
        lits: List[str] = []
        if collect_or(n, lits):
            return
        if not lits:
            raws.append(["⊥"])
            return
        raws.append(lits)

    def collect_or(n: Dict[str, object], lits: List[str]) -> bool:
        if n["k"] == "or":
            return collect_or(n["a"], lits) or collect_or(n["b"], lits)  # type: ignore[arg-type]
        if n["k"] == "top":
            return True
        if n["k"] == "bot":
            return False
        lits.append(lit_string(n))
        return False

    collect_and(node)
    return normalize_clauses(raws)


def normalize_clauses(raw: List[List[str]]) -> List[List[str]]:
    out: List[List[str]] = []
    for lits in raw:
        if len(lits) == 1 and lits[0] == "⊥":
            if not clause_in([], out):
                out.append([])
            continue
        uniq: Dict[str, bool] = {}
        order: List[str] = []
        for lit in lits:
            if lit not in uniq:
                uniq[lit] = True
                order.append(lit)
        order.sort(key=_lit_sort_key)
        taut = False
        for lit in order:
            if lit_neg(lit) in uniq:
                taut = True
                break
        if taut:
            continue
        if not clause_in(order, out):
            out.append(order)
    out.sort(key=_clause_sort_key)
    return out


def _lit_sort_key(lit: str) -> Tuple[str, int]:
    return (lit_var(lit), 1 if lit_is_neg(lit) else 0)


def _clause_sort_key(clause: List[str]) -> Tuple[int, List[Tuple[str, int]]]:
    return (len(clause), [_lit_sort_key(lit) for lit in clause])


def to_cnf(src: str) -> List[List[str]]:
    n = distribute(push_not(eliminate(parse(src))))
    return clause_set_from(n)


# ------------------------------------------------- truth-table enumeration
def run_tt(ast: Dict[str, object], budget: int, max_steps: int) -> Dict[str, object]:
    variables = vars_of(ast)
    n = len(variables)
    total = 2 ** n
    trace: List[Dict[str, object]] = []
    models = 0
    rows = 0
    first_model: Optional[Dict[str, bool]] = None
    capped = False

    def emit(ev: Dict[str, object]) -> None:
        if len(trace) < max_steps:
            trace.append(ev)

    for i in range(total):
        if rows >= budget:
            capped = True
            break
        env: Dict[str, bool] = {}
        bits: List[int] = []
        for j in range(n):
            bit = ((i >> (n - 1 - j)) & 1) == 1
            env[variables[j]] = bit
            bits.append(1 if bit else 0)
        v = 1 if eval_node(ast, env) else 0
        rows += 1
        emit({"op": "row", "i": i, "bits": bits, "v": v})
        if v == 1:
            models += 1
            if first_model is None:
                first_model = env
    stats = {"rows": rows, "models": models, "checks": rows}
    if capped:
        emit({"op": "cap"})
        return {
            "sat": models > 0, "model": first_model, "models": models,
            "satisfiable": models > 0, "valid": False, "contingent": False,
            "stats": stats, "trace": trace, "capped": True,
        }
    satisfiable = models > 0
    valid = models == total
    emit({"op": "verdict", "models": models, "satisfiable": satisfiable, "valid": valid})
    return {
        "sat": satisfiable, "model": first_model, "models": models,
        "satisfiable": satisfiable, "valid": valid,
        "contingent": satisfiable and not valid,
        "stats": stats, "trace": trace, "capped": False,
    }


# ------------------------------------------------------ clause-set solvers
def _clause_state(clause: List[str], assign: Dict[str, int]) -> int:
    """2 satisfied, 1 conflict, 0 unit, -1 open."""
    unassigned = 0
    for lit in clause:
        v = lit_var(lit)
        want = 0 if lit_is_neg(lit) else 1
        if v not in assign:
            unassigned += 1
            continue
        if assign[v] == want:
            return 2
    if unassigned == 1:
        return 0
    if unassigned == 0:
        return 1
    return -1


def _solve(clauses: List[List[str]], unit: bool, use_pure: bool, heuristic: bool,
           budget: int, max_steps: int) -> Dict[str, object]:
    variables: List[str] = []
    seen: Dict[str, bool] = {}
    for clause in clauses:
        for lit in clause:
            v = lit_var(lit)
            if v not in seen:
                seen[v] = True
                variables.append(v)
    variables.sort()
    stats = {"decisions": 0, "propagations": 0, "pures": 0, "conflicts": 0,
             "backtracks": 0, "checks": 0}
    trace: List[Dict[str, object]] = []
    steps = 0

    def emit(ev: Dict[str, object]) -> None:
        if len(trace) < max_steps:
            trace.append(ev)

    if len(clauses) == 0:
        m0 = {v: 0 for v in variables}
        emit({"op": "model", "model": m0})
        return {"sat": True, "model": m0, "stats": stats, "trace": trace, "capped": False}
    for clause in clauses:
        if len(clause) == 0:
            emit({"op": "unsat"})
            return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": False}

    assign: Dict[str, int] = {}
    journal: List[Dict[str, object]] = []

    def find_conflict() -> int:
        for k in range(len(clauses)):
            stats["checks"] += 1
            if _clause_state(clauses[k], assign) == 1:
                return k
        return -1

    def find_unit() -> int:
        for k in range(len(clauses)):
            stats["checks"] += 1
            if _clause_state(clauses[k], assign) == 0:
                return k
        return -1

    def all_satisfied() -> bool:
        for k in range(len(clauses)):
            stats["checks"] += 1
            if _clause_state(clauses[k], assign) != 2:
                return False
        return True

    def find_pure() -> Optional[Tuple[str, int]]:
        pos: Dict[str, bool] = {}
        neg: Dict[str, bool] = {}
        for k in range(len(clauses)):
            stats["checks"] += 1
            if _clause_state(clauses[k], assign) == 2:
                continue
            for lit in clauses[k]:
                if lit_is_neg(lit):
                    neg[lit_var(lit)] = True
                else:
                    pos[lit_var(lit)] = True
        for v in variables:
            if v in assign:
                continue
            if v in pos and v not in neg:
                return (v, 1)
            if v in neg and v not in pos:
                return (v, 0)
        return None

    def pick_branch_var() -> Optional[str]:
        counts: Dict[str, int] = {}
        for k in range(len(clauses)):
            stats["checks"] += 1
            if _clause_state(clauses[k], assign) == 2:
                continue
            for lit in clauses[k]:
                v = lit_var(lit)
                counts[v] = counts.get(v, 0) + 1
        best: Optional[str] = None
        best_n = -1
        for v in variables:
            if v in assign:
                continue
            c = counts.get(v, 0)
            if c > best_n:
                best_n = c
                best = v
        return best

    def first_unassigned() -> Optional[str]:
        for v in variables:
            if v not in assign:
                return v
        return None

    def backtrack() -> bool:
        stats["backtracks"] += 1
        while journal:
            top = journal[-1]
            if top["decision"] and not top["flipped"]:  # type: ignore[operator]
                del assign[top["var"]]  # type: ignore[arg-type]
                journal.pop()
                emit({"op": "back", "var": top["var"]})
                assign[top["var"]] = 1 - top["val"]  # type: ignore[operator,index]
                journal.append({"var": top["var"], "val": 1 - top["val"], "decision": True, "flipped": True})  # type: ignore[operator]
                emit({"op": "flip", "var": top["var"], "val": 1 - top["val"]})  # type: ignore[operator]
                return True
            del assign[top["var"]]  # type: ignore[arg-type]
            journal.pop()
            emit({"op": "back", "var": top["var"]})
        return False

    while True:
        c = find_conflict()
        if c != -1:
            stats["conflicts"] += 1
            emit({"op": "conflict", "clause": clauses[c]})
            if not backtrack():
                emit({"op": "unsat"})
                return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": False}
            continue
        if all_satisfied():
            model = {v: (assign[v] if v in assign else 0) for v in variables}
            emit({"op": "model", "model": model})
            return {"sat": True, "model": model, "stats": stats, "trace": trace, "capped": False}
        if unit:
            u = find_unit()
            if u != -1:
                cl = clauses[u]
                lit = None
                for l in cl:
                    if lit_var(l) not in assign:
                        lit = l
                        break
                v_u = lit_var(lit)
                val_u = 0 if lit_is_neg(lit) else 1
                assign[v_u] = val_u
                journal.append({"var": v_u, "val": val_u, "decision": False, "flipped": False})
                stats["propagations"] += 1
                steps += 1
                emit({"op": "propagate", "var": v_u, "val": val_u, "clause": cl})
                if steps >= budget:
                    emit({"op": "cap"})
                    return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": True}
                continue
        if use_pure:
            p = find_pure()
            if p is not None:
                assign[p[0]] = p[1]
                journal.append({"var": p[0], "val": p[1], "decision": False, "flipped": False})
                stats["pures"] += 1
                steps += 1
                emit({"op": "pure", "var": p[0], "val": p[1]})
                if steps >= budget:
                    emit({"op": "cap"})
                    return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": True}
                continue
        b_var = pick_branch_var() if heuristic else first_unassigned()
        if b_var is None:
            emit({"op": "unsat"})
            return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": False}
        assign[b_var] = 1
        journal.append({"var": b_var, "val": 1, "decision": True, "flipped": False})
        stats["decisions"] += 1
        steps += 1
        emit({"op": "branch", "var": b_var, "val": 1})
        if steps >= budget:
            emit({"op": "cap"})
            return {"sat": False, "model": None, "stats": stats, "trace": trace, "capped": True}


def solve_bt(clauses: List[List[str]], budget: int, max_steps: int) -> Dict[str, object]:
    return _solve(clauses, unit=False, use_pure=False, heuristic=False, budget=budget, max_steps=max_steps)


def solve_dpll(clauses: List[List[str]], budget: int, max_steps: int) -> Dict[str, object]:
    return _solve(clauses, unit=True, use_pure=True, heuristic=True, budget=budget, max_steps=max_steps)


# --------------------------------------------------------- resolution prover
def resolve_pair(ci: List[str], cj: List[str]) -> List[List[str]]:
    out: List[List[str]] = []
    for i, lit in enumerate(ci):
        neg = lit_neg(lit)
        if neg not in cj:
            continue
        merged: List[str] = []
        for j, other in enumerate(ci):
            if j != i and other not in merged:
                merged.append(other)
        for other in cj:
            if other != neg and other not in merged:
                merged.append(other)
        merged.sort(key=_lit_sort_key)
        out.append(merged)
    return out


def is_tautology(clause: List[str]) -> bool:
    for lit in clause:
        if lit_neg(lit) in clause:
            return True
    return False


def run_resolution(clauses_in: List[List[str]], budget: int, max_steps: int) -> Dict[str, object]:
    s: List[List[str]] = [list(c) for c in clauses_in]
    stats = {"clauses": len(s), "attempts": 0, "resolvents": 0, "dupes": 0,
             "tautologies": 0, "length": 0}
    trace: List[Dict[str, object]] = []

    def emit(ev: Dict[str, object]) -> None:
        if len(trace) < max_steps:
            trace.append(ev)

    emit({"op": "init", "clauses": [list(c) for c in s]})
    for i, clause in enumerate(s):
        if len(clause) == 0:
            stats["length"] = 1
            emit({"op": "empty", "i": i, "j": -1})
            return {"entailed": True, "stats": stats, "trace": trace, "capped": False}

    scanned = 0
    while scanned < len(s):
        a = scanned
        scanned += 1
        for j in range(a):
            resolvents = resolve_pair(s[a], s[j])
            for r in resolvents:
                stats["attempts"] += 1
                if stats["attempts"] > budget:
                    emit({"op": "cap"})
                    return {"entailed": False, "stats": stats, "trace": trace, "capped": True}
                if len(r) == 0:
                    stats["resolvents"] += 1
                    stats["length"] = stats["resolvents"]
                    emit({"op": "empty", "i": a, "j": j})
                    return {"entailed": True, "stats": stats, "trace": trace, "capped": False}
                if is_tautology(r):
                    stats["tautologies"] += 1
                    emit({"op": "taut", "i": a, "j": j})
                    continue
                if clause_in(r, s):
                    stats["dupes"] += 1
                    emit({"op": "dup", "i": a, "j": j})
                    continue
                s.append(r)
                stats["resolvents"] += 1
                emit({"op": "add", "i": a, "j": j, "clause": r})
    emit({"op": "saturate"})
    return {"entailed": False, "stats": stats, "trace": trace, "capped": False}


def entail_clauses(inst: Dict[str, object]) -> List[List[str]]:
    raw: List[List[str]] = []
    premises = inst["premises"]  # type: ignore[index]
    for premise in premises:
        n = distribute(push_not(eliminate(parse(premise))))
        raw.extend(clause_set_from(n))
    neg = distribute(push_not(eliminate({"k": "not", "a": parse(inst["conclusion"])})))  # type: ignore[dict-item]
    raw.extend(clause_set_from(neg))
    return normalize_clauses(raw)


def run_entail_tt(inst: Dict[str, object], budget: int, max_steps: int) -> Dict[str, object]:
    asts = [parse(p) for p in inst["premises"]]  # type: ignore[index]
    c_ast = parse(inst["conclusion"])  # type: ignore[index]
    acc: Dict[str, bool] = {}
    for ast in asts:
        vars_of(ast, acc)
    vars_of(c_ast, acc)
    variables = sorted(acc.keys())
    n = len(variables)
    total = 2 ** n
    trace: List[Dict[str, object]] = []
    rows = 0
    counter: Optional[Dict[str, bool]] = None
    capped = False

    def emit(ev: Dict[str, object]) -> None:
        if len(trace) < max_steps:
            trace.append(ev)

    for i in range(total):
        if rows >= budget:
            capped = True
            break
        env: Dict[str, bool] = {}
        bits: List[int] = []
        for j in range(n):
            bit = ((i >> (n - 1 - j)) & 1) == 1
            env[variables[j]] = bit
            bits.append(1 if bit else 0)
        rows += 1
        all_true = True
        for ast in asts:
            if not eval_node(ast, env):
                all_true = False
                break
        concl = eval_node(c_ast, env)
        emit({"op": "row", "i": i, "bits": bits, "prem": 1 if all_true else 0, "c": 1 if concl else 0})
        if all_true and not concl:
            counter = env
            emit({"op": "counterexample", "bits": bits})
            break
    stats = {"rows": rows, "checks": rows, "counterexamples": 0 if counter is None else 1}
    if capped:
        emit({"op": "cap"})
        return {"entailed": False, "counterexample": None, "stats": stats, "trace": trace, "capped": True}
    if counter is not None:
        return {"entailed": False, "counterexample": counter, "stats": stats, "trace": trace, "capped": False}
    emit({"op": "verdict", "entailed": True})
    return {"entailed": True, "counterexample": None, "stats": stats, "trace": trace, "capped": False}


# ------------------------------------------------------------- Wumpus World
DIRS = ((1, 0), (0, -1), (-1, 0), (0, 1))  # E, N, W, S — fixed BFS order


def world_of(key: str) -> Dict[str, object]:
    g = WUMPUS_WORLDS.get(key, WUMPUS_WORLDS["w1"])
    cells: List[str] = []
    pits: Dict[int, bool] = {}
    wumpus = -1
    gold = -1
    for i in range(16):
        ch = g[i]
        cells.append(ch)
        if ch == "P":
            pits[i] = True
        if ch in ("W", "X"):
            wumpus = i
        if ch in ("G", "X"):
            gold = i
    return {"key": key, "grid": g, "cells": cells, "pits": pits, "wumpus": wumpus, "gold": gold}


def _in_bounds(x: int, y: int) -> bool:
    return 0 <= x < 4 and 0 <= y < 4


def cell_index(x: int, y: int) -> int:
    return y * 4 + x


def neighbors_of(idx: int) -> List[int]:
    x, y = idx % 4, idx // 4
    out: List[int] = []
    for dx, dy in DIRS:
        nx, ny = x + dx, y + dy
        if _in_bounds(nx, ny):
            out.append(cell_index(nx, ny))
    return out


def enumerate_inference(visited: Dict[int, bool], breeze: Dict[int, bool],
                        stench: Dict[int, bool], wumpus_dead: bool) -> Dict[str, object]:
    frontier: List[int] = []
    for i in range(16):
        if visited.get(i):
            continue
        nbs = neighbors_of(i)
        if any(visited.get(nb) for nb in nbs):
            frontier.append(i)
    pit_possible: Dict[int, bool] = {}
    pit_certain: Dict[int, bool] = {}
    wumpus_possible: Dict[int, bool] = {}
    wumpus_certain: Dict[int, bool] = {}
    for c in frontier:
        pit_possible[c] = False
        pit_certain[c] = True
        wumpus_possible[c] = False
        wumpus_certain[c] = True
    models = 0
    visited_list = [i for i in range(16) if visited.get(i)]
    if wumpus_dead:
        wumpus_candidates: List[int] = [-1]
    else:
        wumpus_candidates = [-1] + list(frontier)
    for wc in wumpus_candidates:
        # stench observations constrain only a live wumpus; once it is dead
        # the past percepts stay valid and no longer filter models
        ok = True
        if not wumpus_dead:
            for cell in visited_list:
                is_adj = wc != -1 and wc in neighbors_of(cell)
                if bool(stench.get(cell)) != is_adj:
                    ok = False
                    break
        if not ok:
            continue
        total = 2 ** len(frontier)
        for mask in range(total):
            good = True
            for c2 in visited_list:
                expect = False
                for k, f in enumerate(frontier):
                    if (mask >> k) & 1 and f in neighbors_of(c2):
                        expect = True
                        break
                if bool(breeze.get(c2)) != expect:
                    good = False
                    break
            if not good:
                continue
            models += 1
            if wc == -1:
                for f in frontier:
                    wumpus_certain[f] = False
            else:
                wumpus_possible[wc] = True
                for f in frontier:
                    if f != wc:
                        wumpus_certain[f] = False
            for k, f in enumerate(frontier):
                if (mask >> k) & 1:
                    pit_possible[f] = True
                else:
                    pit_certain[f] = False
    info: Dict[str, object] = {
        "models": models, "frontier": frontier,
        "pitPossible": pit_possible, "pitCertain": pit_certain,
        "wumpusPossible": wumpus_possible, "wumpusCertain": wumpus_certain,
    }
    no_pit: Dict[int, bool] = {}
    no_wumpus: Dict[int, bool] = {}
    safe: Dict[int, bool] = {}
    for i in range(16):
        if visited.get(i):
            no_pit[i] = True
            no_wumpus[i] = True
            safe[i] = True
            continue
        in_frontier = i in frontier
        no_pit[i] = in_frontier and not pit_possible.get(i, False)
        no_wumpus[i] = wumpus_dead or (in_frontier and not wumpus_possible.get(i, False))
        safe[i] = no_pit[i] and no_wumpus[i]
    info["noPit"] = no_pit
    info["noWumpus"] = no_wumpus
    info["safe"] = safe
    w_loc = -1
    if not wumpus_dead:
        cands = [f for f in frontier if wumpus_possible.get(f)]
        any_stench = any(visited.get(i) and stench.get(i) for i in range(16))
        absent_possible = not any_stench
        if len(cands) == 1 and not absent_possible:
            w_loc = cands[0]
    info["wumpusProven"] = w_loc
    return info


def forward_chain(visited: Dict[int, bool], breeze: Dict[int, bool],
                  stench: Dict[int, bool], wumpus_dead: bool) -> Dict[str, object]:
    facts: Dict[str, bool] = {}
    fired = 0
    rounds = 0

    def set_fact(key: str) -> bool:
        nonlocal fired
        if key not in facts:
            facts[key] = True
            fired += 1
            return True
        return False

    for i in range(16):
        if not visited.get(i):
            continue
        nbs = neighbors_of(i)
        if not breeze.get(i):
            for nb in nbs:
                set_fact(f"NP{nb}")
        if not stench.get(i):
            for nb in nbs:
                set_fact(f"NW{nb}")
    if wumpus_dead:
        for i in range(16):
            set_fact(f"NW{i}")
    changed = True
    while changed:
        changed = False
        rounds += 1
        for i in range(16):
            if visited.get(i):
                continue
            nbs2 = neighbors_of(i)
            calm_b = [nb for nb in nbs2 if visited.get(nb) and not breeze.get(nb)]
            calm_s = [nb for nb in nbs2 if visited.get(nb) and not stench.get(nb)]
            for a in range(len(calm_b)):
                for b in range(a + 1, len(calm_b)):
                    if f"NP{i}" not in facts:
                        facts[f"NP{i}"] = True
                        fired += 1
                        changed = True
            for a in range(len(calm_s)):
                for b in range(a + 1, len(calm_s)):
                    if f"NW{i}" not in facts:
                        facts[f"NW{i}"] = True
                        fired += 1
                        changed = True
    info: Dict[str, object] = {"models": 0, "frontier": [], "fired": fired, "rounds": rounds}
    no_pit: Dict[int, bool] = {}
    no_wumpus: Dict[int, bool] = {}
    safe: Dict[int, bool] = {}
    pit_possible: Dict[int, bool] = {}
    pit_certain: Dict[int, bool] = {}
    wumpus_possible: Dict[int, bool] = {}
    wumpus_certain: Dict[int, bool] = {}
    for i in range(16):
        if visited.get(i):
            no_pit[i] = True
            no_wumpus[i] = True
            safe[i] = True
            continue
        no_pit[i] = facts.get(f"NP{i}", False)
        no_wumpus[i] = facts.get(f"NW{i}", False) or wumpus_dead
        safe[i] = no_pit[i] and no_wumpus[i]
        pit_possible[i] = not no_pit[i]
        pit_certain[i] = False
        wumpus_possible[i] = not no_wumpus[i]
        wumpus_certain[i] = False
    info["noPit"] = no_pit
    info["noWumpus"] = no_wumpus
    info["safe"] = safe
    info["pitPossible"] = pit_possible
    info["pitCertain"] = pit_certain
    info["wumpusPossible"] = wumpus_possible
    info["wumpusCertain"] = wumpus_certain
    info["wumpusProven"] = -1
    return info


def bfs_path(start: int, goal: int, passable) -> Optional[List[int]]:
    if start == goal:
        return [start]
    prev: Dict[int, int] = {start: start}
    queue: List[int] = [start]
    head = 0
    while head < len(queue):
        cur = queue[head]
        head += 1
        if cur == goal:
            break
        x, y = cur % 4, cur // 4
        for dx, dy in DIRS:
            nx, ny = x + dx, y + dy
            if not _in_bounds(nx, ny):
                continue
            nxt = cell_index(nx, ny)
            if nxt in prev:
                continue
            if not passable(nxt):
                continue
            prev[nxt] = cur
            queue.append(nxt)
    if goal not in prev:
        return None
    path: List[int] = []
    at = goal
    while at != start:
        path.append(at)
        at = prev[at]
    path.append(start)
    path.reverse()
    return path


def _info_changed(prev, nxt) -> bool:
    if prev is None:
        return True
    for i in range(16):
        if bool(prev["safe"].get(i)) != bool(nxt["safe"].get(i)):
            return True
        if bool(prev["pitPossible"].get(i)) != bool(nxt["pitPossible"].get(i)):
            return True
        if bool(prev["wumpusPossible"].get(i)) != bool(nxt["wumpusPossible"].get(i)):
            return True
        if bool(prev["pitCertain"].get(i)) != bool(nxt["pitCertain"].get(i)):
            return True
        if bool(prev["wumpusCertain"].get(i)) != bool(nxt["wumpusCertain"].get(i)):
            return True
    return prev["wumpusProven"] != nxt["wumpusProven"]


def run_wumpus(world_key: str, method: str, budget: int, max_steps: int) -> Dict[str, object]:
    world = world_of(world_key)
    visited: Dict[int, bool] = {}
    breeze: Dict[int, bool] = {}
    stench: Dict[int, bool] = {}
    pos = 0
    trace: List[Dict[str, object]] = []
    stats = {"moves": 0, "inferences": 0, "models": 0, "cells": 0,
             "shot": 0, "gold": 0, "score": 0}
    state = {"wumpusDead": False, "hasGold": False, "lastInfo": None}

    def emit(ev: Dict[str, object]) -> None:
        if len(trace) < max_steps:
            trace.append(ev)

    def perceive_at(cell: int) -> None:
        nonlocal pos
        visited[cell] = True
        stats["cells"] += 1
        nbs = neighbors_of(cell)
        br = any(world["pits"].get(nb) for nb in nbs)  # type: ignore[union-attr]
        breeze[cell] = br
        st = (not state["wumpusDead"]) and world["wumpus"] != -1 and world["wumpus"] in nbs
        stench[cell] = st
        emit({"op": "perceive", "at": cell, "breeze": br, "stench": st,
              "glitter": world["gold"] == cell})

    def infer() -> Dict[str, object]:
        if method == "fc":
            info = forward_chain(visited, breeze, stench, state["wumpusDead"])
        else:
            info = enumerate_inference(visited, breeze, stench, state["wumpusDead"])
        stats["inferences"] += 1
        stats["models"] += info["models"]  # type: ignore[typeddict-item]
        if _info_changed(state["lastInfo"], info):
            cells_info = []
            for i in range(16):
                if visited.get(i):
                    continue
                cells_info.append({
                    "c": i,
                    "np": info["noPit"].get(i, False) is True,  # type: ignore[union-attr]
                    "nw": info["noWumpus"].get(i, False) is True,  # type: ignore[union-attr]
                    "pit": info["pitPossible"].get(i, False) is True,  # type: ignore[union-attr]
                    "wum": info["wumpusPossible"].get(i, False) is True,  # type: ignore[union-attr]
                    "pc": info["pitCertain"].get(i, False) is True,  # type: ignore[union-attr]
                    "wc": info["wumpusCertain"].get(i, False) is True,  # type: ignore[union-attr]
                })
            emit({"op": "infer", "models": info["models"], "cells": cells_info,
                  "proven": info["wumpusProven"]})  # type: ignore[typeddict-item,typeddict-item]
        state["lastInfo"] = info
        return info

    def shoot_if_proven(info: Dict[str, object]) -> Dict[str, object]:
        if info["wumpusProven"] != -1 and not state["wumpusDead"]:
            state["wumpusDead"] = True
            stats["shot"] = 1
            emit({"op": "shoot", "at": pos, "target": info["wumpusProven"]})
            return infer()
        return info

    emit({"op": "start", "world": world_key, "method": method})
    perceive_at(0)

    guard = 0
    while guard < 100:
        guard += 1
        info = shoot_if_proven(infer())
        if (not state["hasGold"]) and world["gold"] == pos:
            state["hasGold"] = True
            stats["gold"] = 1
            emit({"op": "grab", "at": pos})
        if state["hasGold"] and pos == 0:
            stats["score"] = 1010 - stats["moves"] - 10 * stats["shot"]
            emit({"op": "climb", "at": 0, "gold": True, "score": stats["score"]})
            emit({"op": "done", "solved": True, "score": stats["score"]})
            return {"solved": True, "gold": True, "score": stats["score"],
                    "stats": stats, "trace": trace, "capped": False}

        def passable(c: int) -> bool:
            return info["safe"].get(c) is True  # type: ignore[union-attr]

        target = -1
        best: Optional[List[int]] = None
        if state["hasGold"]:
            target = 0
            best = bfs_path(pos, 0, passable)
            if best is None:
                best = [pos]
        else:
            for c in range(16):
                if visited.get(c) or info["safe"].get(c) is not True:  # type: ignore[union-attr]
                    continue
                p = bfs_path(pos, c, passable)
                if p is not None and (best is None or len(p) < len(best)):
                    best = p
                    target = c
            if best is None:
                emit({"op": "stuck", "at": pos})
                home = bfs_path(pos, 0, passable)
                if home is None:
                    home = [pos]
                for h in range(1, len(home)):
                    pos = home[h]
                    stats["moves"] += 1
                    emit({"op": "move", "from": home[h - 1], "to": pos})
                stats["score"] = -stats["moves"] - 10 * stats["shot"]
                emit({"op": "climb", "at": 0, "gold": False, "score": stats["score"]})
                emit({"op": "done", "solved": False, "score": stats["score"]})
                return {"solved": False, "gold": False, "score": stats["score"],
                        "stats": stats, "trace": trace, "capped": False}

        for s in range(1, len(best)):
            pos = best[s]
            stats["moves"] += 1
            if stats["moves"] >= budget:
                emit({"op": "cap"})
                stats["score"] = -stats["moves"] - 10 * stats["shot"]
                emit({"op": "done", "solved": False, "score": stats["score"]})
                return {"solved": False, "gold": state["hasGold"], "score": stats["score"],
                        "stats": stats, "trace": trace, "capped": True}
            emit({"op": "move", "from": best[s - 1], "to": pos})
            if not visited.get(pos):
                perceive_at(pos)
                if world["gold"] == pos:
                    state["hasGold"] = True
                    stats["gold"] = 1
                    emit({"op": "grab", "at": pos})
                info = shoot_if_proven(infer())
    stats["score"] = -stats["moves"] - 10 * stats["shot"]
    emit({"op": "done", "solved": False, "score": stats["score"]})
    return {"solved": False, "gold": state["hasGold"], "score": stats["score"],
            "stats": stats, "trace": trace, "capped": False}


# ---------------------------------------------------------- scenario runner
def default_instance(view: str) -> str:
    if view == "table":
        return "t2"
    if view == "sat":
        return "s3"
    if view == "entail":
        return "e5"
    return "w3"


def _classify_by_search(src: str, method: str, budget: int, max_steps: int) -> Dict[str, object]:
    trace: List[Dict[str, object]] = []
    stats = {"decisions": 0, "propagations": 0, "pures": 0, "conflicts": 0,
             "backtracks": 0, "checks": 0}
    capped = False

    def run(phase: str, source: str) -> Dict[str, object]:
        nonlocal capped
        clauses = to_cnf(source)
        if method == "bt":
            r = solve_bt(clauses, budget, max_steps)
        else:
            r = solve_dpll(clauses, budget, max_steps)
        trace.extend(r["trace"])  # type: ignore[arg-type]
        trace.append({"op": "phase", "which": phase, "sat": r["sat"]})
        for k, v in r["stats"].items():  # type: ignore[union-attr]
            stats[k] += v  # type: ignore[index]
        if r["capped"]:
            capped = True
        return r

    r1 = run("phi", src)
    r2 = run("negphi", f"(¬({canon(src)}))")
    satisfiable = r1["sat"]
    valid = bool(r1["sat"]) and not bool(r2["sat"])
    return {
        "satisfiable": satisfiable, "valid": valid,
        "contingent": satisfiable and not valid,
        "models": -1, "stats": stats, "trace": trace, "capped": capped,
    }


def run_scenario(scen: Dict[str, object]) -> Dict[str, object]:
    view = scen.get("view") or "wumpus"
    inst = scen.get("instance") or default_instance(view)
    method = scen.get("method") or ("enum" if view == "wumpus" else ("resolution" if view == "entail" else "tt"))
    budget = scen.get("budget") or 50000
    max_steps = scen.get("maxSteps") or 10000

    if view == "table":
        if method == "tt":
            r = run_tt(parse(FORMULAS[inst]), budget, max_steps)
            return {
                "solved": not r["capped"],
                "result": {"satisfiable": r["satisfiable"], "valid": r["valid"],
                           "contingent": r["contingent"], "models": r["models"]},
                "stats": r["stats"], "trace": r["trace"], "capped": r["capped"],
            }
        if method in ("bt", "dpll"):
            c = _classify_by_search(FORMULAS[inst], method, budget, max_steps)
            return {
                "solved": not c["capped"],
                "result": {"satisfiable": c["satisfiable"], "valid": c["valid"],
                           "contingent": c["contingent"], "models": c["models"]},
                "stats": c["stats"], "trace": c["trace"], "capped": c["capped"],
            }
        raise ValueError(f"unknown method: {method}")
    if view == "sat":
        src_s = SAT_INSTANCES[inst]
        if method == "tt":
            rt = run_tt(parse(src_s), budget, max_steps)
            return {
                "solved": rt["sat"] is True and not rt["capped"],
                "result": {"sat": rt["sat"], "model": rt["model"]},
                "stats": rt["stats"], "trace": rt["trace"], "capped": rt["capped"],
            }
        if method in ("bt", "dpll"):
            cls = to_cnf(src_s)
            rs = solve_bt(cls, budget, max_steps) if method == "bt" else solve_dpll(cls, budget, max_steps)
            return {
                "solved": rs["sat"] is True,
                "result": {"sat": rs["sat"], "model": rs["model"], "clauses": cls},
                "stats": rs["stats"], "trace": rs["trace"], "capped": rs["capped"],
            }
        raise ValueError(f"unknown method: {method}")
    if view == "entail":
        e_inst = ENTAIL_INSTANCES[inst]
        if method == "tt":
            re = run_entail_tt(e_inst, budget, max_steps)
            return {
                "solved": re["entailed"] is True and not re["capped"],
                "result": {"entailed": re["entailed"], "counterexample": re["counterexample"]},
                "stats": re["stats"], "trace": re["trace"], "capped": re["capped"],
            }
        if method == "resolution":
            ecls = entail_clauses(e_inst)
            rr = run_resolution(ecls, budget, max_steps)
            return {
                "solved": rr["entailed"] is True,
                "result": {"entailed": rr["entailed"], "clauses": ecls},
                "stats": rr["stats"], "trace": rr["trace"], "capped": rr["capped"],
            }
        raise ValueError(f"unknown method: {method}")
    if view == "wumpus":
        if method not in ("enum", "fc"):
            raise ValueError(f"unknown method: {method}")
        rw = run_wumpus(inst, method, budget, max_steps)
        return {
            "solved": rw["solved"], "result": {"gold": rw["gold"], "score": rw["score"]},
            "stats": rw["stats"], "trace": rw["trace"], "capped": rw["capped"],
        }
    raise ValueError(f"unknown view: {view}")


def default_state() -> Dict[str, object]:
    return {"view": "wumpus", "instance": "w3", "method": "enum",
            "budget": 50000, "maxSteps": 10000}
