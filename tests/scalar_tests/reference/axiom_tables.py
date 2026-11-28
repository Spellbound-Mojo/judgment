"""Symbolic carrier tables for elementary_reference.py, from X-2 through X-4.

The generator evaluates the multiset definitions on symbolic representatives.
It emits kernel term construction, never proof evidence or additional axioms.
"""
from dataclasses import dataclass
from itertools import product


def call(head, *args):
    return (head, *args)


def eq(a, b):
    return call("eq", a, b)


def ne(a, b):
    return call("not", eq(a, b))


@dataclass(frozen=True)
class Value:
    kind: str
    variable: str

    @property
    def term(self):
        if self.kind in ("finite", "nonzero"):
            return self.variable
        if self.kind == "directed":
            return call("dinf", self.variable)
        return self.kind

    @property
    def guards(self):
        if self.kind == "finite":
            return [call("finite", self.variable)]
        if self.kind in ("nonzero", "directed"):
            return [call("finite", self.variable), ne(self.variable, "zero")]
        return []


def add(a, b):
    """X-1's multiset sum, for two symbolic representatives."""
    if "indet" in (a.kind, b.kind):
        return "indet"
    infinities = [v for v in (a, b) if v.kind != "finite"]
    if not infinities:
        return call("plus", a.term, b.term)
    if len(infinities) == 1:
        return infinities[0].term
    if all(v.kind == "directed" for v in infinities):
        return call("ite", eq(a.term, b.term), a.term, "indet")
    return "indet"


def multiply(a, b):
    """X-2's multiset product, distinguishing a finite zero."""
    kinds = (a.kind, b.kind)
    if "indet" in kinds:
        return "indet"
    infinite = any(k in ("cinf", "directed") for k in kinds)
    if "zero" in kinds:
        return "indet" if infinite else "zero"
    if "cinf" in kinds:
        return "cinf"
    if infinite:
        # Both variables are finite nonzero direction representatives.
        return call("dinf", call("times", a.variable, b.variable))
    return call("times", a.term, b.term)


def clauses():
    """Yield (name, binders, guards, left, right) in a stable order."""
    for op, kinds, evaluate in (
        ("plus", ("finite", "directed", "cinf", "indet"), add),
        ("times", ("zero", "nonzero", "directed", "cinf", "indet"), multiply),
    ):
        finite = {"finite", "zero", "nonzero"}
        for ka, kb in product(kinds, repeat=2):
            if ka in finite and kb in finite:
                continue  # These are field operations, specified by G2.
            a, b = Value(ka, "x"), Value(kb, "y")
            binders = [v.variable for v in (a, b) if v.guards]
            yield f"{op}_{ka}_{kb}", binders, a.guards + b.guards, call(op, a.term, b.term), evaluate(a, b)
    for kind in ("zero", "directed", "cinf", "indet"):
        a = Value(kind, "x")
        result = "cinf" if kind == "zero" else "indet" if kind == "indet" else "zero"
        yield f"inv_{kind}", (["x"] if a.guards else []), a.guards, call("inv", a.term), result
    yield "neg", ["x"], [], call("neg", "x"), call("times", call("neg", "one"), "x")
    # X-4's finite nonzero integer powers: repeated multiplication and powers
    # of the inverse. All other rows are evaluated from the explicit table.
    fnz = [call("finite", "x"), ne("x", "zero")]
    positive = [call("integer", "n"), call("lt", "zero", "n")]
    yield "pow_finite_one", ["x"], fnz, call("pow", "x", "one"), "x"
    yield "pow_finite_succ", ["x", "n"], fnz + positive, call("pow", "x", call("plus", "n", "one")), call("times", "x", call("pow", "x", "n"))
    yield "pow_finite_neg", ["x", "n"], fnz + positive, call("pow", "x", call("neg", "n")), call("pow", call("inv", "x"), "n")
    for kind in ("nonzero", "zero", "directed", "cinf", "indet"):
        a = Value(kind, "x")
        binders = ["x"] if a.guards else []
        yield f"pow_{kind}_zero", binders, a.guards, call("pow", a.term, "zero"), "one" if kind == "nonzero" else "indet"
        if kind == "nonzero":
            continue
        if kind == "directed":
            result_pos = call("dinf", call("pow", "x", "n"))
        else:
            result_pos = a.term
        result_neg = "cinf" if kind == "zero" else "indet" if kind == "indet" else "zero"
        yield f"pow_{kind}_pos", binders + ["n"], a.guards + positive, call("pow", a.term, "n"), result_pos
        yield f"pow_{kind}_neg", binders + ["n"], a.guards + positive, call("pow", a.term, call("neg", "n")), result_neg



# The rows' instruction set (`_dag_x1_axioms._table_clauses`): (code, count) pairs in postfix order, the order the
# session builds the subterms. A positive code applies a primitive by its operation tag, or a function after them.
PRIMITIVES = ("zero", "one", "plus", "times", "neg", "inv", "pow", "finite", "real", "lt", "le", "indet", "cinf",
              "dinf", "imag", "exp", "log")
FUNCTIONS = ("ite", "integer", "re", "im")
VARIABLES = ("x", "y", "n")
VAR, EQ, NOT, AND, IMP, ALL = range(-1, -7, -1)


def postfix(expr):
    """The rows' rendering of a table expression: its arguments left to right, then its constructor."""
    if isinstance(expr, str):
        if expr in VARIABLES:
            return [VAR, VARIABLES.index(expr)]
        return [PRIMITIVES.index(expr) + 1, 0]
    head, *args = expr
    code = [word for arg in args for word in postfix(arg)]
    if head in ("eq", "not", "and"):
        return code + [{"eq": EQ, "not": NOT, "and": AND}[head], len(args)]
    if head in FUNCTIONS:
        return code + [len(PRIMITIVES) + 1 + FUNCTIONS.index(head), len(args)]
    return code + [PRIMITIVES.index(head) + 1, len(args)]


def clause_row(binders, guards, left, right):
    """The clause ∀binders. guards → left = right; one guard stands alone."""
    code = postfix(left) + postfix(right) + [EQ, 2]
    if guards:
        code += [word for guard in guards for word in postfix(guard)]
        if len(guards) > 1:
            code += [AND, len(guards)]
        code += [IMP, 2]
    if binders:
        code += [word for binder in binders for word in postfix(binder)] + [ALL, len(binders)]
    return code


def _rows(function, entries):
    lines = ["", "", f"def {function}() -> List[List[Int]]:", "    return ["]
    for name, binders, guards, left, right in entries:
        lines.append(f"        [{', '.join(map(str, clause_row(binders, guards, left, right)))}],  # {name}")
    return lines + ["    ]"]


def mojo_dag_source():
    """`_generated_dag_tables.mojo`: the G6a, G7 and G6b table clauses as rows."""
    lines = [f'''"""Generated by elementary_reference.py --axiom-dag-tables; do not edit.

The G6a, G7 and G6b table clauses, from the reference entries, as rows that `_dag_x1_axioms._table_clauses`
runs over a proof-DAG session. A row is a postfix program of (code, count) pairs: {VAR} pushes variable `count`
(x, y, n); {EQ}, {NOT} and {AND} build an equation, a negation and a conjunction of `count` operands; {IMP} the
implication from the guard on top to the equation below it; {ALL} binds the `count` variables above the body; a
positive code applies primitive `code` (operation tag) or, after the {len(PRIMITIVES)} primitives, ite, integer, re or im
to `count` operands.
"""''']
    lines += _rows("_dag_g6a_rows", clauses())
    lines += ["", "", "def _dag_g6a_names() -> List[String]:", "    return ["]
    lines += [f'        "{name}",' for name, *_ in clauses()]
    lines += ["    ]"]
    lines += _rows("_dag_g7_rows", exp_log_clauses())
    lines += _rows("_dag_g6b_rows", general_power_clauses())
    return "\n".join(lines) + "\n"


def choose(condition, yes, no):
    return call("ite", condition, yes, no)


def by_sign(real, positive, negative, zero):
    return choose(call("lt", "zero", real), positive,
                  choose(call("lt", real, "zero"), negative, zero))


def exponential_ray(rho, sigma):
    """E-4: exp(r*(rho+i*sigma)); growth, decay, or bounded rotation."""
    return by_sign(rho, choose(eq(sigma, "zero"), call("dinf", "one"), "cinf"), "zero", "indet")


def exp_log_clauses():
    direction = Value("directed", "x")
    yield "exp_directed", ["x"], direction.guards, call("exp", direction.term), exponential_ray(call("re", "x"), call("im", "x"))
    yield "log_directed", ["x"], direction.guards, call("log", direction.term), call("dinf", "one")
    for op in ("exp", "log"):
        yield f"{op}_cinf", [], [], call(op, "cinf"), "indet" if op == "exp" else call("dinf", "one")
        yield f"{op}_indet", [], [], call(op, "indet"), "indet"
    yield "log_zero", [], [], call("log", "zero"), call("dinf", call("neg", "one"))


def general_power_clauses():
    noninteger = [call("finite", "y"), call("not", call("integer", "y"))]
    for kind in ("nonzero", "zero", "directed", "cinf", "indet"):
        a = Value(kind, "x")
        binders = (["x"] if a.guards else []) + ["y"]
        if kind == "nonzero":
            result = call("exp", call("times", "y", call("log", "x")))
        elif kind == "indet":
            result = "indet"
        elif kind == "zero":
            result = by_sign(call("re", "y"), "zero", "cinf", "indet")
        else:
            growing = "cinf"
            if kind == "directed":
                angle = call("times", call("times", "imag", "y"), call("im", call("log", "x")))
                growing = choose(call("real", "y"), call("dinf", call("exp", angle)), "cinf")
            result = by_sign(call("re", "y"), growing, "zero", "indet")
        yield f"pow_{kind}_noninteger", binders, a.guards + noninteger, call("pow", a.term, "y"), result
    direction = Value("directed", "y")
    for kind in ("nonzero", "one", "zero", "directed", "cinf"):
        a = Value(kind, "x")
        binders = (["x"] if a.guards else []) + ["y"]
        guards = a.guards + direction.guards
        if kind == "nonzero":
            guards = a.guards + [ne("x", "one")] + direction.guards
            rate = call("times", "y", call("log", "x"))
            result = exponential_ray(call("re", rate), call("im", rate))
        elif kind == "one":
            result = "indet"  # The exception of Definition W-1a: a base of one gives Indeterminate.
        elif kind == "zero":
            result = by_sign(call("re", "y"), "zero", "cinf", "indet")
        else:
            growing = "cinf"
            if kind == "directed":
                real_rays = call("and", eq(a.term, call("dinf", "one")), eq(direction.term, call("dinf", "one")))
                growing = choose(real_rays, call("dinf", "one"), "cinf")
            result = by_sign(call("re", "y"), growing, "zero", "indet")
        yield f"pow_{kind}_directed", binders, guards, call("pow", a.term, direction.term), result
    for kind in ("cinf", "indet"):
        yield f"pow_any_{kind}", ["x"], [], call("pow", "x", kind), "indet"
    yield "pow_indet_any", ["y"], [], call("pow", "indet", "y"), "indet"


