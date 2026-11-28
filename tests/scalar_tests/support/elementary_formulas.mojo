"""Independent formulas of Definition F-1, transcribed from the theory page, and a renderer for comparing them.

`finite_formulas` gives each elementary function's finite formula over the model's operations, in the order of
`formula_names`, with `bvar#0` for the argument; `render` writes a term in the same notation.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr, Frame, TermView, TypeExpr, Session, view_at
from termbank import Budget


def formula_names() -> List[String]:
    """The functions of `finite_formulas`, in its order."""
    return ["sin", "cos", "sinh", "cosh", "tan", "cot", "sec", "csc", "tanh", "coth", "sech", "csch", "arcsin",
            "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech",
            "arccsch"]


def finite_formulas() -> List[String]:
    return [
        "times(plus(exp(times(imag,bvar#0)),neg(exp(neg(times(imag,bvar#0))))),inv(times(plus(one,one),imag)))",
        "times(plus(exp(times(imag,bvar#0)),exp(neg(times(imag,bvar#0)))),inv(plus(one,one)))",
        "times(plus(exp(bvar#0),neg(exp(neg(bvar#0)))),inv(plus(one,one)))",
        "times(plus(exp(bvar#0),exp(neg(bvar#0))),inv(plus(one,one)))",
        "times(sin(bvar#0),inv(cos(bvar#0)))", "times(cos(bvar#0),inv(sin(bvar#0)))",
        "inv(cos(bvar#0))", "inv(sin(bvar#0))", "times(sinh(bvar#0),inv(cosh(bvar#0)))",
        "times(cosh(bvar#0),inv(sinh(bvar#0)))", "inv(cosh(bvar#0))", "inv(sinh(bvar#0))",
        "times(neg(imag),log(plus(times(imag,bvar#0),sqrt(plus(one,neg(pow(bvar#0,plus(one,one))))))))",
        "plus(times(pi,inv(plus(one,one))),neg(arcsin(bvar#0)))",
        "times(times(imag,inv(plus(one,one))),plus(log(plus(one,neg(times(imag,bvar#0)))),neg(log(plus(one,times(imag,bvar#0))))))",
        "ite(S,eq(S,bvar#0,zero),times(pi,inv(plus(one,one))),arctan(inv(bvar#0)))",
        "arccos(inv(bvar#0))", "arcsin(inv(bvar#0))",
        "log(plus(bvar#0,sqrt(plus(pow(bvar#0,plus(one,one)),one))))",
        "log(plus(bvar#0,times(sqrt(plus(bvar#0,one)),sqrt(plus(bvar#0,neg(one))))))",
        "times(plus(log(plus(one,bvar#0)),neg(log(plus(one,neg(bvar#0))))),inv(plus(one,one)))",
        "ite(S,eq(S,bvar#0,zero),times(imag,times(pi,inv(plus(one,one)))),arctanh(inv(bvar#0)))",
        "arccosh(inv(bvar#0))", "arcsinh(inv(bvar#0))",
    ]


def _short(name: String) -> String:
    # The model's own constants keep their `model.` part (`model.ite` is not the profile's `ite`), except its
    # constructor `Fin`.
    if name == "scalar.model.Fin":
        return "Fin"
    for prefix in [String("scalar."), String("core.")]:
        if name.startswith(prefix):
            return String(name[byte=prefix.byte_length():])
    return name


def _type(t: TypeExpr, scalar: TypeExpr, complex: TypeExpr) raises LibError -> String:
    if t.same_as(scalar):
        return "S"
    return "C" if t.same_as(complex) else t.format()


def render(d: Session, frame: Frame, e: Expr, variable: Expr, scalar: TypeExpr, complex: TypeExpr,
           mut budget: Budget) raises LibError -> String:
    """`e` as `name(arguments)`: a constant by its name without the `scalar.` or `core.` prefix (`scalar.model.Fin` as
    `Fin`), its type arguments first (the carrier `S`, the complex numbers `C`), and `variable` as `bvar#0`.

    Raises:
        LibError: `SHAPE` for another local, a binder or a literal.
    """
    var v = view_at(d, frame, e, budget)
    if v.kind() == TermView.LOCAL:
        if e.same_as(variable):
            return "bvar#0"
        raise LibError(LibErrorKind.SHAPE, "a local other than the argument")
    var head = e
    var args = List[Expr]()
    if v.kind() == TermView.APPLY:
        head = v.apply()[0]
        args = v.apply()[1].copy()
    var hv = view_at(d, frame, head, budget)
    var parts = List[String]()
    var name: String
    if hv.kind() == TermView.CONSTANT:
        name = _short(hv.constant_name(budget))
        for t in hv.constant()[1]:
            parts.append(_type(t, scalar, complex))
    elif hv.kind() == TermView.LOCAL:
        name = render(d, frame, head, variable, scalar, complex, budget)
    else:
        raise LibError(LibErrorKind.SHAPE, "a binder, let or literal")
    for a in args:
        parts.append(render(d, frame, a, variable, scalar, complex, budget))
    if len(parts) == 0:
        return name
    var out = String(name, "(")
    for i in range(len(parts)):
        if i:
            out += ","
        out += parts[i]
    return out + ")"
