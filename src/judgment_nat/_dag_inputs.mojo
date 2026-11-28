"""The classical principles of a proof-DAG session, recognized by their statements.

A session names its declarations: the choice constant and the infinity type by name, the principles as facts.
`recognize` walks the session's declarations beyond the core (`dag_declarations`, in declaration order) and matches
each candidate's statement, instantiated at the shape's type variables, against the expected statement built in the
session: statements are compared as nodes, which the bank shares. A candidate whose shape cannot be built (a constant
of another type) is skipped.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import DeclInfo as DagDeclInfo, declarations as dag_declarations
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION
from .errors import NatError, NatErrorKind
from ._dag_syntax import _Fresh, _all, _app, _ex, _imps, _type_of
from ._rows import _spend


@fieldwise_init
struct ClassicalInputs(ImplicitlyCopyable):
    """The classical principles the construction uses, found by statement."""

    var epsilon: String
    """The choice constant `ε[α]: (α → Prop) → α` (I1), by name."""
    var choice: DagFact
    """The theorem or axiom `∀P x. P x → P (ε P)`."""
    var funext: DagFact
    """The theorem or axiom `∀f g. (∀x. f x = g x) → f = g` (I2)."""
    var ind: String
    """The nullary type of the infinity principle (I3), by name."""
    var infinity: DagFact
    """The theorem or axiom stating infinity, in witness or named form."""
    var successor: Optional[String]
    """The successor constant of a named form, by name; absent for the witness form."""


def _matches(d: _DagSession, info: DagDeclInfo, args: List[DagType], expected: DagExpr,
             mut budget: Budget) raises NatError -> Bool:
    _spend(budget)
    if info.kind != DECL_AXIOM and info.kind != DECL_PROVEN:
        return False
    if info.params != len(args):
        return False
    var step = d.use(d.base(), d.fact(info.name), List[DagExpr](), args)
    return step.statement().node() == expected.node()


def _find(d: _DagSession, decls: List[DagDeclInfo], args: List[DagType], expected: DagExpr,
          mut budget: Budget) raises NatError -> Optional[DagFact]:
    for info in decls:
        if _matches(d, info, args, expected, budget):
            return d.fact(info.name)
    return None


def _choice_statement(d: _DagSession, mut fresh: _Fresh, eps: String, a: DagType) raises LibError -> DagExpr:
    var p = fresh.var_(d, dag_arrow(a, d.prop_type()), "P")
    var x = fresh.var_(d, a, "x")
    var chosen = _app(d.import_symbol(eps, [a]), [p])
    return _all([p, x], _imps([_app(p, [x])], _app(p, [chosen])))


def _funext_statement(d: _DagSession, mut fresh: _Fresh, a: DagType, b: DagType) raises LibError -> DagExpr:
    var ft = dag_arrow(a, b)
    var f = fresh.var_(d, ft, "f")
    var g = fresh.var_(d, ft, "g")
    var x = fresh.var_(d, a, "x")
    var pointwise = _all([x], _app(f, [x]) == _app(g, [x]))
    return _all([f, g], _imps([pointwise], f == g))


def _injective(d: _DagSession, mut fresh: _Fresh, ind: DagType, successor: DagExpr) raises LibError -> DagExpr:
    """`∀x y. s x = s y → x = y`."""
    var x = fresh.var_(d, ind, "x")
    var y = fresh.var_(d, ind, "y")
    return _all([x, y], _imps([_app(successor, [x]) == _app(successor, [y])], x == y))


def _outside(d: _DagSession, mut fresh: _Fresh, ind: DagType, successor: DagExpr, zero: DagExpr) raises LibError -> DagExpr:
    """`∀x. ¬ s x = z`."""
    var x = fresh.var_(d, ind, "x")
    return _all([x], ~(_app(successor, [x]) == zero))


def _phi(d: _DagSession, mut fresh: _Fresh, ind: DagType, successor: DagExpr, zero: DagExpr) raises LibError -> DagExpr:
    """`Φ(s, z) = (∀x y. s x = s y → x = y) ∧ (∀x. ¬ s x = z)`."""
    return _injective(d, fresh, ind, successor) & _outside(d, fresh, ind, successor, zero)


def _witness_form(d: _DagSession, mut fresh: _Fresh, ind: DagType) raises LibError -> DagExpr:
    """`∃s z. Φ(s, z)`."""
    var f = fresh.var_(d, dag_arrow(ind, ind), "s")
    var z = fresh.var_(d, ind, "z")
    return _ex([f, z], _phi(d, fresh, ind, f, z))


def _named_form(d: _DagSession, mut fresh: _Fresh, ind: DagType, successor: DagExpr) raises LibError -> DagExpr:
    """`(∀x y. c x = c y → x = y) ∧ (∃z. ∀x. ¬ c x = z)`."""
    var z = fresh.var_(d, ind, "z")
    var missing = _ex([z], _outside(d, fresh, ind, successor, z))
    return _injective(d, fresh, ind, successor) & missing


def _nullary(info: DagDeclInfo) -> Bool:
    return (info.kind == DECL_TYPE_CONSTRUCTOR or info.kind == DECL_TYPE_DEFINITION) and info.arity == 0


def recognize(d: _DagSession, mut budget: Budget) raises NatError -> ClassicalInputs:
    """Find the classical principles of a session by their statements, as `recognize`.

    Args:
        d: A session with choice, function extensionality, and infinity.
        budget: The caller's allowance; one unit per candidate and comparison, and the listing's.

    Returns:
        The first matching declarations, in the session's declaration order.

    Raises:
        NatError: `MISSING_PRINCIPLE` naming an absent principle; `LIMIT` on exhaustion; `KERNEL` or `LIBRARY` for a
            refusal.
    """
    var decls = dag_declarations(d, budget)
    var fresh = _Fresh("nat.recognize")
    var a = d.type_var("nat.a")
    var b = d.type_var("nat.b")
    var epsilon = Optional[String]()
    var choice = Optional[DagFact]()
    for info in decls:
        _spend(budget)
        if info.kind != DECL_CONSTANT and not (info.kind == DECL_DEFINITION and not info.transparent):
            continue
        if info.params != 1:
            continue
        # A candidate only when the constant is `(α → Prop) → α`, checked before anything is applied to it, so a
        # refusal below is a real one (LIMIT, a stale or foreign handle) and propagates.
        var want = dag_arrow(dag_arrow(a, d.prop_type()), a)
        if _type_of(d, d.import_symbol(info.name, [a]), budget).node() != want.node():
            continue
        var expected = _choice_statement(d, fresh, info.name, a)
        var found = _find(d, decls, [a], expected, budget)
        if found:
            epsilon = info.name
            choice = found
            break
    if not choice:
        raise NatError(NatErrorKind.MISSING_PRINCIPLE, "no choice principle: a constant eps with forall P x. P x implies P (eps P)")
    var funext = _find(d, decls, [a, b], _funext_statement(d, fresh, a, b), budget)
    if not funext:
        raise NatError(NatErrorKind.MISSING_PRINCIPLE, "no function extensionality: forall f g. (forall x. f x = g x) implies f = g")
    for info in decls:
        _spend(budget)
        if not _nullary(info):
            continue
        var ind = d.import_type(info.name)
        var witness = _find(d, decls, [], _witness_form(d, fresh, ind), budget)
        if witness:
            return ClassicalInputs(epsilon.value(), choice.value(), funext.value(), info.name, witness.value(), None)
    for info in decls:
        _spend(budget)
        if not _nullary(info):
            continue
        var ind = d.import_type(info.name)
        for c in decls:
            _spend(budget)
            if c.kind != DECL_CONSTANT or c.params != 0:
                continue
            # A candidate only for a constant `ind → ind`, checked first, as the choice constant is.
            var successor = d.import_symbol(c.name)
            if _type_of(d, successor, budget).node() != dag_arrow(ind, ind).node():
                continue
            var expected = _named_form(d, fresh, ind, successor)
            var named = _find(d, decls, [], expected, budget)
            if named:
                return ClassicalInputs(epsilon.value(), choice.value(), funext.value(), info.name, named.value(), c.name)
    raise NatError(NatErrorKind.MISSING_PRINCIPLE,
        "no infinity principle: exists s z. (forall x y. s x = s y implies x = y) and (forall x. not s x = z) over a nullary type")
