"""Shared state and steps for the arithmetic rows over a proof-DAG session (Definition NR-7, Theorem NR-7).

Locals and hypotheses are the session's frames: `v` fixes a variable (a fix frame and its variable), `h` assumes a
proposition (an assume frame). The session's rules read authored statements, and the induction principle at a motive
states its premises β-reduced. So each row authors its motive's body as a function of the variable (`_Body`), at a
bound `w` for the motive and at the step's fixed `y` for the hypothesis; the principle's conclusion, authored
`∀n. (λw. body) n`, is converted to `∀n. body(n)`.
"""
from std.collections import Dict
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import chain as _chain
from termbank import Budget
from .errors import NatError, NatErrorKind
from ._dag_build import _DagRow
from ._dag_syntax import _Fresh, _all, _app, _discharge, _generalize, _mp, _rewrite
from ._dag_theory import NatTheory
from ._rows import _spend
from ._rows import NatName


struct _DInduction(Copyable, Movable):
    """An induction in progress: the principle at the motive, the step's variable and its hypothesis."""

    var principle: DagStep
    """`P zero → (∀n. P n → P (suc n)) → ∀n. P n`, β-reduced."""
    var y: Tuple[DagFrame, DagExpr]
    """The step's variable, fixed over the frame given."""
    var ih: DagFrame
    """The hypothesis `P y`, assumed over `y`."""
    var conclusion: DagExpr
    """`∀n. P n`, authored β-reduced: the principle authors `(λw. body) n`."""

    def __init__(out self, principle: DagStep, y: Tuple[DagFrame, DagExpr], ih: DagFrame, conclusion: DagExpr):
        self.principle = principle
        self.y = y
        self.ih = ih
        self.conclusion = conclusion


trait _Body:
    """A motive's body as a function of its variable, authored."""

    def at(self, d: _DagSession, ar: _DAr, w: DagExpr) raises NatError -> DagExpr:
        ...


struct _DAr(Movable):
    """The arithmetic rows, by name."""

    var n: DagType
    var rows: List[_DagRow]
    var names: List[String]
    var facts: Dict[String, DagFact]
    var fresh: _Fresh

    def __init__(out self, d: _DagSession, nat: NatTheory) raises NatError:
        self.n = d.import_type(nat.get(NatName.NAT).name)
        self.rows = nat.rows.copy()
        self.names = List[String]()
        self.facts = Dict[String, DagFact]()
        self.fresh = _Fresh("nat.arith")

    def record(mut self, name: String, fact: DagFact):
        self.names.append(name)
        self.facts[name] = fact

    def prove(mut self, d: _DagSession, name: String, proof: DagStep, mut budget: Budget) raises NatError -> DagFact:
        _spend(budget)
        var fact = d.prove_step(name, proof)
        self.record(name, fact)
        return fact

    def fact(self, name: String) raises NatError -> DagFact:
        var found = self.facts.get(name)
        if not found:
            raise NatError(NatErrorKind.KERNEL, String("missing arithmetic row ", name))
        return found.value()

    def row(self, name: NatName) raises NatError -> DagFact:
        var fact = self.rows[name.row].fact
        if not fact:
            raise NatError(NatErrorKind.KERNEL, String("row ", name.row + 1, " has no fact"))
        return fact.value()

    def row_name(self, name: NatName) -> String:
        return self.rows[name.row].name

    def v(mut self, d: _DagSession, frame: DagFrame, hint: String) raises NatError -> Tuple[DagFrame, DagExpr]:
        """A natural number fixed over a frame."""
        return self.fresh.fix(d, frame, self.n, hint)

    def bv(mut self, d: _DagSession, hint: String) raises NatError -> DagExpr:
        """A bound natural number, for a binder (a hole, a quantifier)."""
        return self.fresh.var_(d, self.n, hint)

    def h(mut self, d: _DagSession, frame: DagFrame, prop: DagExpr) raises NatError -> DagFrame:
        return d.assume(frame, prop)

    # Terms.
    def zero(self, d: _DagSession) raises NatError -> DagExpr:
        return d.import_symbol(self.row_name(NatName.ZERO))

    def suc_const(self, d: _DagSession) raises NatError -> DagExpr:
        return d.import_symbol(self.row_name(NatName.SUC))

    def suc(self, d: _DagSession, x: DagExpr) raises NatError -> DagExpr:
        return _app(self.suc_const(d), [x])

    def const(self, d: _DagSession, name: String) raises NatError -> DagExpr:
        return d.import_symbol(name)

    def op(self, d: _DagSession, name: String, args: List[DagExpr]) raises NatError -> DagExpr:
        return _app(d.import_symbol(name), args)

    # Steps.
    def law(self, d: _DagSession, frame: DagFrame, name: String, terms: List[DagExpr]) raises NatError -> DagStep:
        """A monomorphic row instantiated at `terms`."""
        return d.use(frame, self.fact(name), terms)

    def nat_row(self, d: _DagSession, frame: DagFrame, name: NatName, terms: List[DagExpr]) raises NatError -> DagStep:
        return d.use(frame, self.row(name), terms)

    def cong(self, d: _DagSession, frame: DagFrame, f: DagExpr, eq: DagStep) raises NatError -> DagStep:
        """From `a = b`, `f a = f b`."""
        return d.congruence(d.eq_refl(frame, f), [eq])

    def under(self, d: _DagSession, frame: DagFrame, x: DagExpr, body: DagExpr, eq: DagStep) raises NatError -> DagStep:
        """From `a = b`, `body[a/x] = body[b/x]`, for a bound `x` (β-reduced by `congruence`)."""
        return d.congruence(d.eq_refl(frame, dag_lambda(x, body)), [eq])

    def chain(self, d: _DagSession, eqs: List[DagStep]) raises NatError -> DagStep:
        return _chain(d, eqs)

    def rewrite(self, d: _DagSession, eq: DagStep, x: DagExpr, body: DagExpr, proof: DagStep) raises NatError -> DagStep:
        """From `a = b` and `body[a/x]`, `body[b/x]`."""
        return _rewrite(d, eq, x, body, proof)

    def induct[B: _Body](mut self, d: _DagSession, frame: DagFrame, body: B, hint: String) raises NatError -> _DInduction:
        """Row 28 at `λw. body(w)`: its step's variable `y` fixed over `frame` and `body(y)` assumed over it."""
        var w = self.bv(d, hint)
        var principle = d.use(frame, self.row(NatName.INDUCT), [dag_lambda(w, body.at(d, self, w))])
        var y = self.v(d, frame, hint)
        var ih = d.assume(y[0], body.at(d, self, y[1]))
        var n = self.bv(d, hint)
        return _DInduction(principle, y, ih, _all([n], body.at(d, self, n)))

    def close(self, d: _DagSession, ind: _DInduction, base: DagStep, step: DagStep) raises NatError -> DagStep:
        """`∀n. P n` from the base and the step proved under the hypothesis."""
        var general = _generalize(d, _discharge(d, step, ind.ih), ind.y[0])
        return d.convert(_mp(d, ind.principle, [base, general]), ind.conclusion)

    def gen(self, d: _DagSession, p: DagStep, x: DagFrame) raises NatError -> DagStep:
        return _generalize(d, p, x)

    def dis(self, d: _DagSession, p: DagStep, h: DagFrame) raises NatError -> DagStep:
        return _discharge(d, p, h)
