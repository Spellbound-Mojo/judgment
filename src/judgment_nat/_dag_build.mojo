"""The named rows of a proof-DAG session and the shapes of the generic statements.

A row is named, as every session declaration is, and a proof uses it by its fact: a theorem's or axiom's own fact, a
definition's equation, a specification's law, a subset type's `rep_abs` law (its `abs_rep` law is kept beside it).

A session records every row's proof in its transaction; sealing the session retains those proof rows in the snapshot.
"""
from std.collections import Dict
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession,
)
from termbank import Budget
from .errors import NatError, NatErrorKind
from ._rows import _GRAPH, _LEAST
from ._dag_inputs import ClassicalInputs
from ._dag_syntax import _Fresh, _all, _app, _call, _imps
from ._rows import _spend


@fieldwise_init
struct _DagRow(ImplicitlyCopyable):
    """One declared row: its name, and the fact a proof uses it by, if any."""

    var name: String
    var fact: Optional[DagFact]
    var other: Optional[DagFact]
    """A subset type's `abs_rep` law (its `fact` is `rep_abs`)."""


struct _DagBuild(Movable):
    """A session under construction and its rows, in order."""

    var rows: List[_DagRow]
    var inputs: ClassicalInputs
    var t: DagType
    var a: DagType
    var fresh: _Fresh
    var parts: Dict[String, DagExpr]
    """The constants a specification or a subset type declares (`nat.zero_rep`, `nat.abs`, …), by name: the session
    hands them out with the declaration, not by `import_symbol`."""
    var types: Dict[String, DagType]
    """The subset types declared, by name."""

    def __init__(out self, d: _DagSession, inputs: ClassicalInputs, prefix: String = "nat") raises NatError:
        self.rows = List[_DagRow]()
        self.parts = Dict[String, DagExpr]()
        self.types = Dict[String, DagType]()
        self.inputs = inputs
        self.t = d.type_var("nat.t")
        self.a = d.type_var("nat.a")
        self.fresh = _Fresh(prefix)

    def define(mut self, d: _DagSession, name: String, body: DagExpr, transparent: Bool,
               mut budget: Budget) raises NatError -> DagFact:
        """`Declaration.definition`: a row whose fact is its equation."""
        _spend(budget)
        var equation = d.define(name, body, transparent).equation()
        self.rows.append(_DagRow(name, equation, None))
        return equation

    def prove(mut self, d: _DagSession, name: String, proof: DagStep, mut budget: Budget) raises NatError -> DagFact:
        """`Declaration.proven`."""
        _spend(budget)
        var fact = d.prove_step(name, proof)
        self.rows.append(_DagRow(name, fact, None))
        return fact

    def specify(mut self, d: _DagSession, names: List[String], witness: DagFact,
                mut budget: Budget) raises NatError -> DagFact:
        """`Declaration.specification`: a row named by its first constant, whose fact is its law."""
        _spend(budget)
        var spec = d.specification(names, witness)
        var constants = spec.constants()
        for i in range(len(names)):
            self.parts[names[i]] = constants[i]
        var law = spec.law()
        self.rows.append(_DagRow(names[0], law, None))
        return law

    def subset(mut self, d: _DagSession, name: String, abs_name: String, rep_name: String, predicate: DagExpr,
               inhabited: DagFact, mut budget: Budget) raises NatError:
        """`Declaration.type_definition` without parameters: a row whose facts are its two laws."""
        _spend(budget)
        var sub = d.subset(name, predicate, inhabited, List[DagType](), abs_name, rep_name)
        self.parts[abs_name] = sub.abstraction()
        self.parts[rep_name] = sub.representation()
        self.types[name] = sub.kind()
        self.rows.append(_DagRow(name, sub.rep_abs(), sub.abs_rep()))

    def part(self, name: String) raises NatError -> DagExpr:
        """A constant a specification or a subset type declared."""
        var found = self.parts.get(name)
        if not found:
            raise NatError(NatErrorKind.KERNEL, String("missing part ", name))
        return found.value()

    def type_(self, name: String) raises NatError -> DagType:
        """A subset type declared."""
        var found = self.types.get(name)
        if not found:
            raise NatError(NatErrorKind.KERNEL, String("missing type ", name))
        return found.value()

    def name(self, i: Int) -> String:
        return self.rows[i].name

    def fact(self, i: Int) raises NatError -> DagFact:
        if not self.rows[i].fact:
            raise NatError(NatErrorKind.KERNEL, String("row ", self.rows[i].name, " has no fact"))
        return self.rows[i].fact.value()

    def const(self, d: _DagSession, i: Int, types: List[DagType] = List[DagType]()) raises NatError -> DagExpr:
        return d.import_symbol(self.rows[i].name, types)

    def least(self, d: _DagSession, ty: DagType, z: DagExpr, sc: DagExpr, x: DagExpr) raises NatError -> DagExpr:
        """`least z s x` at the carrier `ty`."""
        return _call(d, self.rows[_LEAST].name, [ty], [z, sc, x])

    def graph(self, d: _DagSession, tys: List[DagType], args: List[DagExpr]) raises NatError -> DagExpr:
        """`graph z s a f …` at the carrier and value types `tys`."""
        return _call(d, self.rows[_GRAPH].name, tys, args)

    def inj(mut self, d: _DagSession, ctx: DagFrame, ty: DagType, z: DagExpr, sc: DagExpr) raises NatError -> DagExpr:
        """`∀x y. least z s x → least z s y → s x = s y → x = y`."""
        var x = self.fresh.fix(d, ctx, ty, "x")
        var y = self.fresh.fix(d, x[0], ty, "y")
        var body = _imps([self.least(d, ty, z, sc, x[1]), self.least(d, ty, z, sc, y[1]),
                          _app(sc, [x[1]]) == _app(sc, [y[1]])], x[1] == y[1])
        return _all([x[1], y[1]], body)

    def fresh_(mut self, d: _DagSession, ctx: DagFrame, ty: DagType, z: DagExpr, sc: DagExpr) raises NatError -> DagExpr:
        """`∀x. least z s x → ¬ s x = z`."""
        var x = self.fresh.fix(d, ctx, ty, "x")
        return _all([x[1]], _imps([self.least(d, ty, z, sc, x[1])], ~(_app(sc, [x[1]]) == z)))

    def step(mut self, d: _DagSession, ctx: DagFrame, ty: DagType, p: DagExpr, sc: DagExpr) raises NatError -> DagExpr:
        """`∀y. P y → P (s y)`."""
        var y = self.fresh.fix(d, ctx, ty, "y")
        return _all([y[1]], _imps([_app(p, [y[1]])], _app(p, [_app(sc, [y[1]])])))
