"""The Isabelle foundation on a proof DAG: the profile an Isabelle article is read over.

An Isabelle article is read over four layers: scalar's classical foundation, `judgment_mathlib.infinity_witness`,
the standard-names layer and the Isabelle foundation proper. This module declares their declarations through the
construction engine, with fixed names and statements, which fix their ST1.4 identities (and with them statement
identities).

The classical layer's constants and type constructor (`classical.epsilon`, `classical.ind`, `classical.successor`)
and the statements of its four axioms; the standard-names definitions `?!` and `cond`; the class `HOL.type` and the
definition `HOL.The`. `_isabelle_foundation_build` assembles the rest.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DagWriter, ProofId, RULE_DEFINE_CONST
from ._construction_types import Derivations
from judgment_core import ScratchLimits
from .errors import StoreError, StoreErrorKind, _context
from ._construction_dag import _DagConstruction
from ._producer_dag import _DagWriterSink


struct _Terms:
    """Term building over the engine, by article names: the core's connectives are `Data.Bool.*`, `=`, `bool`, `->`."""

    var w: ArcPointer[DagWriter]

    def __init__(out self, w: ArcPointer[DagWriter]):
        self.w = w

    def name(mut self, text: StaticString, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return UInt64(self.w[].intern_bytes(text.as_bytes(), budget).index)
        except e:
            raise StoreError(StoreErrorKind.LIMIT, String("a foundation name: ", e.message))

    def prop(mut self, mut e: _DagConstruction, mut budget: Budget) raises StoreError -> UInt64:
        return e.type_application(e.type_operator(self.name("bool", budget), budget), Span(List[UInt64]()), budget)

    def arrow(mut self, mut e: _DagConstruction, a: UInt64, b: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var args: List[UInt64] = [a, b]
        return e.type_application(e.type_operator(self.name("->", budget), budget), Span(args), budget)

    def tvar(mut self, mut e: _DagConstruction, text: StaticString, mut budget: Budget) raises StoreError -> UInt64:
        return e.type_variable(self.name(text, budget), budget)

    def const(mut self, mut e: _DagConstruction, text: StaticString, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return e.constant_term(e.constant(self.name(text, budget), budget), type, budget)

    def local(mut self, mut e: _DagConstruction, text: StaticString, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return e.variable(self.name(text, budget), type, budget)

    def app(mut self, mut e: _DagConstruction, f: UInt64, x: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return e.application(f, x, budget)

    def app2(mut self, mut e: _DagConstruction, f: UInt64, x: UInt64, y: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return e.application(e.application(f, x, budget), y, budget)

    def binary(mut self, mut e: _DagConstruction, text: StaticString, x: UInt64, y: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        # A connective bool → bool → bool.
        var p = self.prop(e, budget)
        return self.app2(e, self.const(e, text, self.arrow(e, p, self.arrow(e, p, p, budget), budget), budget), x, y, budget)

    def eq(mut self, mut e: _DagConstruction, type: UInt64, x: UInt64, y: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var p = self.prop(e, budget)
        var t = self.arrow(e, type, self.arrow(e, type, p, budget), budget)
        return self.app2(e, self.const(e, "=", t, budget), x, y, budget)

    def not_(mut self, mut e: _DagConstruction, x: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var p = self.prop(e, budget)
        return self.app(e, self.const(e, "Data.Bool.~", self.arrow(e, p, p, budget), budget), x, budget)

    def quantifier(mut self, mut e: _DagConstruction, text: StaticString, local: UInt64, type: UInt64, body: UInt64,
                   mut budget: Budget) raises StoreError -> UInt64:
        # ∀ or ∃ at a local's type: q[τ](λx:τ. body).
        var p = self.prop(e, budget)
        var t = self.arrow(e, self.arrow(e, type, p, budget), p, budget)
        return self.app(e, self.const(e, text, t, budget), e.abstraction(local, body, budget), budget)

    def var(mut self, mut e: _DagConstruction, local: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return e.variable_term(local, budget)


@fieldwise_init
struct _ClassicalStatements(Copyable, Movable):
    """The classical layer's axiom statements, closed terms in the bank (scalar's `_dag_classical._classical_into`)."""

    var excluded_middle: UInt64
    var funext: UInt64
    var choice: UInt64
    var infinity: UInt64


def _classical_layer(mut t: _Terms, mut e: _DagConstruction, mut budget: Budget) raises StoreError -> _ClassicalStatements:
    """Declare `classical.epsilon`, `classical.ind` and `classical.successor` at their first use, and build the four axioms' statements.

    The statements are those of scalar's `_dag_classical._classical_into`: the same type variable names
    (`classical.a`, `classical.b`) and connectives, so the declarations' identities agree with scalar's.
    """
    var alpha = t.tvar(e, "classical.a", budget)
    var beta = t.tvar(e, "classical.b", budget)
    var prop = t.prop(e, budget)
    var predicate_type = t.arrow(e, alpha, prop, budget)
    # ∀P. P ∨ ¬P
    var p = t.local(e, "P", prop, budget)
    var pv = t.var(e, p, budget)
    var em = t.quantifier(e, "Data.Bool.!", p, prop, t.binary(e, "Data.Bool.\\/", pv, t.not_(e, pv, budget), budget), budget)
    # ∀f g. (∀x. f x = g x) ⇒ f = g
    var function_type = t.arrow(e, alpha, beta, budget)
    var f = t.local(e, "f", function_type, budget)
    var g = t.local(e, "g", function_type, budget)
    var x = t.local(e, "x", alpha, budget)
    var fv = t.var(e, f, budget)
    var gv = t.var(e, g, budget)
    var xv = t.var(e, x, budget)
    var pointwise = t.quantifier(e, "Data.Bool.!", x, alpha,
                                 t.eq(e, beta, t.app(e, fv, xv, budget), t.app(e, gv, xv, budget), budget), budget)
    var ext = t.binary(e, "Data.Bool.==>", pointwise, t.eq(e, function_type, fv, gv, budget), budget)
    ext = t.quantifier(e, "Data.Bool.!", f, function_type, t.quantifier(e, "Data.Bool.!", g, function_type, ext, budget), budget)
    # ∀P x. P x ⇒ P (ε P)
    var pp = t.local(e, "P", predicate_type, budget)
    var w = t.local(e, "x", alpha, budget)
    var ppv = t.var(e, pp, budget)
    var epsilon = t.const(e, "classical.epsilon", t.arrow(e, predicate_type, alpha, budget), budget)
    var choice = t.binary(e, "Data.Bool.==>", t.app(e, ppv, t.var(e, w, budget), budget),
                          t.app(e, ppv, t.app(e, epsilon, ppv, budget), budget), budget)
    choice = t.quantifier(e, "Data.Bool.!", pp, predicate_type, t.quantifier(e, "Data.Bool.!", w, alpha, choice, budget), budget)
    # (∀a b. s a = s b ⇒ a = b) ∧ (∃a. ∀b. ¬(s b = a))
    var ind = e.type_application(e.type_operator(t.name("classical.ind", budget), budget), Span(List[UInt64]()), budget)
    var successor = t.const(e, "classical.successor", t.arrow(e, ind, ind, budget), budget)
    var a = t.local(e, "a", ind, budget)
    var b = t.local(e, "b", ind, budget)
    var av = t.var(e, a, budget)
    var bv = t.var(e, b, budget)
    var sa = t.app(e, successor, av, budget)
    var sb = t.app(e, successor, bv, budget)
    var injective = t.binary(e, "Data.Bool.==>", t.eq(e, ind, sa, sb, budget), t.eq(e, ind, av, bv, budget), budget)
    injective = t.quantifier(e, "Data.Bool.!", a, ind, t.quantifier(e, "Data.Bool.!", b, ind, injective, budget), budget)
    var missing = t.quantifier(e, "Data.Bool.!", b, ind, t.not_(e, t.eq(e, ind, sb, av, budget), budget), budget)
    missing = t.quantifier(e, "Data.Bool.?", a, ind, missing, budget)
    var infinity = t.binary(e, "Data.Bool./\\", injective, missing, budget)
    return _ClassicalStatements(em, ext, choice, infinity)


def _standard_definitions(mut t: _Terms, mut e: _DagConstruction, mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt64]:
    """The standard-names layer's two definitions: `judgment_store.hol.Data.Bool.?!` and
    `judgment_store.hol.Data.Bool.cond`.

    Opaque, at the type variable `A`, with the unique-existence and conditional bodies (`select` is
    `classical.epsilon`, the profile's choice constant).

    Returns:
        The two definitions.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var pred_type = t.arrow(e, alpha, prop, budget)
    # λp. (∃ p) ∧ (∀x y. p x ∧ p y ⇒ x = y)
    var p = t.local(e, "p", pred_type, budget)
    var x = t.local(e, "x", alpha, budget)
    var y = t.local(e, "y", alpha, budget)
    var pv = t.var(e, p, budget)
    var xv = t.var(e, x, budget)
    var yv = t.var(e, y, budget)
    var both = t.binary(e, "Data.Bool./\\", t.app(e, pv, xv, budget), t.app(e, pv, yv, budget), budget)
    var uniqueness = t.binary(e, "Data.Bool.==>", both, t.eq(e, alpha, xv, yv, budget), budget)
    uniqueness = t.quantifier(e, "Data.Bool.!", x, alpha, t.quantifier(e, "Data.Bool.!", y, alpha, uniqueness, budget), budget)
    var exists = t.app(e, t.const(e, "Data.Bool.?", t.arrow(e, pred_type, prop, budget), budget), pv, budget)
    var unique = e.abstraction(p, t.binary(e, "Data.Bool./\\", exists, uniqueness, budget), budget)
    var d_unique = e.define_constant(t.name("judgment_store.hol.Data.Bool.?!", budget), unique, budget).declaration
    # λt t1 t2. ε (λx. (t = T ⇒ x = t1) ∧ (t = F ⇒ x = t2))
    var c = t.local(e, "t", prop, budget)
    var a = t.local(e, "t1", alpha, budget)
    var b = t.local(e, "t2", alpha, budget)
    var z = t.local(e, "x", alpha, budget)
    var cv = t.var(e, c, budget)
    var zv = t.var(e, z, budget)
    var left = t.binary(e, "Data.Bool.==>", t.eq(e, prop, cv, t.const(e, "Data.Bool.T", prop, budget), budget),
                        t.eq(e, alpha, zv, t.var(e, a, budget), budget), budget)
    var right = t.binary(e, "Data.Bool.==>", t.eq(e, prop, cv, t.const(e, "Data.Bool.F", prop, budget), budget),
                         t.eq(e, alpha, zv, t.var(e, b, budget), budget), budget)
    var predicate = e.abstraction(z, t.binary(e, "Data.Bool./\\", left, right, budget), budget)
    var epsilon = t.const(e, "classical.epsilon", t.arrow(e, pred_type, alpha, budget), budget)
    var body = t.app(e, epsilon, predicate, budget)
    var cond = e.abstraction(c, e.abstraction(a, e.abstraction(b, body, budget), budget), budget)
    var d_cond = e.define_constant(t.name("judgment_store.hol.Data.Bool.cond", budget), cond, budget).declaration
    return (d_unique, d_cond)


def _isabelle_class_and_description(mut t: _Terms, mut e: _DagConstruction, mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt64]:
    """The class `HOL.type` (no superclasses or parameters, axiom True) and the definition `HOL.The`.

    `HOL.The` := λP. ε (λx. ∀y. P y = (y = x)) at `A`.

    Returns:
        The class and the definition.
    """
    var prop = t.prop(e, budget)
    var supers = List[UInt64]()
    var params = List[UInt64]()
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var cls = e.declare_class(t.name("HOL.type", budget), Span(supers), Span(params), truth, budget).declaration
    var alpha = t.tvar(e, "A", budget)
    var pred_type = t.arrow(e, alpha, prop, budget)
    var p = t.local(e, "P", pred_type, budget)
    var x = t.local(e, "x", alpha, budget)
    var y = t.local(e, "y", alpha, budget)
    var yv = t.var(e, y, budget)
    var property = t.eq(e, prop, t.app(e, t.var(e, p, budget), yv, budget), t.eq(e, alpha, yv, t.var(e, x, budget), budget), budget)
    var condition = e.abstraction(x, t.quantifier(e, "Data.Bool.!", y, alpha, property, budget), budget)
    var epsilon = t.const(e, "classical.epsilon", t.arrow(e, pred_type, alpha, budget), budget)
    var the = e.abstraction(p, t.app(e, epsilon, condition, budget), budget)
    var d_the = e.define_constant(t.name("HOL.The", budget), the, budget).declaration
    return (cls, d_the)


struct _Foundation(Movable):
    """The foundation's builder: the bank's writer, the engine, term building, the derived rules and the declarations so far.

    Proof functions (`_isabelle_foundation_proofs.mojo`) take one, commit their rows through `e` and `d`, and return
    a proof row whose conclusion is the scheme's statement exactly: closed, without hypotheses, with fixed type
    variable names and bound-variable order.
    """

    var w: ArcPointer[DagWriter]
    var e: _DagConstruction
    var t: _Terms
    var d: Derivations
    var sink: _DagWriterSink
    var decls: Dict[String, UInt64]
    """Each declaration made so far, by name (`classical.funext`, `HOL.The`, …)."""

    def __init__(out self, w: ArcPointer[DagWriter], limits: ScratchLimits, mut budget: Budget) raises StoreError:
        self.w = w
        self.e = _DagConstruction(w, limits, budget)
        self.t = _Terms(w)
        self.d = Derivations()
        self.sink = _DagWriterSink(w)
        self.decls = Dict[String, UInt64]()

    def into_engine(deinit self) -> _DagConstruction:
        """The engine, with the foundation declared and its names, for the article producer that continues it."""
        return self.e^

    def commit(mut self, rule: UInt8, operands: List[UInt64], mut budget: Budget) raises StoreError -> UInt64:
        """Commit one proof row at its computed fields, as the producer's `commit_now` does."""
        var stored = self.e.conclusion(rule, Span(operands), budget)
        return self.sink.commit(rule, Span(operands), stored, budget)

    def conclusion_of(mut self, proof: UInt64) raises StoreError -> UInt64:
        """A committed proof row's conclusion node."""
        try:
            return UInt64(self.w[].view().proof(ProofId(UInt32(proof))).conclusion.index)
        except e:
            raise _context(e, String("a foundation proof row: "))

    def axiom(mut self, name: StaticString, statement: UInt64, mut budget: Budget) raises StoreError:
        """A named axiom stating a closed proposition, recorded under its name."""
        var n = self.t.name(name, budget)
        var d: UInt64
        try:
            d = UInt64(self.e.engine.axiom_named(n, statement, budget).index)
        except e:
            raise _context(e, String(name, ": "))
        self.decls[name] = d

    def proven(mut self, name: StaticString, proof: UInt64, mut budget: Budget) raises StoreError:
        """A named `Proven` of a committed proof's conclusion, recorded under its name."""
        var n = self.t.name(name, budget)
        var statement = self.conclusion_of(proof)
        var d: UInt64
        try:
            d = UInt64(self.e.engine.proven(n, statement, proof, budget)[0].index)
        except e:
            raise _context(e, String(name, ": "))
        self.decls[name] = d

    def classical(mut self, mut budget: Budget) raises StoreError:
        """Scalar's classical foundation: its constants and type constructor at first use, its four named axioms."""
        var s = _classical_layer(self.t, self.e, budget)
        self.axiom("classical.excluded_middle", s.excluded_middle, budget)
        self.axiom("classical.funext", s.funext, budget)
        self.axiom("classical.choice", s.choice, budget)
        self.axiom("classical.infinity", s.infinity, budget)

    def definitions(mut self, mut budget: Budget) raises StoreError:
        """The standard-names definitions of ?! and cond, recorded by name."""
        var std = _standard_definitions(self.t, self.e, budget)
        self.decls["judgment_store.hol.Data.Bool.?!"] = std[0]
        self.decls["judgment_store.hol.Data.Bool.cond"] = std[1]

    def isabelle_definitions(mut self, mut budget: Budget) raises StoreError:
        """The Isabelle layer's class `HOL.type` and definition `HOL.The`, recorded by name."""
        var isa = _isabelle_class_and_description(self.t, self.e, budget)
        self.decls["HOL.type"] = isa[0]
        self.decls["HOL.The"] = isa[1]

    def definition_equation(mut self, name: StaticString, constant: StaticString, mut budget: Budget) raises StoreError:
        """A `Proven` named `name` of a Definition's equation at its own parameters."""
        var d = self.e.definition_theorem(self.e.constant(self.t.name(constant, budget), budget), budget)
        var ops: List[UInt64] = [d.declaration, d.part]
        self.proven(name, self.commit(RULE_DEFINE_CONST, ops, budget), budget)

    def definition_equations(mut self, mut budget: Budget) raises StoreError:
        """The standard-names equations for ~, ?, ?! and cond: uses of the core's and the profile's Definitions."""
        self.definition_equation("judgment_store.hol.definition.Data.Bool.~", "Data.Bool.~", budget)
        self.definition_equation("judgment_store.hol.definition.Data.Bool.?", "Data.Bool.?", budget)
        self.definition_equation("judgment_store.hol.definition.Data.Bool.?!", "judgment_store.hol.Data.Bool.?!", budget)
        self.definition_equation("judgment_store.hol.definition.Data.Bool.cond", "judgment_store.hol.Data.Bool.cond", budget)
