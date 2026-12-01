"""Proofs of the Isabelle foundation's `Proven` schemes on a proof DAG, from checked rows only.

Each function proves one scheme of the logic and HOL layers over the construction engine: contexts are `nd_fix` and
`nd_assume` frames, the natural-deduction rules are checked rows (`Constructor.nd_row`), and the equality steps are
`Derivations`'. Each returns the committed proof row; its conclusion is the scheme's statement, closed, with no
hypothesis, so the `Proven` declaration the caller makes has a fixed identity (ST1.4, Definition I-2).
"""
from std.collections import Dict
from std.memory import Pointer
from fp.adt import GraphFoldHandler, GraphScratch, dag_fold_memoized
from termbank import Budget
from ._dag_graph import _CheckViewNodeGraph
from termbank.dag import (
    HeadId, NodeId, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_AXIOM, RULE_CONVERT, RULE_DEFINE_CONST,
    RULE_EQ_ABSTRACT, RULE_FALSE_ELIM, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM,
    RULE_IMP_INTRO, RULE_OR_ELIM, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_SUBST, RULE_TRUTH,
)
from ._construction_types import Constructor, Derivations
from judgment_core import DagCheckView, Scratch, ScratchLimits, type_params
from .errors import StoreError, StoreErrorKind, _context
from ._construction_dag import _DagConstruction
from ._isabelle_foundation_dag import _Terms


def _library(e: StoreError) -> StoreError:
    return _context(e, "foundation proof: ")


struct _Nd(Movable):
    """Natural-deduction steps over the engine: frames, hypotheses, the rules of ⇒ and ∀, and equality steps."""

    var d: Derivations
    var propext_decl: UInt32
    """The core's `propext`, citable; `NONE` until `cite_propext`."""
    var funext_decl: UInt32
    """The profile's extensionality axiom (`classical.funext`), made through the engine; `NONE` until set."""
    var em_decl: UInt32
    """The profile's excluded-middle axiom (`classical.excluded_middle`), made through the engine; `NONE` until set."""

    def __init__(out self):
        self.d = Derivations()
        self.propext_decl = 0xFFFF_FFFF
        self.funext_decl = 0xFFFF_FFFF
        self.em_decl = 0xFFFF_FFFF

    @staticmethod
    def top(e: _DagConstruction) -> UInt32:
        return e.engine.top

    @staticmethod
    def fix(mut e: _DagConstruction, mut t: _Terms, parent: UInt32, name: StaticString, type: UInt64,
            mut budget: Budget) raises StoreError -> Tuple[UInt32, UInt32, UInt64]:
        # A local of `type` over `parent`: (local, its frame, its term). Its name is reserved, `·` and `name` (D10):
        # no article or session variable takes it. The proofs fix each name over distinct frames (chained, or over
        # different assumptions), so each call that needs a new local gets one.
        var n: UInt64
        try:
            n = UInt64(e.engine.w[].intern_bytes(String("·", name).as_bytes(), budget).index)
        except err:
            raise StoreError(StoreErrorKind.LIMIT, String("a foundation name: ", err.message))
        try:
            var lf = e.engine.nd_fix(parent, n, type, budget)
            return (lf[0], lf[1], e.engine.variable_term(UInt64(lf[0]), budget))
        except err:
            raise _library(err)

    @staticmethod
    def assume(mut e: _DagConstruction, parent: UInt32, proposition: UInt64, mut budget: Budget) raises StoreError -> UInt32:
        try:
            return e.engine.nd_assume(parent, proposition, budget)
        except err:
            raise _library(err)

    @staticmethod
    def row(mut e: _DagConstruction, rule: UInt8, ops: List[UInt64], mut budget: Budget) raises StoreError -> UInt32:
        try:
            return e.engine.nd_row(rule, ops, budget)
        except err:
            raise _library(err)

    @staticmethod
    def row_axiom(mut e: _DagConstruction, axiom: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # An axiom made through the engine, cited at its own parameters.
        return Self.row(e, RULE_AXIOM, [UInt64(axiom), 0], budget)

    @staticmethod
    def hypothesis(mut e: _DagConstruction, frame: UInt32, h: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        return Self.row(e, RULE_HYPOTHESIS, [UInt64(frame), UInt64(h)], budget)

    @staticmethod
    def at(mut e: _DagConstruction, frame: UInt32, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # p at the entry frame `frame` below its site: unchanged when its site's entry frame is `frame`, else
        # and_left(and_intro(p, truth(frame))): the placement of a step at a given context.
        try:
            var v = DagCheckView(e.engine.w[].view())
            var f = v.proof_context(p)
            while f != 0 and v.ctx_entry_kind(f) == 0:
                f = v.ctx_parent(f)
            if f == frame:
                return p
        except err:
            raise _library(err)
        var truth = Self.row(e, RULE_TRUTH, [UInt64(frame)], budget)
        return Self.row(e, RULE_AND_LEFT, [UInt64(Self.row(e, RULE_AND_INTRO, [UInt64(p), UInt64(truth)], budget))], budget)

    @staticmethod
    def imp_intro(mut e: _DagConstruction, h: UInt32, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        return Self.row(e, RULE_IMP_INTRO, [UInt64(h), UInt64(Self.at(e, h, p, budget))], budget)

    @staticmethod
    def forall_intro(mut e: _DagConstruction, x: UInt32, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        var frame: UInt32
        try:
            frame = DagCheckView(e.engine.w[].view()).local_frame(x)
        except err:
            raise _library(err)
        return Self.row(e, RULE_FORALL_INTRO, [UInt64(x), UInt64(Self.at(e, frame, p, budget))], budget)

    @staticmethod
    def eq_abstract(mut e: _DagConstruction, x: UInt32, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        var frame: UInt32
        try:
            frame = DagCheckView(e.engine.w[].view()).local_frame(x)
        except err:
            raise _library(err)
        return Self.row(e, RULE_EQ_ABSTRACT, [UInt64(x), UInt64(Self.at(e, frame, p, budget))], budget)

    @staticmethod
    def imp_elim(mut e: _DagConstruction, p: UInt32, q: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        return Self.row(e, RULE_IMP_ELIM, [UInt64(p), UInt64(q)], budget)

    @staticmethod
    def truth(mut e: _DagConstruction, frame: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        return Self.row(e, RULE_TRUTH, [UInt64(frame)], budget)

    @staticmethod
    def conclusion(e: _DagConstruction, p: UInt32) raises StoreError -> UInt64:
        try:
            return UInt64(DagCheckView(e.engine.w[].view()).proof_conclusion(p))
        except err:
            raise _library(err)

    @staticmethod
    def site(e: _DagConstruction, p: UInt32) raises StoreError -> UInt32:
        try:
            return DagCheckView(e.engine.w[].view()).proof_context(p)
        except err:
            raise _library(err)

    def cite_propext(mut self, mut e: _DagConstruction, mut budget: Budget) raises StoreError:
        """Make the core's `propext` citable (once).

        Args:
            e: The engine.
            budget: Charged.

        Raises:
            StoreError: What the engine raises.
        """
        if self.propext_decl != 0xFFFF_FFFF:
            return
        try:
            self.propext_decl = e.engine.core_axiom("core.propext", budget).index
        except err:
            raise _library(err)

    def propext(mut self, mut e: _DagConstruction, a: UInt64, b: UInt64, forward: UInt32, backward: UInt32,
                mut budget: Budget) raises StoreError -> UInt32:
        # a = b from a ⇒ b and b ⇒ a: propext's axiom row read as its closure, at a and b.
        self.cite_propext(e, budget)
        var rule = Self.row(e, RULE_AXIOM, [UInt64(self.propext_decl), 0], budget)
        rule = Self.forall_elim(e, Self.forall_elim(e, rule, a, budget), b, budget)
        return Self.imp_elim(e, Self.imp_elim(e, rule, forward, budget), backward, budget)

    def funext(mut self, mut e: _DagConstruction, f: UInt64, g: UInt64, x: UInt32, domain: UInt64, codomain: UInt64,
               pointwise: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # f = g from f x = g x over the local x: the extensionality axiom at (domain, codomain).
        if self.funext_decl == 0xFFFF_FFFF:
            raise StoreError(StoreErrorKind.LIBRARY, "foundation proof: the extensionality axiom is not set")
        var general = Self.forall_intro(e, x, pointwise, budget)
        var a: UInt64
        var b: UInt64
        try:
            var v = DagCheckView(e.engine.w[].view())
            a = UInt64(v.decl_param(self.funext_decl, 0))
            b = UInt64(v.decl_param(self.funext_decl, 1))
        except err:
            raise _library(err)
        var rule = Self.row(e, RULE_AXIOM, [UInt64(self.funext_decl), 0], budget)
        rule = Self.row(e, RULE_SUBST, [UInt64(rule), 2, a, domain, b, codomain, 0], budget)
        rule = Self.forall_elim(e, Self.forall_elim(e, rule, f, budget), g, budget)
        return Self.imp_elim(e, rule, general, budget)

    def true_eq(mut self, mut e: _DagConstruction, mut t: _Terms, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # A = True from A, at p's site.
        var context = Self.site(e, p)
        var statement = Self.conclusion(e, p)
        var truth = t.const(e, "Data.Bool.T", t.prop(e, budget), budget)
        var h = Self.assume(e, context, statement, budget)
        var forward = Self.imp_intro(e, h, Self.truth(e, h, budget), budget)
        var u = Self.assume(e, context, truth, budget)
        var weakened = Self.row(e, RULE_AND_LEFT, [UInt64(Self.row(e, RULE_AND_INTRO, [UInt64(p), UInt64(Self.truth(e, u, budget))], budget))], budget)
        var backward = Self.imp_intro(e, u, weakened, budget)
        return self.propext(e, statement, truth, forward, backward, budget)

    def from_true(mut self, mut e: _DagConstruction, mut t: _Terms, equation: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # A from A = True.
        var truth = Self.truth(e, Self.site(e, equation), budget)
        return self.eq_subst(e, _identity(e, t, budget), self.eq_sym(e, equation, budget), truth, budget)

    @staticmethod
    def forall_elim(mut e: _DagConstruction, p: UInt32, term: UInt64, mut budget: Budget) raises StoreError -> UInt32:
        return Self.row(e, RULE_FORALL_ELIM, [UInt64(p), term], budget)


    def eq_refl(mut self, mut e: _DagConstruction, term: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt32:
        try:
            return self.d.eq_refl(e.engine, term, type, budget)
        except err:
            raise _library(err)

    def eq_sym(mut self, mut e: _DagConstruction, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        try:
            return self.d.eq_sym(e.engine, p, budget)
        except err:
            raise _library(err)

    def eq_trans(mut self, mut e: _DagConstruction, p: UInt32, q: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        try:
            return self.d.eq_trans(e.engine, p, q, budget)
        except err:
            raise _library(err)

    def eq_apply(mut self, mut e: _DagConstruction, p: UInt32, q: List[UInt32], mut budget: Budget) raises StoreError -> UInt32:
        try:
            return self.d.eq_apply(e.engine, p, q, budget)
        except err:
            raise _library(err)

    def eq_subst(mut self, mut e: _DagConstruction, predicate: UInt64, p: UInt32, q: UInt32,
                 mut budget: Budget) raises StoreError -> UInt32:
        try:
            return self.d.eq_subst(e.engine, predicate, p, q, budget)
        except err:
            raise _library(err)


def _identity(mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    # λp:bool. p.
    var prop = t.prop(e, budget)
    var p = t.local(e, "p", prop, budget)
    return e.abstraction(p, t.var(e, p, budget), budget)


def pure(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, kind: Int, mut budget: Budget) raises StoreError -> UInt64:
    """The Pure schemes: 0 reflexive, 1 symmetric, 2 transitive, 4 equal_elim, 5 abstract_rule
    (and HOL.ext), 6 combination. Kind 3 (equal_intr) needs `propext`: see `equal_intr`.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        kind: The scheme.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` for kind 3 or an unknown kind.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var root = _Nd.top(e)
    if kind == 0:
        var x = _Nd.fix(e, t, root, "x", alpha, budget)
        return UInt64(_Nd.forall_intro(e, x[0], n.eq_refl(e, x[2], alpha, budget), budget))
    if kind == 1 or kind == 2:
        var x = _Nd.fix(e, t, root, "x", alpha, budget)
        var y = _Nd.fix(e, t, x[1], "y", alpha, budget)
        if kind == 1:
            var h = _Nd.assume(e, y[1], t.eq(e, alpha, x[2], y[2], budget), budget)
            var proof = _Nd.imp_intro(e, h, n.eq_sym(e, _Nd.hypothesis(e, h, h, budget), budget), budget)
            return UInt64(_Nd.forall_intro(e, x[0], _Nd.forall_intro(e, y[0], proof, budget), budget))
        var z = _Nd.fix(e, t, y[1], "z", alpha, budget)
        var h = _Nd.assume(e, z[1], t.eq(e, alpha, x[2], y[2], budget), budget)
        var j = _Nd.assume(e, h, t.eq(e, alpha, y[2], z[2], budget), budget)
        var proof = n.eq_trans(e, _Nd.hypothesis(e, j, h, budget), _Nd.hypothesis(e, j, j, budget), budget)
        proof = _Nd.imp_intro(e, h, _Nd.imp_intro(e, j, proof, budget), budget)
        return UInt64(_Nd.forall_intro(e, x[0], _Nd.forall_intro(e, y[0], _Nd.forall_intro(e, z[0], proof, budget), budget), budget))
    if kind == 4:
        var p = _Nd.fix(e, t, root, "P", prop, budget)
        var q = _Nd.fix(e, t, p[1], "Q", prop, budget)
        var h = _Nd.assume(e, q[1], t.eq(e, prop, p[2], q[2], budget), budget)
        var j = _Nd.assume(e, h, p[2], budget)
        var identity = _identity(e, t, budget)
        var result = n.eq_subst(e, identity, _Nd.hypothesis(e, j, h, budget), _Nd.hypothesis(e, j, j, budget), budget)
        result = _Nd.imp_intro(e, h, _Nd.imp_intro(e, j, result, budget), budget)
        return UInt64(_Nd.forall_intro(e, p[0], _Nd.forall_intro(e, q[0], result, budget), budget))
    if kind != 5 and kind != 6:
        raise StoreError(StoreErrorKind.LIBRARY, String("foundation proof: no Pure scheme ", kind, " without propext"))
    var beta = t.tvar(e, "B", budget)
    var ft = t.arrow(e, alpha, beta, budget)
    var f = _Nd.fix(e, t, root, "f", ft, budget)
    var g = _Nd.fix(e, t, f[1], "g", ft, budget)
    if kind == 5:
        var x = t.local(e, "x", alpha, budget)
        var xv = t.var(e, x, budget)
        var pointwise = t.quantifier(e, "Data.Bool.!", x, alpha,
                                     t.eq(e, beta, t.app(e, f[2], xv, budget), t.app(e, g[2], xv, budget), budget), budget)
        var h = _Nd.assume(e, g[1], pointwise, budget)
        var y = _Nd.fix(e, t, h, "y", alpha, budget)
        var proof = _Nd.forall_elim(e, _Nd.hypothesis(e, h, h, budget), y[2], budget)
        proof = _Nd.imp_intro(e, h, _Nd.eq_abstract(e, y[0], proof, budget), budget)
        return UInt64(_Nd.forall_intro(e, f[0], _Nd.forall_intro(e, g[0], proof, budget), budget))
    var x = _Nd.fix(e, t, g[1], "x", alpha, budget)
    var y = _Nd.fix(e, t, x[1], "y", alpha, budget)
    var h = _Nd.assume(e, y[1], t.eq(e, ft, f[2], g[2], budget), budget)
    var j = _Nd.assume(e, h, t.eq(e, alpha, x[2], y[2], budget), budget)
    var proof = n.eq_apply(e, _Nd.hypothesis(e, j, h, budget), [_Nd.hypothesis(e, j, j, budget)], budget)
    proof = _Nd.imp_intro(e, h, _Nd.imp_intro(e, j, proof, budget), budget)
    return UInt64(_Nd.forall_intro(e, f[0], _Nd.forall_intro(e, g[0], _Nd.forall_intro(e, x[0],
        _Nd.forall_intro(e, y[0], proof, budget), budget), budget), budget))


def imp_identity(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """HOL.impI and HOL.mp: ∀P Q. (P ⇒ Q) ⇒ (P ⇒ Q).

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var prop = t.prop(e, budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "P", prop, budget)
    var q = _Nd.fix(e, t, p[1], "Q", prop, budget)
    var h = _Nd.assume(e, q[1], t.binary(e, "Data.Bool.==>", p[2], q[2], budget), budget)
    var proof = _Nd.imp_intro(e, h, _Nd.hypothesis(e, h, h, budget), budget)
    return UInt64(_Nd.forall_intro(e, p[0], _Nd.forall_intro(e, q[0], proof, budget), budget))


def reflection(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """HOL.eq_reflection before its guard: ∀x y. x = y ⇒ x = y.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = t.tvar(e, "A", budget)
    var x = _Nd.fix(e, t, _Nd.top(e), "x", alpha, budget)
    var y = _Nd.fix(e, t, x[1], "y", alpha, budget)
    var h = _Nd.assume(e, y[1], t.eq(e, alpha, x[2], y[2], budget), budget)
    var proof = _Nd.imp_intro(e, h, _Nd.hypothesis(e, h, h, budget), budget)
    return UInt64(_Nd.forall_intro(e, x[0], _Nd.forall_intro(e, y[0], proof, budget), budget))


def substitution(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """HOL.subst before its guard: ∀t s P. s = t ⇒ P s ⇒ P t.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var a = _Nd.fix(e, t, _Nd.top(e), "t", alpha, budget)
    var u = _Nd.fix(e, t, a[1], "s", alpha, budget)
    var p = _Nd.fix(e, t, u[1], "P", t.arrow(e, alpha, prop, budget), budget)
    var h = _Nd.assume(e, p[1], t.eq(e, alpha, u[2], a[2], budget), budget)
    var j = _Nd.assume(e, h, t.app(e, p[2], u[2], budget), budget)
    var proof = n.eq_subst(e, p[2], _Nd.hypothesis(e, j, h, budget), _Nd.hypothesis(e, j, j, budget), budget)
    proof = _Nd.imp_intro(e, h, _Nd.imp_intro(e, j, proof, budget), budget)
    return UInt64(_Nd.forall_intro(e, a[0], _Nd.forall_intro(e, u[0], _Nd.forall_intro(e, p[0], proof, budget), budget), budget))


def equal_intr(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """Pure.equal_intr: ∀P Q. (P ⇒ Q) ⇒ (Q ⇒ P) ⇒ P = Q, by `propext`.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var prop = t.prop(e, budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "P", prop, budget)
    var q = _Nd.fix(e, t, p[1], "Q", prop, budget)
    var h = _Nd.assume(e, q[1], t.binary(e, "Data.Bool.==>", p[2], q[2], budget), budget)
    var j = _Nd.assume(e, h, t.binary(e, "Data.Bool.==>", q[2], p[2], budget), budget)
    var result = n.propext(e, p[2], q[2], _Nd.hypothesis(e, j, h, budget), _Nd.hypothesis(e, j, j, budget), budget)
    result = _Nd.imp_intro(e, h, _Nd.imp_intro(e, j, result, budget), budget)
    return UInt64(_Nd.forall_intro(e, p[0], _Nd.forall_intro(e, q[0], result, budget), budget))


def _forall_const(mut e: _DagConstruction, mut t: _Terms, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    # forall[τ] as a term.
    var prop = t.prop(e, budget)
    return t.const(e, "Data.Bool.!", t.arrow(e, t.arrow(e, type, prop, budget), prop, budget), budget)


def _connective(mut e: _DagConstruction, mut t: _Terms, name: StaticString, mut budget: Budget) raises StoreError -> UInt64:
    # A binary connective as a term.
    var prop = t.prop(e, budget)
    return t.const(e, name, t.arrow(e, prop, t.arrow(e, prop, prop, budget), budget), budget)


def true_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool.T`: True = ((λp. p) = (λp. p)).

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var prop = t.prop(e, budget)
    var root = _Nd.top(e)
    var identity = _identity(e, t, budget)
    var pp = t.arrow(e, prop, prop, budget)
    var expected = t.eq(e, pp, identity, identity, budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var u = _Nd.assume(e, root, truth, budget)
    var forward = _Nd.imp_intro(e, u, n.eq_refl(e, identity, pp, budget), budget)
    var h = _Nd.assume(e, root, expected, budget)
    var backward = _Nd.imp_intro(e, h, _Nd.truth(e, h, budget), budget)
    return UInt64(n.propext(e, truth, expected, forward, backward, budget))


def false_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool.F`: False = (∀p. p).

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var prop = t.prop(e, budget)
    var root = _Nd.top(e)
    var expected = t.app(e, _forall_const(e, t, prop, budget), _identity(e, t, budget), budget)
    var falsity = t.const(e, "Data.Bool.F", prop, budget)
    var f = _Nd.assume(e, root, falsity, budget)
    var forward = _Nd.imp_intro(e, f, _Nd.row(e, RULE_FALSE_ELIM, [UInt64(_Nd.hypothesis(e, f, f, budget)), expected], budget), budget)
    var h = _Nd.assume(e, root, expected, budget)
    var backward = _Nd.imp_intro(e, h, _Nd.forall_elim(e, _Nd.hypothesis(e, h, h, budget), falsity, budget), budget)
    return UInt64(n.propext(e, falsity, expected, forward, backward, budget))


def forall_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool.!`: forall = λp. p = (λx. True).

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the extensionality axiom is not set.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var pred_type = t.arrow(e, alpha, prop, budget)
    var all = _forall_const(e, t, alpha, budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "p", pred_type, budget)
    var x = t.local(e, "x", alpha, budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var truth_function = e.abstraction(x, truth, budget)
    var equation = t.eq(e, pred_type, p[2], truth_function, budget)
    var universal = t.app(e, all, p[2], budget)
    var h = _Nd.assume(e, p[1], universal, budget)
    var y = _Nd.fix(e, t, h, "x", alpha, budget)
    var instance = _Nd.forall_elim(e, _Nd.hypothesis(e, h, h, budget), y[2], budget)
    var equal = n.funext(e, p[2], truth_function, y[0], alpha, prop, n.true_eq(e, t, instance, budget), budget)
    var forward = _Nd.imp_intro(e, h, equal, budget)
    var g = _Nd.assume(e, p[1], equation, budget)
    var z = _Nd.fix(e, t, g, "x", alpha, budget)
    var universal_truth = _Nd.forall_intro(e, z[0], _Nd.truth(e, z[1], budget), budget)
    var forall_eq = n.eq_apply(e, n.eq_refl(e, all, t.arrow(e, pred_type, prop, budget), budget), [_Nd.hypothesis(e, g, g, budget)], budget)
    var native_proof = n.eq_subst(e, _identity(e, t, budget), n.eq_sym(e, forall_eq, budget), universal_truth, budget)
    var backward = _Nd.imp_intro(e, g, native_proof, budget)
    var pointwise = n.propext(e, universal, equation, forward, backward, budget)
    var expected = e.abstraction(UInt64(p[0]), equation, budget)
    return UInt64(n.funext(e, all, expected, p[0], pred_type, prop, pointwise, budget))


def and_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool./\\`: and = λp q. (λf. f p q) = (λf. f T T).

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the extensionality axiom is not set.
    """
    var prop = t.prop(e, budget)
    var pp = t.arrow(e, prop, prop, budget)
    var ft = t.arrow(e, prop, pp, budget)
    var conj = _connective(e, t, "Data.Bool./\\", budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "p", prop, budget)
    var q = _Nd.fix(e, t, p[1], "q", prop, budget)
    var f = t.local(e, "f", ft, budget)
    var fv = t.var(e, f, budget)
    var lhs = e.abstraction(f, t.app2(e, fv, p[2], q[2], budget), budget)
    var rhs = e.abstraction(f, t.app2(e, fv, truth, truth, budget), budget)
    var encoded = t.eq(e, t.arrow(e, ft, prop, budget), lhs, rhs, budget)
    var native = t.app2(e, conj, p[2], q[2], budget)
    var h = _Nd.assume(e, q[1], native, budget)
    var evidence = _Nd.hypothesis(e, h, h, budget)
    var pe = n.true_eq(e, t, _Nd.row(e, RULE_AND_LEFT, [UInt64(evidence)], budget), budget)
    var qe = n.true_eq(e, t, _Nd.row(e, RULE_AND_RIGHT, [UInt64(evidence)], budget), budget)
    var g = _Nd.fix(e, t, h, "f", ft, budget)
    var applied = n.eq_apply(e, n.eq_refl(e, g[2], ft, budget), [pe, qe], budget)
    var forward = _Nd.imp_intro(e, h, _Nd.eq_abstract(e, g[0], applied, budget), budget)
    var k = _Nd.assume(e, q[1], encoded, budget)
    var eq = _Nd.hypothesis(e, k, k, budget)
    var a = t.local(e, "a", prop, budget)
    var b = t.local(e, "b", prop, budget)
    var left = e.abstraction(a, e.abstraction(b, t.var(e, a, budget), budget), budget)
    var right = e.abstraction(a, e.abstraction(b, t.var(e, b, budget), budget), budget)
    var pl = n.from_true(e, t, n.eq_apply(e, eq, [n.eq_refl(e, left, ft, budget)], budget), budget)
    var qr = n.from_true(e, t, n.eq_apply(e, eq, [n.eq_refl(e, right, ft, budget)], budget), budget)
    var backward = _Nd.imp_intro(e, k, _Nd.row(e, RULE_AND_INTRO, [UInt64(pl), UInt64(qr)], budget), budget)
    var pointwise = n.propext(e, native, encoded, forward, backward, budget)
    var inner = e.abstraction(UInt64(q[0]), encoded, budget)
    var lifted = n.funext(e, t.app(e, conj, p[2], budget), inner, q[0], prop, prop, pointwise, budget)
    var expected = e.abstraction(UInt64(p[0]), inner, budget)
    return UInt64(n.funext(e, conj, expected, p[0], prop, pp, lifted, budget))


def imp_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool.==>`: imp = λp q. (p ∧ q) = p.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the extensionality axiom is not set.
    """
    var prop = t.prop(e, budget)
    var pp = t.arrow(e, prop, prop, budget)
    var imp = _connective(e, t, "Data.Bool.==>", budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "p", prop, budget)
    var q = _Nd.fix(e, t, p[1], "q", prop, budget)
    var both = t.binary(e, "Data.Bool./\\", p[2], q[2], budget)
    var native = t.app2(e, imp, p[2], q[2], budget)
    var encoded = t.eq(e, prop, both, p[2], budget)
    var h = _Nd.assume(e, q[1], native, budget)
    var hp = _Nd.assume(e, h, p[2], budget)
    var ep = _Nd.hypothesis(e, hp, hp, budget)
    var eq = _Nd.imp_elim(e, _Nd.hypothesis(e, h, h, budget), ep, budget)
    var p_to_both = _Nd.imp_intro(e, hp, _Nd.row(e, RULE_AND_INTRO, [UInt64(ep), UInt64(eq)], budget), budget)
    var hb = _Nd.assume(e, h, both, budget)
    var both_to_p = _Nd.imp_intro(e, hb, _Nd.row(e, RULE_AND_LEFT, [UInt64(_Nd.hypothesis(e, hb, hb, budget))], budget), budget)
    var forward = _Nd.imp_intro(e, h, n.propext(e, both, p[2], both_to_p, p_to_both, budget), budget)
    var he = _Nd.assume(e, q[1], encoded, budget)
    var hpp = _Nd.assume(e, he, p[2], budget)
    var pair = n.eq_subst(e, _identity(e, t, budget), n.eq_sym(e, _Nd.hypothesis(e, he, he, budget), budget),
                          _Nd.hypothesis(e, hpp, hpp, budget), budget)
    var backward = _Nd.imp_intro(e, he, _Nd.imp_intro(e, hpp, _Nd.row(e, RULE_AND_RIGHT, [UInt64(pair)], budget), budget), budget)
    var pointwise = n.propext(e, native, encoded, forward, backward, budget)
    var inner = e.abstraction(UInt64(q[0]), encoded, budget)
    var lifted = n.funext(e, t.app(e, imp, p[2], budget), inner, q[0], prop, prop, pointwise, budget)
    var expected = e.abstraction(UInt64(p[0]), inner, budget)
    return UInt64(n.funext(e, imp, expected, p[0], prop, pp, lifted, budget))


def or_definition(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.definition.Data.Bool.\\/`: or = λp q. ∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the extensionality axiom is not set.
    """
    var prop = t.prop(e, budget)
    var pp = t.arrow(e, prop, prop, budget)
    var disj = _connective(e, t, "Data.Bool.\\/", budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "p", prop, budget)
    var q = _Nd.fix(e, t, p[1], "q", prop, budget)
    var native = t.app2(e, disj, p[2], q[2], budget)
    var r = t.local(e, "r", prop, budget)
    var rt = t.var(e, r, budget)
    var body = t.binary(e, "Data.Bool.==>", t.binary(e, "Data.Bool.==>", p[2], rt, budget),
                        t.binary(e, "Data.Bool.==>", t.binary(e, "Data.Bool.==>", q[2], rt, budget), rt, budget), budget)
    var encoded = t.quantifier(e, "Data.Bool.!", r, prop, body, budget)
    var h = _Nd.assume(e, q[1], native, budget)
    var rr = _Nd.fix(e, t, h, "r", prop, budget)
    var l = _Nd.assume(e, rr[1], t.binary(e, "Data.Bool.==>", p[2], rr[2], budget), budget)
    var right = _Nd.assume(e, l, t.binary(e, "Data.Bool.==>", q[2], rr[2], budget), budget)
    var result = _Nd.row(e, RULE_OR_ELIM, [UInt64(_Nd.hypothesis(e, right, h, budget)), UInt64(_Nd.hypothesis(e, right, l, budget)),
                                       UInt64(_Nd.hypothesis(e, right, right, budget))], budget)
    result = _Nd.imp_intro(e, l, _Nd.imp_intro(e, right, result, budget), budget)
    var forward = _Nd.imp_intro(e, h, _Nd.forall_intro(e, rr[0], result, budget), budget)
    var k = _Nd.assume(e, q[1], encoded, budget)
    var choose = _Nd.forall_elim(e, _Nd.hypothesis(e, k, k, budget), native, budget)
    var lp = _Nd.assume(e, k, p[2], budget)
    var rp = _Nd.assume(e, k, q[2], budget)
    var li = _Nd.imp_intro(e, lp, _Nd.row(e, RULE_OR_LEFT, [UInt64(_Nd.hypothesis(e, lp, lp, budget)), q[2]], budget), budget)
    var ri = _Nd.imp_intro(e, rp, _Nd.row(e, RULE_OR_RIGHT, [p[2], UInt64(_Nd.hypothesis(e, rp, rp, budget))], budget), budget)
    var backward = _Nd.imp_intro(e, k, _Nd.imp_elim(e, _Nd.imp_elim(e, choose, li, budget), ri, budget), budget)
    var pointwise = n.propext(e, native, encoded, forward, backward, budget)
    var inner = e.abstraction(UInt64(q[0]), encoded, budget)
    var lifted = n.funext(e, t.app(e, disj, p[2], budget), inner, q[0], prop, prop, pointwise, budget)
    var expected = e.abstraction(UInt64(p[0]), inner, budget)
    return UInt64(n.funext(e, disj, expected, p[0], prop, pp, lifted, budget))


def eta(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.eta`: ∀f:A → B. (λx. f x) = f.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the extensionality axiom is not set.
    """
    var alpha = t.tvar(e, "A", budget)
    var beta = t.tvar(e, "B", budget)
    var f = _Nd.fix(e, t, _Nd.top(e), "f", t.arrow(e, alpha, beta, budget), budget)
    var x = _Nd.fix(e, t, f[1], "x", alpha, budget)
    var applied = t.app(e, f[2], x[2], budget)
    var lam = e.abstraction(UInt64(x[0]), applied, budget)
    var proof = n.funext(e, lam, f[2], x[0], alpha, beta, n.eq_refl(e, applied, beta, budget), budget)
    return UInt64(_Nd.forall_intro(e, f[0], proof, budget))


def guard(mut e: _DagConstruction, members: List[UInt64], proof: UInt32, mut budget: Budget) raises StoreError -> UInt64:
    """Prefix a closed proof's statement with guards: G₁ ⇒ … ⇒ Gₙ ⇒ A.

    Each guard is assumed in turn over the engine's chain; the proof is placed at the last assumption (∧I with ⊤I,
    then ∧E₁, as `move_to` places a step) and the guards are discharged innermost first.

    Args:
        e: The engine.
        members: The guards, canonical propositions such as `class.HOL.type(TYPE[α])`, outermost first.
        proof: A proof row of A.
        budget: Charged.

    Returns:
        The proof row of the guarded statement; `proof` without guards.

    Raises:
        StoreError: What the engine raises.
    """
    if len(members) == 0:
        return UInt64(proof)
    var frames = List[UInt32]()
    var context = _Nd.top(e)
    for m in members:
        context = _Nd.assume(e, context, m, budget)
        frames.append(context)
    var result = proof
    for i in range(len(frames) - 1, -1, -1):
        result = _Nd.imp_intro(e, frames[i], result, budget)
    return UInt64(result)


def true_or_false(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, mut budget: Budget) raises StoreError -> UInt64:
    """HOL.True_or_False: ∀P. (P = True) ∨ (P = False).

    By cases on excluded middle at P: P gives P = True (`true_eq`); ¬P, unfolded to P ⇒ False by `convert`, gives
    P = False by `propext`.

    Args:
        n: The natural-deduction steps; its `em_decl` is set.
        e: The engine.
        t: Term building.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises; `LIBRARY` when the excluded-middle axiom is not set.
    """
    if n.em_decl == 0xFFFF_FFFF:
        raise StoreError(StoreErrorKind.LIBRARY, "foundation proof: the excluded-middle axiom is not set")
    var prop = t.prop(e, budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var falsity = t.const(e, "Data.Bool.F", prop, budget)
    var p = _Nd.fix(e, t, _Nd.top(e), "P", prop, budget)
    var is_true = t.eq(e, prop, p[2], truth, budget)
    var is_false = t.eq(e, prop, p[2], falsity, budget)
    var not_p = t.not_(e, p[2], budget)
    # P ∨ ¬P.
    var em = _Nd.forall_elim(e, _Nd.row(e, RULE_AXIOM, [UInt64(n.em_decl), 0], budget), p[2], budget)
    # P ⇒ (P = True) ∨ (P = False).
    var h = _Nd.assume(e, p[1], p[2], budget)
    var positive = _Nd.row(e, RULE_OR_LEFT, [UInt64(n.true_eq(e, t, _Nd.hypothesis(e, h, h, budget), budget)), is_false], budget)
    var yes = _Nd.imp_intro(e, h, positive, budget)
    # ¬P ⇒ (P = True) ∨ (P = False).
    var j = _Nd.assume(e, p[1], not_p, budget)
    var not_decl: UInt32
    var not_name = t.name("Data.Bool.~", budget)
    try:
        var head = e.engine.constant(not_name, budget)
        not_decl = DagCheckView(e.engine.w[].view()).head_decl(UInt32(head))
    except err:
        raise _library(err)
    var refutes = _Nd.row(e, RULE_CONVERT, [UInt64(_Nd.hypothesis(e, j, j, budget)), t.binary(e, "Data.Bool.==>", p[2], falsity, budget),
                                        1, UInt64(not_decl)], budget)
    var a = _Nd.assume(e, j, p[2], budget)
    var forward = _Nd.imp_intro(e, a, _Nd.imp_elim(e, refutes, _Nd.hypothesis(e, a, a, budget), budget), budget)
    var b = _Nd.assume(e, j, falsity, budget)
    var backward = _Nd.imp_intro(e, b, _Nd.row(e, RULE_FALSE_ELIM, [UInt64(_Nd.hypothesis(e, b, b, budget)), p[2]], budget), budget)
    var negative = _Nd.row(e, RULE_OR_RIGHT, [is_true, UInt64(n.propext(e, p[2], falsity, forward, backward, budget))], budget)
    var no = _Nd.imp_intro(e, j, negative, budget)
    var cases = _Nd.row(e, RULE_OR_ELIM, [UInt64(em), UInt64(yes), UInt64(no)], budget)
    return UInt64(_Nd.forall_intro(e, p[0], cases, budget))


def _itself(mut e: _DagConstruction, mut t: _Terms, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    # itself(τ).
    var args: List[UInt64] = [type]
    return e.type_application(e.type_operator(t.name("core.itself", budget), budget), Span(args), budget)


def _predicate_equation(mut e: _DagConstruction, mut t: _Terms, type: UInt64, mut budget: Budget) raises StoreError -> UInt32:
    # The defining equation of HOL.type's predicate, class.HOL.type[τ] = λx. True: its defineConst row, instantiated
    # at τ by an inst row.
    var pname = t.name("class.HOL.type", budget)
    var defined: UInt64
    var part: UInt32
    try:
        var dt = e.engine.definition_theorem(e.engine.constant(pname, budget), budget)
        defined = UInt64(dt[0].index)
        part = dt[1]
    except err:
        raise _library(err)
    var equation = _Nd.row(e, RULE_DEFINE_CONST, [defined, UInt64(part)], budget)
    var alpha: UInt64
    try:
        var v = DagCheckView(e.engine.w[].view())
        var s = Scratch(ScratchLimits(1 << 12, 1 << 24))
        s.steps = UInt64.MAX
        var at = len(s.words)
        _ = type_params(v, s, UInt64(v.proof_conclusion(equation)))
        alpha = s.words[at]
    except err:
        raise _library(err)
    if alpha != type:
        equation = _Nd.row(e, RULE_SUBST, [UInt64(equation), 1, alpha, type, 0], budget)
    return equation


def member(mut e: _DagConstruction, mut t: _Terms, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """`class.HOL.type(TYPE[τ])`, the guard `guard` assumes for τ (Definition Y-8).

    The predicate at τ is read from the left side of its defining equation instantiated at τ.

    Args:
        e: The engine; `HOL.type` is declared.
        t: Term building.
        type: τ.
        budget: Charged.

    Returns:
        The proposition.

    Raises:
        StoreError: What the engine raises.
    """
    var equation = _predicate_equation(e, t, type, budget)
    var predicate: UInt64
    try:
        var v = DagCheckView(e.engine.w[].view())
        predicate = UInt64(v.node_child(v.proof_conclusion(equation), 1))
    except err:
        raise _library(err)
    return t.app(e, predicate, t.const(e, "core.TYPE", _itself(e, t, type, budget), budget), budget)


def universal(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """`class.HOL.type(TYPE[τ])`: HOL.type's axiom is True, so its predicate holds everywhere.

    The predicate's defining equation `class.HOL.type[α] = λx. True` (its `defineConst` row, instantiated at τ),
    applied to `TYPE[τ]` by congruence, read backwards, and substituted into ⊤I. The statements of
    `judgment_store.isabelle.universal_type` (at `A`), `HOL.fun_arity` (at `A → B`) and `HOL.itself_arity` (at
    `itself(A)`).

    Args:
        n: The natural-deduction steps.
        e: The engine; `HOL.type` is declared.
        t: Term building.
        type: τ.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var equation = _predicate_equation(e, t, type, budget)
    var itself = _itself(e, t, type, budget)
    var type_term = t.const(e, "core.TYPE", itself, budget)
    var applied = n.eq_apply(e, equation, [n.eq_refl(e, type_term, itself, budget)], budget)
    var truth = _Nd.truth(e, _Nd.top(e), budget)
    return UInt64(n.eq_subst(e, _identity(e, t, budget), n.eq_sym(e, applied, budget), truth, budget))


def use(mut e: _DagConstruction, rule: UInt8, declaration: UInt32, types: List[UInt64], mut budget: Budget) raises StoreError -> UInt32:
    """`use(d, τ̄, [])`: a declaration row (`axiom` 0x10 or `defineConst` 0x12, part 0) at its own
    type parameters, then an `inst` row taking the i-th parameter to `types[i]` (Definition Q-17).

    Args:
        e: The engine; the declaration was made through it.
        rule: The declaration row's kind.
        declaration: The declaration.
        types: Its type arguments, one per parameter.
        budget: Charged.

    Returns:
        The proof row; natural deduction reads it as its closure.

    Raises:
        StoreError: `LIBRARY` for a wrong number of type arguments; what the engine raises.
    """
    var row = _Nd.row(e, rule, [UInt64(declaration), 0], budget)
    var ops: List[UInt64] = [UInt64(row), 0]
    var n: Int
    try:
        n = Int(DagCheckView(e.engine.w[].view()).decl_params(declaration))
    except err:
        raise _library(err)
    if n != len(types):
        raise StoreError(StoreErrorKind.LIBRARY, "foundation proof: use: another number of type parameters")
    try:
        var v = DagCheckView(e.engine.w[].view())
        for i in range(n):
            var p = UInt64(v.decl_param(declaration, UInt32(i)))
            if p != types[i]:
                ops.append(p)
                ops.append(types[i])
    except err:
        raise _library(err)
    var pairs = (len(ops) - 2) // 2
    if pairs == 0:
        return row
    ops[1] = UInt64(pairs)
    ops.append(0)
    return _Nd.row(e, RULE_SUBST, ops, budget)


def some_i(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, choice: UInt32, mut budget: Budget) raises StoreError -> UInt64:
    """Hilbert_Choice.someI before its guard: the choice axiom at `A`, `use(choice, [A], [])`.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        choice: The profile's choice axiom (`classical.choice`), made through the engine.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var types: List[UInt64] = [t.tvar(e, "A", budget)]
    return UInt64(use(e, RULE_AXIOM, choice, types, budget))


def description_law(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, choice: UInt32, description: UInt32,
                    mut budget: Budget) raises StoreError -> UInt64:
    """HOL.the_eq_trivial before its guard: ∀a. The (λx. x = a) = a.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        choice: The profile's choice axiom (`classical.choice`).
        description: The definition `HOL.The`.
        budget: Charged.

    Returns:
        The proof row.

    Raises:
        StoreError: What the engine raises.
    """
    var alpha = t.tvar(e, "A", budget)
    var prop = t.prop(e, budget)
    var a = _Nd.fix(e, t, _Nd.top(e), "a", alpha, budget)
    var x = t.local(e, "x", alpha, budget)
    var y = t.local(e, "y", alpha, budget)
    var xv = t.var(e, x, budget)
    var yv = t.var(e, y, budget)
    var singleton = e.abstraction(x, t.eq(e, alpha, xv, a[2], budget), budget)
    var condition = e.abstraction(x, t.quantifier(e, "Data.Bool.!", y, alpha,
        t.eq(e, prop, t.eq(e, alpha, yv, a[2], budget), t.eq(e, alpha, yv, xv, budget), budget), budget), budget)
    var z = _Nd.fix(e, t, a[1], "z", alpha, budget)
    var reflexivity = n.eq_refl(e, t.eq(e, alpha, z[2], a[2], budget), prop, budget)
    var witness = _Nd.forall_intro(e, z[0], reflexivity, budget)
    var types: List[UInt64] = [alpha]
    var choice_rule = use(e, RULE_AXIOM, choice, types, budget)
    choice_rule = _Nd.forall_elim(e, _Nd.forall_elim(e, choice_rule, condition, budget), a[2], budget)
    var chosen_property = _Nd.imp_elim(e, choice_rule, witness, budget)
    var at_a = _Nd.forall_elim(e, chosen_property, a[2], budget)
    var equation = n.eq_subst(e, _identity(e, t, budget), at_a, n.eq_refl(e, a[2], alpha, budget), budget)
    var defining = use(e, RULE_DEFINE_CONST, description, types, budget)
    var pred_type = t.arrow(e, alpha, prop, budget)
    var applied = n.eq_apply(e, defining, [n.eq_refl(e, singleton, pred_type, budget)], budget)
    return UInt64(_Nd.forall_intro(e, a[0], n.eq_trans(e, applied, n.eq_sym(e, equation, budget), budget), budget))


@fieldwise_init
struct Expansion(Copyable, Movable):
    """A defined connective to expand: its head, its definition theorem's proof row and its type parameters."""

    var head: UInt32
    """The constant's head."""
    var equation: UInt32
    """A closed proof row of `c[ᾱ] = body`."""
    var params: List[UInt64]
    """`ᾱ`, the equation's type variables in the constant's parameter order."""


struct _FirstOccFold[do: Origin[mut=False]](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt8
    comptime State = NoneType
    comptime Error = StoreError

    var v: DagCheckView
    var defs: Pointer[List[Expansion], Self.do]
    var found_idx: Int
    var found_node: UInt64

    def __init__(out self, v: DagCheckView, defs: Pointer[List[Expansion], Self.do]):
        self.v = v.copy()
        self.defs = defs
        self.found_idx = -1
        self.found_node = UInt64(0)

    def enter(mut self, node: UInt32, state: NoneType) raises StoreError -> Optional[UInt8]:
        if self.found_idx >= 0:
            return Optional(UInt8(0))
        return None

    def fold(mut self, node: UInt32, state: NoneType, children: Span[UInt8, _]) raises StoreError -> UInt8:
        if self.found_idx < 0:
            var head = self.v.node_head(node)
            for j in range(len(self.defs[])):
                if head == self.defs[][j].head:
                    self.found_idx = j
                    self.found_node = UInt64(node)
                    break
        return UInt8(0)


def _first_occurrence(e: _DagConstruction, root: UInt64, defs: List[Expansion]) raises StoreError -> Tuple[Int, UInt64]:
    # The first node, children first and left to right, whose head is a defined connective: (its definition, node).
    var v = DagCheckView(e.engine.w[].view())
    var graph = _CheckViewNodeGraph(v)
    var handler = _FirstOccFold(v, Pointer(to=defs))
    var scratch = GraphScratch[UInt8]()
    _ = dag_fold_memoized(graph, UInt32(root), handler, scratch)
    return (handler.found_idx, handler.found_node)


struct _ReplaceFold[eo: Origin[mut=True], to: Origin[mut=False], bo: Origin[mut=True]](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt64
    comptime State = NoneType
    comptime Error = StoreError

    var v: DagCheckView
    var e: Pointer[_DagConstruction, Self.eo]
    var head: UInt32
    var types: Pointer[List[UInt64], Self.to]
    var local_term: UInt64
    var core_app: UInt32
    var budget: Pointer[Budget, Self.bo]

    def __init__(out self, v: DagCheckView, e: Pointer[_DagConstruction, Self.eo], head: UInt32,
                 types: Pointer[List[UInt64], Self.to], local_term: UInt64, core_app: UInt32,
                 budget: Pointer[Budget, Self.bo]):
        self.v = v.copy()
        self.e = e
        self.head = head
        self.types = types
        self.local_term = local_term
        self.core_app = core_app
        self.budget = budget

    def fold(mut self, node: UInt32, state: NoneType, children: Span[UInt64, _]) raises StoreError -> UInt64:
        var k = len(children)
        var tlen = len(self.types[])
        var replace = self.v.node_head(node) == self.head and k >= tlen
        for i in range(tlen):
            replace = replace and UInt64(self.v.node_child(node, UInt32(i))) == self.types[][i]
        var out_children = List[NodeId]()
        if replace:
            if k == tlen:
                return self.local_term
            out_children.append(NodeId(UInt32(self.local_term)))
            for i in range(tlen, k):
                out_children.append(NodeId(UInt32(children[i])))
            return UInt64(self.e[].engine.w[].intern_node(HeadId(self.core_app), 0, Span(out_children), self.budget[]).index)
        for i in range(k):
            out_children.append(NodeId(UInt32(children[i])))
        return UInt64(
            self.e[].engine.w[].intern_node(
                HeadId(self.v.node_head(node)), self.v.node_payload(node), Span(out_children), self.budget[]
            ).index
        )


def _replace(mut e: _DagConstruction, root: UInt64, head: UInt32, types: List[UInt64], local_term: UInt64,
             core_app: UInt32, mut budget: Budget) raises StoreError -> UInt64:
    # root with every spine head[types](args) replaced by app(local, args), rebuilt bottom-up.
    var v = DagCheckView(e.engine.w[].view())
    var graph = _CheckViewNodeGraph(v)
    var handler = _ReplaceFold(v, Pointer(to=e), head, Pointer(to=types), local_term, core_app, Pointer(to=budget))
    var scratch = GraphScratch[UInt64]()
    return dag_fold_memoized(graph, UInt32(root), handler, scratch)


def expand(mut n: _Nd, mut e: _DagConstruction, mut t: _Terms, proof: UInt32, defs: List[Expansion],
           mut budget: Budget) raises StoreError -> UInt64:
    """`judgment_store.hol.expanded.*`: a closed proof with the connectives of `defs` unfolded.

    Repeatedly, at the first occurrence of a defined connective at type arguments τ̄ (children first, left to
    right), every occurrence at τ̄ is replaced by a fresh local ℓ, and `eq_subst` with `λℓ. A[ℓ]` and the definition
    theorem at τ̄ rewrites the proof's statement; β normalizes. The statement reached is the β-normal unfolding of
    every defined connective, whatever the order.

    Args:
        n: The natural-deduction steps.
        e: The engine.
        t: Term building.
        proof: A closed proof row, natural-deduction or sequent.
        defs: The connectives to unfold.
        budget: Charged.

    Returns:
        The proof row of the expanded statement.

    Raises:
        StoreError: What the engine raises.
    """
    var row = proof
    var core_app = e.engine.core.app
    var count = 0
    while True:
        count += 1
        if count > 10000:
            raise StoreError(StoreErrorKind.LIMIT, "foundation proof: expand does not terminate")
        var statement = _Nd.conclusion(e, row)
        var found: Tuple[Int, UInt64]
        try:
            found = _first_occurrence(e, statement, defs)
        except err:
            raise _library(err)
        if found[0] < 0:
            return UInt64(row)
        ref d = defs[found[0]]
        var types = List[UInt64]()
        var equation = d.equation
        var type: UInt64
        try:
            var v = DagCheckView(e.engine.w[].view())
            for i in range(len(d.params)):
                types.append(UInt64(v.node_child(UInt32(found[1]), UInt32(i))))
        except err:
            raise _library(err)
        var ops: List[UInt64] = [UInt64(equation), 0]
        for i in range(len(d.params)):
            if d.params[i] != types[i]:
                ops.append(d.params[i])
                ops.append(types[i])
        if len(ops) > 2:
            ops[1] = UInt64((len(ops) - 2) // 2)
            ops.append(0)
            equation = _Nd.row(e, RULE_SUBST, ops, budget)
        var eq_node = UInt32(_Nd.conclusion(e, equation))
        try:
            type = UInt64(DagCheckView(e.engine.w[].view()).node_child(eq_node, 0))
        except err:
            raise _library(err)
        var local = t.local(e, "judgment_store.expand", type, budget)
        var local_term = t.var(e, local, budget)
        var replaced: UInt64
        try:
            replaced = _replace(e, statement, d.head, types, local_term, core_app, budget)
        except err:
            raise _library(err)
        var motive = e.abstraction(local, replaced, budget)
        row = n.eq_subst(e, motive, equation, row, budget)
