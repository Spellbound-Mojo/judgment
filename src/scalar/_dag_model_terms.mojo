"""The native syntax and case construction of the conservative HOL model, over a proof-DAG session.

The session reaches the choice operation of the Isabelle profile by name, recorded in the natives as the constant
`classical.epsilon`, and checks it before use (`_checked_choice`): its type is `(α → Prop) → α` and the law
`classical.choice` states `∀P x. P x → P (ε P)` of it, or the model is refused with `NO_MATCH`.

The model's conditionals select a value of the carrier (`choose`), except the product's directions, which select a
complex value (`choose_complex`).
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Definition as DagDefinition, Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, arrow as dag_arrow, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import fresh_name as _fresh
from ._dag_classical import _Fresh
from ._dag_model_carrier import _DagModelCarrier
from ._dag_natives import _DagNatives


def _model_choice(d: _DagSession, natives: _DagNatives, alpha: DagType) raises LibError -> DagExpr:
    """The classical choice operation `ε : (α → Prop) → α` at a type."""
    return natives.constant(d, "classical.epsilon", [alpha])


def _checked_choice(d: _DagSession, natives: _DagNatives) raises LibError:
    """Check the recorded choice operation: `(α → Prop) → α`, with the law `classical.choice` stating
    `∀P x. P x → P (ε P)` of it at a schematic `α`.

    Raises:
        LibError: `NO_MATCH` for a choice operation that is not recorded or not declared, of another type, or without
            that law (a law that does not convert to it); `LIMIT` and `KERNEL` otherwise unchanged.
    """
    var converting = False
    try:
        var alpha = d.type_var("scalar.model.choice.check.a")
        var epsilon = _model_choice(d, natives, alpha)
        var p = d.fix(d.base(), _fresh(d, "P"), dag_arrow(alpha, d.prop_type()))
        var x = d.fix(p[0], _fresh(d, "x"), alpha)
        # The application is refused for an operation of another type.
        var expected = dag_implies(p[1].apply([x[1]]), p[1].apply([epsilon.apply([p[1]])]))
        var law = d.use(x[0], d.fact("classical.choice"), [p[1], x[1]], [alpha])
        converting = True
        _ = d.convert(law, expected)
    except e:
        # A spent allowance is not an answer about the choice operation, nor is a kernel failure before the
        # conversion: they keep their kind. The kernel refuses terms that do not convert (`KERNEL`): then the law is
        # not of this operation.
        if e.kind == LibErrorKind.LIMIT or (e.kind == LibErrorKind.KERNEL and not converting):
            raise e^
        raise _no_choice(e)


def _no_choice(e: LibError) -> LibError:
    return LibError(LibErrorKind.NO_MATCH, String("the model requires the classical choice principle: ", e))


def _model_ite(d: _DagSession, natives: _DagNatives, name: String, parameter: String,
               mut v: _Fresh) raises LibError -> DagDefinition:
    """Define the polymorphic conditional `λP x y. ε z. (P → z = x) ∧ (¬P → z = y)` at a schematic `α` named
    `parameter`."""
    var alpha = d.type_var(parameter)
    var p = v(d, "P", d.prop_type())
    var x = v(d, "x", alpha)
    var y = v(d, "y", alpha)
    var z = v(d, "z", alpha)
    var predicate = dag_lambda(z, dag_implies(p, z == x) & dag_implies(~p, z == y))
    var body = dag_lambda(p, dag_lambda(x, dag_lambda(y, _model_choice(d, natives, alpha).apply([predicate]))))
    return d.define(name, body)


struct _DagModelTerms(Copyable, Movable):
    """The carrier, the native types, the constructors and `rep`, and the model's conditional at the carrier."""

    var natives: _DagNatives
    var scalar: DagType
    var nat: DagType
    var real: DagType
    var complex: DagType
    var fin: DagExpr
    var dir: DagExpr
    var cinf: DagExpr
    var indet: DagExpr
    var rep: DagExpr
    var ite: DagExpr
    """`scalar.model.ite` at the carrier."""
    var ite_definition: DagDefinition

    def __init__(out self, d: _DagSession, model: _DagModelCarrier, natives: _DagNatives,
                 ite: DagDefinition) raises LibError:
        """The terms over a carrier, with the model's conditional `ite` (`scalar.model.ite`)."""
        self.natives = natives.copy()
        self.scalar = model.subset.kind()
        self.nat = natives.type(d, "Nat.nat")
        self.real = natives.type(d, "Real.real")
        self.complex = natives.type(d, "Complex.complex")
        self.fin = model.fin.symbol()
        self.dir = model.dir.symbol()
        self.cinf = model.cinf.symbol()
        self.indet = model.indet.symbol()
        self.rep = model.subset.representation()
        self.ite = ite.symbol([self.scalar])
        self.ite_definition = ite

    def native(self, d: _DagSession, name: String, types: List[DagType] = List[DagType](),
               args: List[DagExpr] = List[DagExpr]()) raises LibError -> DagExpr:
        return self.natives.constant(d, name, types, args)

    def zero(self, d: _DagSession, kind: DagType) raises LibError -> DagExpr:
        return self.native(d, "Groups.zero_class.zero", [kind])

    def one(self, d: _DagSession, kind: DagType) raises LibError -> DagExpr:
        return self.native(d, "Groups.one_class.one", [kind])

    def choose(self, condition: DagExpr, yes: DagExpr, no: DagExpr) raises LibError -> DagExpr:
        """`ite condition yes no` at the carrier."""
        return self.ite.apply([condition, yes, no])

    def choose_complex(self, condition: DagExpr, yes: DagExpr, no: DagExpr) raises LibError -> DagExpr:
        """`ite condition yes no` at the complex numbers."""
        return self.ite_definition.symbol([self.complex]).apply([condition, yes, no])

    def tag(self, d: _DagSession, x: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Product_Type.prod.fst", [self.nat, self.complex], [self.rep.apply([x])])

    def value(self, d: _DagSession, x: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Product_Type.prod.snd", [self.nat, self.complex], [self.rep.apply([x])])

    def class_(self, d: _DagSession, x: DagExpr, tag: Int) raises LibError -> DagExpr:
        var n = self.zero(d, self.nat) if tag == 0 else self.one(d, self.nat)
        for _ in range(1, tag):
            n = self.native(d, "Nat.Suc", [], [n])
        return self.tag(d, x) == n

    def finite(self, z: DagExpr) raises LibError -> DagExpr:
        return self.fin.apply([z])

    def directed(self, z: DagExpr) raises LibError -> DagExpr:
        return self.dir.apply([z])

    def neg(self, d: _DagSession, z: DagExpr) raises LibError -> DagExpr:
        """`-z` of a complex `z` (the model negates only complex values)."""
        return self.native(d, "Groups.uminus_class.uminus", [self.complex], [z])

    def re(self, d: _DagSession, z: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Complex.complex.Re", [], [z])

    def im(self, d: _DagSession, z: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Complex.complex.Im", [], [z])

    def lt(self, d: _DagSession, a: DagExpr, b: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Orderings.ord_class.less", [self.real], [a, b])

    def phase(self, d: _DagSession, z: DagExpr) raises LibError -> DagExpr:
        var norm = self.native(d, "Real_Vector_Spaces.norm_class.norm", [self.complex], [z])
        var embedded = self.native(d, "Real_Vector_Spaces.of_real", [self.complex], [norm])
        return self.native(d, "Rings.divide_class.divide", [self.complex], [z, embedded])

    def growth(self, d: _DagSession, z: DagExpr) raises LibError -> DagExpr:
        """E-3/W-1a: the ray limit of exp(r*z), with a stationary ray indeterminate."""
        var zero = self.zero(d, self.real)
        var positive = self.choose(self.im(d, z) == zero, self.directed(self.one(d, self.complex)), self.cinf)
        return self.choose(self.lt(d, self.re(d, z), zero), self.finite(self.zero(d, self.complex)),
                           self.choose(self.lt(d, zero, self.re(d, z)), positive, self.indet))
