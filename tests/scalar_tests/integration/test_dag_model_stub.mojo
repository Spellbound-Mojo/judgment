"""Scalar's conservative model in a proof-DAG session without a library (P5.2, Scalar item X8): the default suite's
coverage of the model's modules, which `test_dag_model` runs over judgment_mathlib only when it is present (its
default directory or `JUDGMENT_MATHLIB`).

The session holds the core and the Isabelle profile, whose `classical.epsilon` and law `classical.choice` the model
reads. The library's types and constants are stand-ins of the same signatures, declared in the session without an
axiom: the types `stub.nat`, `stub.real`, `stub.complex` and the binary constructor `stub.prod`, and each constant a
definition `λx̄. ε z. True` at its result type, polymorphic where the library's is. H-1's inhabitation uses only
reflexivity and ∃-introduction, so nothing else of the library is needed.

1. **The carrier and the operations.** In one transaction: the choice operation checks, the carrier is built (the
   subset `scalar.model.Scalar`, its four constructors), the 71 operations follow with their roles (the choice
   operation `order[0]`, the carrier `order[1]`, then the operations), and the 35 X8.2 obligations build over the
   model's profile. After the commit each of H-1's names and some of H-2's are declared.
2. **All or nothing (G9).** A model built in a transaction that is discarded leaves none of its names.
3. **Every role, in order.** The 71 operations' names are the old `_model_definitions`' declaration order (its
   primitives, the conditional and coordinates, the domains, the roots, the elementary functions and the branch-cut
   predicates), and each operation's type is the type of the default profile's constant of that name (built in a
   session through X1–X4, itself compared with the old builder), the carrier for `scalar.Scalar`. Comparing names and
   statements with the old builder's model over judgment_mathlib is a separate follow-up (V6 only).
4. **The choice operation is checked.** With `constant classical.epsilon` recorded as a stand-in of its type that the
   law does not state, the model is refused with `NO_MATCH`.
5. **The model proofs take their roots by alias (X8.2).** Without a library there are no roots to prove from, so
   `_dag_admit_model_proofs` runs to its roots' check only: another number of roots is `SHAPE`, a missing alias
   `NO_MATCH`, and a root that is neither an imported statement nor a checked theorem (a stub axiom) `SHAPE`; a
   checked theorem of the session (a stub proved by the kernel) passes the roots' check. Each refusal discards the
   transaction it opened and leaves the caller's as it was: the model's names are declared, no
   `scalar.model.proved.*` is, and the caller's transaction then commits.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_shell import (
    Expr, LibErrorKind, Session, TypeExpr, arrow, lambda_,
)
from judgment_shell._ws_rows import _node_type
from scalar._handles import _cut_names, _elementary_names, _primitive_names
from scalar._dag_classical import _DagProfile, _Fresh, _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_model_carrier import _DagModelCarrier, _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_model_obligations import _model_targets
from scalar._dag_model_proofs import _dag_admit_model_proofs, _dag_model_roots
from scalar._dag_model_terms import _checked_choice
from scalar._dag_natives import _DagNatives
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from library.support.dag_identity import NewReader
from scalar_tests.support.judgment_mathlib_dag import isabelle_session


def _old_order() -> List[String]:
    # The old `_model_definitions`' declarations after the carrier, in order: the 17 primitives, then `nat0`,
    # `integer`, `ite`, `re`, `im` (its first loop), `conj`, `abs2` (its second), `pi`, `_domain_definitions`' six,
    # `_root_definitions`' two, and `_model_elementary_definitions`' functions and branch-cut predicates.
    var names = List[String]()
    for n in _primitive_names():
        names.append(String("scalar.", n))
    var middle: List[String] = ["nat0", "integer", "ite", "re", "im", "conj", "abs2", "pi", "natural", "rational",
                                "positive", "negative", "nonnegative", "ext", "sqrt", "surd"]
    for n in middle:
        names.append(String("scalar.", n))
    for n in _elementary_names():
        names.append(String("scalar.", n))
    for cut in _cut_names():
        names.append(String("scalar.offcut_", cut))
    return names^


def _type_text(d: Session, name: String, mut budget: Budget) raises -> String:
    # A constant's type in the strict form (support/dag_identity); the polymorphic conditional at a type variable.
    var c = d.import_symbol(name, [d.type_var("a")]) if name == "scalar.ite" else d.import_symbol(name)
    var reader = NewReader(List[String]())
    return reader.type_(d, _node_type(d._state[], c.node()), budget)


def _default_types(names: List[String]) raises -> List[String]:
    # The default profile's constants of these names, built in a session through X4 (as test_dag_x4_definitions).
    var budget = Budget(UInt64.MAX)
    var d = Session(work=1000000000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var p = _DagProofs(d, profile, "test.model.stub.definitions")
    _elementary_definitions_into(d, p, profile)
    var types = List[String]()
    for name in names:
        types.append(_type_text(d, name, budget))
    return types^


def _model_names() -> List[Tuple[String, String]]:
    # As test_dag_model's: H-1's declarations and some of H-2's, by kind and name.
    return [("theorem", "scalar.model.inhabited"), ("type", "scalar.model.Scalar"), ("constant", "scalar.model.Fin"),
            ("constant", "scalar.model.Dir"),
            ("constant", "scalar.model.ComplexInfinity"), ("constant", "scalar.model.Indeterminate"),
            ("constant", "scalar.model.ite"), ("constant", "scalar.zero"), ("constant", "scalar.pow"),
            ("constant", "scalar.nat0"), ("constant", "scalar.pi"), ("constant", "scalar.surd"),
            ("constant", "scalar.offcut_arccsch")]


def _lookup(d: Session, kind: String, name: String) -> String:
    # How the session's public lookup answers (they roll back on failure): empty when it finds the name, else the
    # refusal's kind and message.
    try:
        if kind == "type":
            _ = d.import_type(name)
        elif kind == "theorem":
            _ = d.fact(name)
        elif name == "scalar.model.ite":
            # The polymorphic conditional, at the carrier.
            _ = d.import_symbol(name, [d.import_type("scalar.model.Scalar")])
        else:
            _ = d.import_symbol(name)
        return String()
    except e:
        return String(e)


def _declared(d: Session, kind: String, name: String) -> Bool:
    # Found: `scalar.model.ite` at the carrier, every other name as it is.
    return _lookup(d, kind, name).byte_length() == 0


def _undeclared(d: Session, kind: String, name: String) -> Bool:
    return _lookup(d, kind, name).startswith("NO_MATCH")


def _arbitrary(d: Session, mut v: _Fresh, params: List[TypeExpr], result: TypeExpr) raises -> Expr:
    # `λx̄. ε z. True`: a closed term of type `params → result`, with no property.
    var z = v(d, "z", result)
    var body = d.import_symbol("classical.epsilon", [result]).apply([lambda_(z, d.true_())])
    var xs = List[Expr]()
    for t in params:
        xs.append(v(d, "x", t))
    for i in range(len(xs) - 1, -1, -1):
        body = lambda_(xs[i], body)
    return body^


def _stub(d: Session, mut v: _Fresh, mut natives: _DagNatives, key: String, params: List[TypeExpr],
          result: TypeExpr) raises:
    var name = String("stub.", key)
    _ = d.define(name, _arbitrary(d, v, params, result))
    natives.add("constant", key, name)


def _stub_natives(d: Session) raises -> _DagNatives:
    # The library's entities H-1 and H-2 read, as stand-ins of their Isabelle signatures, and the profile's choice.
    var natives = _DagNatives()
    var v = _Fresh("stub.v")
    var nat = d.declare_type("stub.nat")
    var real = d.declare_type("stub.real")
    var complex = d.declare_type("stub.complex")
    var prod = d.type_constructor("stub.prod", 2)
    natives.add("type", "Nat.nat", "stub.nat")
    natives.add("type", "Real.real", "stub.real")
    natives.add("type", "Complex.complex", "stub.complex")
    natives.add("type", "Product_Type.prod", "stub.prod")
    var a = d.type_var("a")
    var b = d.type_var("b")
    var prop = d.prop_type()
    var pair = prod.apply([a, b])
    _stub(d, v, natives, "Groups.zero_class.zero", [], a)
    _stub(d, v, natives, "Groups.one_class.one", [], a)
    _stub(d, v, natives, "Nat.Suc", [nat], nat)
    _stub(d, v, natives, "Real_Vector_Spaces.norm_class.norm", [a], real)
    _stub(d, v, natives, "Product_Type.Pair", [a, b], pair)
    _stub(d, v, natives, "Product_Type.prod.fst", [pair], a)
    _stub(d, v, natives, "Product_Type.prod.snd", [pair], b)
    _stub(d, v, natives, "Complex.complex.Re", [complex], real)
    _stub(d, v, natives, "Complex.complex.Im", [complex], real)
    _stub(d, v, natives, "Complex.imaginary_unit", [], complex)
    _stub(d, v, natives, "Orderings.ord_class.less", [a, a], prop)
    _stub(d, v, natives, "Real_Vector_Spaces.of_real", [real], a)
    _stub(d, v, natives, "Rings.divide_class.divide", [a, a], a)
    _stub(d, v, natives, "Groups.uminus_class.uminus", [a], a)
    _stub(d, v, natives, "Groups.plus_class.plus", [a, a], a)
    _stub(d, v, natives, "Groups.times_class.times", [a, a], a)
    _stub(d, v, natives, "Fields.inverse_class.inverse", [a], a)
    _stub(d, v, natives, "Transcendental.powr", [a, a], a)
    _stub(d, v, natives, "Transcendental.ln_class.ln", [a], a)
    _stub(d, v, natives, "Transcendental.exp", [a], a)
    _stub(d, v, natives, "Transcendental.pi", [], real)
    natives.add("constant", "classical.epsilon", "classical.epsilon")
    return natives^


def _model(d: Session, natives: _DagNatives) raises -> _DagProfile:
    var budget = Budget(UInt64.MAX)
    _checked_choice(d, natives)
    var model = _carrier(d, natives, budget)
    assert_equal(model.subset.constructor().name(), "scalar.model.Scalar", "the carrier's type")
    _ = model.subset.abstraction()
    _ = model.subset.representation()
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    return profile^


def carrier() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var d = isabelle_session(bank, w, 100000000)
    var stubs = d.transaction()
    var natives = _stub_natives(d)
    _ = stubs.commit()
    var tx = d.transaction()
    var profile = _model(d, natives)
    assert_equal(len(profile.order), 73, "the choice operation, the carrier and 71 operations")
    assert_equal(profile.order[0], "classical.epsilon", "the choice operation's role")
    assert_equal(profile.order[1], "scalar.model.Scalar", "the carrier's role")
    var expected = _old_order()
    assert_equal(len(expected), 71, "the old order's operations")
    var budget = Budget(UInt64.MAX)
    var reference = _default_types(expected)
    for i in range(71):
        var name = profile.order[i + 2]
        assert_equal(name, expected[i], String("operation ", i, " in the old order"))
        var text = _type_text(d, name, budget).replace("scalar.model.Scalar", "scalar.Scalar")
        assert_equal(text, reference[i], String(name, "'s type is the profile's"))
    var targets = _model_targets(d, profile)
    assert_equal(len(targets), 35, "the X8.2 obligations")
    _ = tx.commit()
    for entry in _model_names():
        assert_true(_declared(d, entry[0], entry[1]), String(entry[1], " is declared: ", _lookup(d, entry[0],
                                                                                                    entry[1])))
    print("dag model stub: the carrier, its constructors, the 71 operations and the 35 obligations build")


def abandoned() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var d = isabelle_session(bank, w, 100000000)
    var stubs = d.transaction()
    var natives = _stub_natives(d)
    _ = stubs.commit()
    var tx = d.transaction()
    _ = _model(d, natives)
    tx.discard()
    for entry in _model_names():
        assert_true(_undeclared(d, entry[0], entry[1]),
                    String(entry[1], " is not declared after the discard: ", _lookup(d, entry[0], entry[1])))
    print("dag model stub: a discarded model leaves no names (G9)")


def wrong_choice() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var d = isabelle_session(bank, w, 100000000)
    var stubs = d.transaction()
    var natives = _stub_natives(d)
    # A stand-in of the choice operation's type, `λP. ε z. True`, of which `classical.choice` states nothing.
    var v = _Fresh("stub.w")
    var a = d.type_var("a")
    _ = d.define("stub.epsilon", _arbitrary(d, v, [arrow(a, d.prop_type())], a))
    natives.add("constant", "classical.epsilon", "stub.epsilon")
    _ = stubs.commit()
    var kind = Optional[LibErrorKind]()
    try:
        _checked_choice(d, natives)
    except e:
        kind = e.kind
    assert_true(Bool(kind) and kind.value() == LibErrorKind.NO_MATCH, "another operation of the type is refused")
    print("dag model stub: a choice operation the law does not state is refused (NO_MATCH)")


def _refusal(d: Session, model: _DagModelCarrier, profile: _DagProfile, roots: Dict[String, String]) raises -> Int:
    # The refusal's kind code of the model proofs (-1 when they are not refused), with the caller's transaction as it
    # was after it: the model declared, no proof.
    var budget = Budget(UInt64.MAX)
    var kind = -1
    try:
        _ = _dag_admit_model_proofs(d, model, profile, roots, budget)
    except e:
        kind = Int(e.kind.code)
    assert_true(_declared(d, "constant", "scalar.zero"), "the caller's model is kept")
    assert_true(_undeclared(d, "theorem", "scalar.model.proved.G1"), "no proof is declared")
    return kind


def admission_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var d = isabelle_session(bank, w, 100000000)
    var stubs = d.transaction()
    var natives = _stub_natives(d)
    # A statement of the session's own, not imported and not proved: what a root must not be; and a theorem the kernel
    # checked, which a root may be.
    _ = d.axiom("stub.root", d.true_())
    _ = d.prove_step("stub.checked", d.truth(d.base()))
    _ = stubs.commit()
    # The obligations' aliases: the eight axioms, the coordinates and pi, and the 24 elementary functions.
    var aliases: List[String] = ["scalar_x82_G1", "scalar_x82_G2", "scalar_x82_G3", "scalar_x82_G4", "scalar_x82_G5",
                                 "scalar_x82_G6a", "scalar_x82_G7", "scalar_x82_G6b", "scalar_x82_re_choice",
                                 "scalar_x82_im_choice", "scalar_x82_pi_choice"]
    for name in _elementary_names():
        aliases.append(String("scalar_x82_", name, "_choice"))
    var tx = d.transaction()
    var budget = Budget(UInt64.MAX)
    _checked_choice(d, natives)
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    var shape = Int(LibErrorKind.SHAPE.code)
    assert_equal(_refusal(d, model, profile, Dict[String, String]()), shape, "another number of roots is SHAPE")
    var renamed = Dict[String, String]()
    for i in range(len(aliases)):
        renamed[String("other_", i) if i == 0 else aliases[i]] = "stub.root"
    var no_match = Int(LibErrorKind.NO_MATCH.code)
    assert_equal(_refusal(d, model, profile, renamed), no_match, "a missing alias is NO_MATCH")
    var own = Dict[String, String]()
    for alias in aliases:
        own[alias] = "stub.root"
    assert_equal(_refusal(d, model, profile, own), shape, "a root that is an axiom of the session is SHAPE")
    var checked = Dict[String, String]()
    for alias in aliases:
        checked[alias] = "stub.checked"
    var targets = _model_targets(d, profile)
    assert_equal(len(_dag_model_roots(d, targets, checked)), len(targets), "a checked theorem is a root")
    var refused = String()
    try:
        _ = _dag_model_roots(d, targets, own)
    except e:
        refused = String(e)
    assert_true(refused.startswith("SHAPE: ") and "neither an imported statement nor a checked theorem" in refused,
                String("the axiom root's refusal: ", refused))
    # The nested transactions were closed: the caller's commits.
    _ = tx.commit()
    assert_true(_declared(d, "theorem", "scalar.model.inhabited"), "the caller's transaction commits after refusals")
    print("dag model stub: the model proofs refuse wrong roots and leave the caller's transaction as it was (G9)")


def main() raises:
    carrier()
    abandoned()
    wrong_choice()
    admission_refusals()
