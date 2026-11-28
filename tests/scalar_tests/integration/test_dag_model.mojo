"""Scalar's conservative model over judgment_mathlib in a proof-DAG session (P5.2, Scalar item X8).

1. **The carrier (H-1) and the operations (H-2).** Over the 35 `scalar_x82_*` roots of a
   proof-DAG library (format 2.2) of judgment_mathlib, imported statement-only, the carrier is built in one
   transaction: `scalar.model.inhabited` states `∃p. predicate(p)` for the
   subset's predicate, `scalar.model.Scalar` is the subset with
   `scalar.model.abs` and `scalar.model.rep`, and `Fin`, `Dir`,
   `ComplexInfinity` and `Indeterminate` are its constructors. The 71
   operations follow, in the old flow's order, each recorded in the model's
   profile; with the model's own conditional `scalar.model.ite`, each is a
   declaration of the session afterwards, by name. The 35 X8.2 obligations
   build over the model's profile, each named for a `scalar_x82_*` root the library proves.
2. **The model proofs (X8.2).** In the same transaction, each obligation is proved from its root
   (`_dag_admit_model_proofs`, given each root's library name by its alias): the root at the carrier, its `HOL.type`
   premise proved from the class predicate's definition, transported through the library helpers' transparent
   aliases, converted to the type definition's laws implying the target, and discharged by those laws. Each
   `scalar.model.proved.<target>` states the default profile's statement of its axiom or definition, built in a
   session of its own (`model_shapes`: the model's names read as the profile's, `+` and `·` as ACU spines), assumes
   no `scalar.*` axiom and rests on its imported root; after the commit it is a declaration of the session.
3. **All or nothing (G9).** A carrier and its proofs made in a transaction that is abandoned leave none of their
   names: no H-1 name and no `scalar.model.transparent.*`, `scalar.model.transport.*` or `scalar.model.proved.*`
   declaration.
Both steps run over judgment_mathlib's pinned version-6 conversion (`open_judgment_mathlib` at `judgment_mathlib_path`:
`JUDGMENT_MATHLIB`, else the default directory), its `scalar_x82_*` roots listed by `scalar_roots`, all checks
included. Without the library the test says it is skipped.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true

from scalar_tests.support.judgment_mathlib import (
    JudgmentMathlib, judgment_mathlib_path, judgment_mathlib_version, open_judgment_mathlib, root_name, scalar_roots,
)
from judgment_shell import Session, declarations
from judgment_store import Library
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_model_obligations import _model_targets
from scalar._dag_model_proofs import _dag_admit_model_proofs
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from termbank import Budget
from scalar_tests.support.dag_model_cases import model_natives
from scalar_tests.support.model_shapes import ModelNumerals, model_shape


def _open(path: String) raises -> JudgmentMathlib:
    # The pinned version's 35 `scalar_x82_*` roots, imported statement-only.
    var budget = Budget(UInt64.MAX)
    var names = scalar_roots(Library.open(path, Optional(judgment_mathlib_version())), budget)
    assert_equal(len(names), 35, "the scalar_x82_* roots")
    return open_judgment_mathlib(path, names, budget)


def _model_names() -> List[Tuple[String, String]]:
    # H-1's declarations, by kind (`type`, `constant` or `theorem`) and name. The subset's abstraction and
    # representation are a type definition's parts, which no lookup takes by name (as the old `import_symbol`):
    # the test reads them through the subset before the commit. Of these constants only `scalar.model.ite` is
    # polymorphic.
    return [("theorem", "scalar.model.inhabited"), ("type", "scalar.model.Scalar"), ("constant", "scalar.model.Fin"),
            ("constant", "scalar.model.Dir"),
            ("constant", "scalar.model.ComplexInfinity"), ("constant", "scalar.model.Indeterminate"),
            ("constant", "scalar.model.ite"), ("constant", "scalar.zero"), ("constant", "scalar.pow"),
            ("constant", "scalar.nat0"), ("constant", "scalar.pi"), ("constant", "scalar.surd"),
            ("constant", "scalar.offcut_arccsch")]


def _lookup(m: JudgmentMathlib, kind: String, name: String) -> String:
    # How the session's public lookup answers for a name (they roll back on failure): empty when it finds it, else
    # the refusal's kind and message.
    try:
        if kind == "type":
            _ = m.session.import_type(name)
        elif kind == "theorem":
            _ = m.session.fact(name)
        elif name == "scalar.model.ite":
            # The polymorphic conditional, at the carrier.
            _ = m.session.import_symbol(name, [m.session.import_type("scalar.model.Scalar")])
        else:
            _ = m.session.import_symbol(name)
        return String()
    except e:
        return String(e)


def _declared(m: JudgmentMathlib, kind: String, name: String) -> Bool:
    # Found: `scalar.model.ite` at the carrier, every other name as it is.
    return _lookup(m, kind, name).byte_length() == 0


def _roots(m: JudgmentMathlib, profile: _DagProfile) raises -> Dict[String, String]:
    # Each obligation's root, by its alias, as judgment_mathlib names it in the session (L-3b).
    var roots = Dict[String, String]()
    for target in _model_targets(m.session, profile):
        var alias = String("scalar_x82_", target[0])
        var name = root_name(alias)
        assert_true(name in m.roots, String("the library proves ", target[0], " as ", name))
        roots[alias] = name
    return roots^


def _role(target: String) -> String:
    # The default profile's role of an obligation: an axiom's own name, or a definition's (`<role>_choice`).
    if target.endswith("_choice"):
        return String(target[byte=: target.byte_length() - 7])
    return target


def _default_statements(targets: List[String]) raises -> Tuple[List[String], ModelNumerals]:
    # The default profile's axioms and definitions' equations for the obligations, built in a session of its own
    # through X4 (as test_dag_model_stub's `_default_types`), read by `model_shape`.
    var budget = Budget(UInt64.MAX)
    var d = Session(work=1000000000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var p = _DagProofs(d, profile, "test.model.default")
    _elementary_definitions_into(d, p, profile)
    var numerals = ModelNumerals(d, budget)
    var texts = List[String]()
    var shapes = Dict[UInt32, String]()
    for target in targets:
        var role = _role(target)
        var at = profile.roles.get(role)
        assert_true(Bool(at), String("the default profile has the role ", role))
        var fact = profile.entries[at.value()].fact.copy()
        assert_true(Bool(fact), String(role, " is an axiom or a definition's equation"))
        texts.append(model_shape(d, fact.value().statement_node(), numerals, shapes, budget))
    return (texts^, numerals^)


def _first_difference(a: String, b: String) -> String:
    # Where two texts first differ, with some context, for a failure's message.
    var n = min(a.byte_length(), b.byte_length())
    var i = 0
    while i < n and a.as_bytes()[i] == b.as_bytes()[i]:
        i += 1
    var start = max(0, i - 80)
    return String("at byte ", i, ": model …", a[byte=start: min(a.byte_length(), i + 120)], "… default …",
                  b[byte=start: min(b.byte_length(), i + 120)], "…")


def carrier(path: String) raises:
    var m = _open(path)
    var natives = model_natives(m)
    var budget = Budget(UInt64.MAX)
    var tx = m.session.transaction()
    var model = _carrier(m.session, natives, budget)
    assert_equal(model.subset.constructor().name(), "scalar.model.Scalar", "the carrier's type")
    _ = model.subset.abstraction()
    _ = model.subset.representation()
    var profile = _DagProfile()
    _model_definitions_into(m.session, natives, model, profile)
    # The roles: the choice operation (order[0]), the carrier (order[1]), then the 71 operations in declaration
    # order.
    assert_equal(len(profile.order), 73, "the carrier, epsilon and 71 operations")
    assert_equal(profile.order[2], "scalar.zero", "the first operation")
    assert_equal(profile.order[72], "scalar.offcut_arccsch", "the last operation")
    # The 35 obligations, each proved from the root the library proves for it (X8.2).
    var roots = _roots(m, profile)
    assert_equal(len(roots), 35, "the X8.2 obligations' roots")
    var proved = _dag_admit_model_proofs(m.session, model, profile, roots, budget)
    assert_equal(len(proved), 35, "one proof per obligation")
    var names = List[String]()
    for entry in proved:
        names.append(entry[0])
    # Each states the default profile's axiom or definition, built apart; assumes no axiom of the profile's; and rests
    # on its root.
    var reference = _default_statements(names)
    var expected = reference[0].copy()
    var shapes = Dict[UInt32, String]()
    for i in range(len(proved)):
        var name = proved[i][0]
        var fact = proved[i][1]
        var text = model_shape(m.session, fact.statement_node(), reference[1], shapes, budget)
        if text != expected[i]:
            print("scalar.model.proved.", name, ": ", _first_difference(text, expected[i]))
        assert_equal(text, expected[i], String("scalar.model.proved.", name, " states the default profile's ",
                                               _role(name)))
        for axiom in fact.axioms():
            assert_true(not axiom.startswith("scalar."), String("scalar.model.proved.", name, " assumes ", axiom))
        var root_name = roots[String("scalar_x82_", name)]
        var root = m.root(root_name).declaration()
        var rests = False
        for dependency in fact.dependencies():
            rests = rests or dependency.declaration == root
        assert_true(rests, String("scalar.model.proved.", name, " rests on its root"))
    _ = tx.commit()
    for name in names:
        assert_true(_declared(m, "theorem", String("scalar.model.proved.", name)),
                    String("scalar.model.proved.", name, " is declared"))
    for entry in _model_names():
        assert_equal(_lookup(m, entry[0], entry[1]), String(), String(entry[1], " is declared"))
    print("dag model: H-1's carrier, its inhabitation, its four constructors and H-2's 71 operations are declared")
    print("dag model: the 35 X8.2 obligations are proved from their roots and state the default profile's statements")


def _proof_declarations(m: JudgmentMathlib) raises -> Int:
    # The proofs' declarations: `scalar.model.proved.*` counted, and a refusal if any is missing while an alias or
    # transport equation is present (or the reverse), so that 0 means none of the three kinds.
    var budget = Budget(UInt64.MAX)
    var proved = 0
    var other = 0
    for entry in declarations(m.session, budget):
        if entry.name.startswith("scalar.model.proved."):
            proved += 1
        elif entry.name.startswith("scalar.model.transparent.") or entry.name.startswith("scalar.model.transport."):
            other += 1
    assert_true((proved == 0) == (other == 0), String(proved, " proofs and ", other, " aliases and equations"))
    return proved


def abandoned(path: String) raises:
    var m = _open(path)
    var natives = model_natives(m)
    var budget = Budget(UInt64.MAX)
    var tx = m.session.transaction()
    var model = _carrier(m.session, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(m.session, natives, model, profile)
    _ = _dag_admit_model_proofs(m.session, model, profile, _roots(m, profile), budget)
    assert_equal(_proof_declarations(m), 35, "the proofs' declarations before the discard (35 proved, and more)")
    tx.discard()
    for entry in _model_names():
        var refusal = _lookup(m, entry[0], entry[1])
        assert_true(refusal.startswith("NO_MATCH"), String(entry[1], " after the discard: ", refusal))
    assert_equal(_proof_declarations(m), 0, "no alias, transport equation or proof after the discard")
    print("dag model: an abandoned model and its proofs leave no names (G9)")


def main() raises:
    var path = judgment_mathlib_path()
    if not path:
        print("dag model: no library at JUDGMENT_MATHLIB or the default directory; the model's steps are skipped (the "
              + "committed library is format 1, which a session cannot open)")
        return
    carrier(path.value())
    abandoned(path.value())
