"""Carrier-instance provenance for Scalar's class witnesses, including sealed theorem dependencies."""
from std.testing import assert_equal, assert_false, assert_true

from judgment_shell import LibErrorKind
from judgment_shell._ws_handles import Step, TypeConstructor
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def _error(step: Step, constructor: TypeConstructor) -> Int:
    try:
        _ = step.depends_on_instance_of(constructor)
        return -1
    except e:
        return Int(e.kind.code)


def run() raises:
    """Exercise the checked evidence through citations and after reopening a snapshot."""
    var core = _core()
    var source = Session.open(core)
    var carrier = source.type_constructor("Model", 0)
    var cb = source.class_("C")
    _ = cb.type_var("alpha")
    var c = cb.finish(source.true_())
    var t = carrier()
    source.instance(t, c, source.axiom("model_witness", c.membership(t)))
    var proof = source.of_class(t, c)
    assert_true(proof.depends_on_instance_of(carrier))
    var named = source.prove_step("model_membership", proof)
    var later = source.type_constructor("Later", 0)
    var u = later()
    source.instance(u, c, source.axiom("later_witness", c.membership(u)))
    var unrelated = source.of_class(u, c)
    assert_true(unrelated.depends_on_instance_of(later))
    assert_false(unrelated.depends_on_instance_of(carrier))
    var citation = source.cite(named)
    var witnessed = source.prove_step("model_citation", citation)
    var expected_axioms: List[String] = ["model_witness"]
    assert_equal(witnessed.axioms(), expected_axioms)
    assert_true(citation.depends_on_instance_of(carrier))
    var derived = source.type_constructor("Derived", 0)
    var derived_type = derived()
    var direct = source.cite(source.axiom("derived_witness", c.membership(derived_type)))
    var via_model = source.and_left(source.and_intro(direct, citation))
    source.instance(derived_type, c, source.prove_step("derived_via_model", via_model))
    var derived_step = source.of_class(derived_type, c)
    assert_true(derived_step.depends_on_instance_of(derived))
    assert_true(derived_step.depends_on_instance_of(carrier), "the instance's own witness cites the model")
    assert_false(derived_step.depends_on_instance_of(later))
    var base = source.seal()
    var session = Session.open(base)
    var model = session.import_constructor("Model")
    var other = session.import_constructor("Later")
    var imported = session.import_fact("model_citation")
    var restored = session.cite(imported)
    assert_equal(imported.axioms(), expected_axioms)
    assert_equal(restored.axioms(), expected_axioms)
    assert_true(restored.depends_on_instance_of(model))
    assert_false(restored.depends_on_instance_of(other))
    var foreign = Session.open(base)
    assert_equal(_error(restored, foreign.import_constructor("Model")), Int(LibErrorKind.WRONG_KERNEL.code))
    var tx = session.transaction()
    var gone = session.type_constructor("Temporary", 0)
    var temporary = session.symbol("temporary", gone())
    var gone_proof = session.eq_refl(session.base(), temporary)
    tx.discard()
    assert_equal(_error(restored, gone), Int(LibErrorKind.KERNEL.code))
    assert_equal(_error(gone_proof, model), Int(LibErrorKind.KERNEL.code))
    session.spend(session.work_remaining())
    assert_equal(_error(restored, model), Int(LibErrorKind.LIMIT.code))
    session.add_work(10000)
    assert_true(restored.depends_on_instance_of(model))
    print("PASS checked instance dependencies through named and sealed proofs")


def main() raises:
    run()
