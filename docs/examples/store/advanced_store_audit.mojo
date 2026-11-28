"""Publish a sealed snapshot, replace a theorem, query dependents, and audit provenance and claims."""

from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true
from judgment import Session
from judgment_store import Library
from termbank import Budget


def main() raises:
    var budget = Budget(20_000_000)
    var path = String(mkdtemp(), "/audit_lib")
    var lib = Library.create(path, "none")

    # 1. Publish a sealed session snapshot atomically, then add a dependent theorem in a new version.
    var s = Session.open(lib.profile_snapshot(budget))
    var t1 = s.theorem("basics.truth_refl", s.true_() == s.true_())
    t1.rfl()
    _ = t1.finish()
    var snap_change = lib.change()
    snap_change.add_snapshot(s.seal(), "", budget)
    _ = snap_change.publish()

    var v1 = Library.open(path)
    var s2 = Session.open(v1.snapshot(budget, workers=1))
    var base_fact = s2.import_fact("basics.truth_refl")
    var eq_true = s2.true_() == s2.true_()
    var t2 = s2.theorem("derived.truth_pair", eq_true & eq_true)
    var cited = t2.use(base_fact)
    t2.exact(t2.conjoin(cited, cited))
    var ext = v1.change()
    ext.add(s2.export(t2.finish(), "derived.truth_pair"))
    _ = ext.publish()

    var current = Library.open(path)
    var info = current.find("basics.truth_refl").value().copy()
    assert_true(Bool(current.find(String("judgment.stmt.", info.sid))))
    var cats = current.categories()
    assert_true("basics" in cats and "derived" in cats)
    var deps = current.dependents("basics.truth_refl")
    assert_equal(len(deps), 1)
    print("Library categories:", len(cats), "| dependents of basics.truth_refl:", len(deps))

    # 2. Replace a theorem's proof in place and recheck the updated library version.
    var updater = Session.open(current.snapshot(budget, workers=1))
    var alt_base = updater.import_fact("basics.truth_refl")
    var alt_eq = updater.true_() == updater.true_()
    var alt = updater.theorem("alt_pair", alt_eq & alt_eq)
    var alt_cited = alt.use(alt_base)
    alt.exact(alt.conjoin(alt_cited, alt_cited))
    var rep = current.change()
    rep.replace("derived.truth_pair", updater.export(alt.finish(), "derived.truth_pair"))
    _ = rep.publish()
    var reopened = Library.open(path)
    assert_true(reopened.recheck(budget, workers=1).rows > 0)
    print("Replaced derived.truth_pair and rechecked library: ok")

    # 3. Audit dependencies, trusted class layer, instance reliance, and external claims.
    var audit = Session.open(reopened.snapshot(budget, workers=1))
    var recovered = audit.import_fact("derived.truth_pair")
    assert_false(recovered.trusted_class_layer())
    assert_equal(len(recovered.axioms()), 0)
    assert_true(len(recovered.dependencies()) >= 1)

    var T = audit.declare_type("T")
    var list_ = audit.type_constructor("list", 1)
    var cb = audit.class_("tag")
    _ = cb.type_var("a")
    var tag = cb.finish(audit.true_())
    var lw = audit.theorem("list_tag")
    var a = lw.type_var("a")
    lw.goal(tag.membership(list_(a)))
    var gs = lw.apply(tag.intro())
    gs[0].exact(gs[0].truth())
    audit.instance(list_, [[]], tag, lw.finish())
    var member_step = audit.of_class(list_(T), tag)
    assert_true(member_step.depends_on_instance_of(list_))

    var P = audit.prop("P")
    var frame = audit.assume(audit.base(), P, "claimed_p")
    audit.register_claim(frame, P, "P?", "external_solver", "2.0")
    var hyp_step = audit.hypothesis(frame)
    assert_equal(len(hyp_step.claims()), 1)
    print("Instance dependency tracked:", member_step.depends_on_instance_of(list_), "| attached claims:", len(hyp_step.claims()))
