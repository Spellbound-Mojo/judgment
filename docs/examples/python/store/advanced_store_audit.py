"""Publish a sealed snapshot, replace a theorem, query dependents, and audit provenance and claims."""

from pathlib import Path
from tempfile import TemporaryDirectory

from judgment import Budget, Library, Session


def main():
    budget = Budget(20_000_000)
    with TemporaryDirectory() as directory:
        path = str(Path(directory) / "audit_lib")
        lib = Library.create(path, "none")

        # 1. Publish a sealed session snapshot atomically, then add a dependent theorem in a new version.
        s = Session.open(lib.profile_snapshot(budget))
        t1 = s.theorem("basics.truth_refl", s.true_() == s.true_())
        t1.rfl()
        t1.finish()
        snap_change = lib.change()
        snap_change.add_snapshot(s.seal(), "", budget)
        snap_change.publish()

        v1 = Library.open(path)
        s2 = Session.open(v1.snapshot(budget, workers=1))
        base_fact = s2.import_fact("basics.truth_refl")
        eq_true = s2.true_() == s2.true_()
        t2 = s2.theorem("derived.truth_pair", eq_true & eq_true)
        cited = t2.use(base_fact)
        t2.exact(t2.conjoin(cited, cited))
        ext = v1.change()
        ext.add(s2.export(t2.finish(), "derived.truth_pair"))
        ext.publish()

        current = Library.open(path)
        info = current.find("basics.truth_refl")
        assert info is not None
        assert current.find(f"judgment.stmt.{info.sid}") is not None
        cats = current.categories()
        assert "basics" in cats and "derived" in cats
        deps = current.dependents("basics.truth_refl")
        assert len(deps) == 1
        print("Library categories:", len(cats), "| dependents of basics.truth_refl:", len(deps))

        # 2. Replace a theorem's proof in place and recheck the updated library version.
        updater = Session.open(current.snapshot(budget, workers=1))
        alt_base = updater.import_fact("basics.truth_refl")
        alt_eq = updater.true_() == updater.true_()
        alt = updater.theorem("alt_pair", alt_eq & alt_eq)
        alt_cited = alt.use(alt_base)
        alt.exact(alt.conjoin(alt_cited, alt_cited))
        rep = current.change()
        rep.replace("derived.truth_pair", updater.export(alt.finish(), "derived.truth_pair"))
        rep.publish()
        reopened = Library.open(path)
        assert reopened.recheck(budget, workers=1).rows > 0
        print("Replaced derived.truth_pair and rechecked library: ok")

        # 3. Audit dependencies, trusted class layer, instance reliance, and external claims.
        audit = Session.open(reopened.snapshot(budget, workers=1))
        recovered = audit.import_fact("derived.truth_pair")
        assert not recovered.trusted_class_layer()
        assert len(recovered.axioms()) == 0
        assert len(recovered.dependencies()) >= 1

        T = audit.declare_type("T")
        list_ = audit.type_constructor("list", 1)
        cb = audit.class_("tag")
        cb.type_var("a")
        tag = cb.finish(audit.true_())
        lw = audit.theorem("list_tag")
        a = lw.type_var("a")
        lw.goal(tag.membership(list_(a)))
        gs = lw.apply(tag.intro())
        gs[0].exact(gs[0].truth())
        audit.instance(list_, [[]], tag, lw.finish())
        member_step = audit.of_class(list_(T), tag)
        assert member_step.depends_on_instance_of(list_)

        P = audit.prop("P")
        frame = audit.assume(audit.base(), P, "claimed_p")
        audit.register_claim(frame, P, "P?", "external_solver", "2.0")
        hyp_step = audit.hypothesis(frame)
        assert len(hyp_step.claims()) == 1
        print("Instance dependency tracked:", member_step.depends_on_instance_of(list_), "| attached claims:", len(hyp_step.claims()))


if __name__ == "__main__":
    main()
