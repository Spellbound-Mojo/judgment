"""ST4.2 proof images use closed target facts and the independently translated statement."""
from std.testing import assert_equal, assert_true
from apn_mojo import Integer
from termbank import Budget
from judgment_core import LiteralImpl, LiteralValue
from judgment_shell import Fact, LibErrorKind, Session, arrow, implies, lambda_
from store.judgment_store.dag_interpret_fixture import _Int, _class, _core, _literal_bindings, _literal_laws
from judgment_store import reuse
from judgment_store._dag_interpret_proofs import _DagProofImage, _checked_proof_images


def _register_acu(d: Session, name: String, unit: String) raises:
    _ = d.acu_operator(d.import_symbol(name), d.import_symbol(unit), d.fact(name + ".assoc"),
                       d.fact(name + ".comm"), d.fact(name + ".unit"))


def test_conversion_registrations() raises:
    var setup = _Int(Session.open(_core(), work=10000000))
    _ = setup.literal_laws()
    _ = setup.acu_laws(setup.add, setup.zero, "add")
    _ = setup.acu_laws(setup.mul, setup.one, "mul")
    var base = setup.d.seal()
    var src = Session.open(base, work=10000000)
    var dst = Session.open(base, work=10000000)
    _register_acu(src, "add", "zero")
    _register_acu(src, "mul", "one")
    var kind = src.literal_kind("source.integer", LiteralImpl.EXACT_INTEGER, src.import_type("int"), None,
                                _literal_bindings(src), _literal_laws(src))
    var two = src.literal(kind, LiteralValue(Integer(2)))
    var theorem = src.prove_step("origin", src.refl(two))
    var work = Budget(1000000)
    _register_acu(dst, "mul", "one")
    for stage in range(2):
        var refused = False
        try:
            _ = reuse(src, dst, base, theorem, "translated", [], [], work)
        except e:
            var wanted = String("ACU") if stage == 0 else String("literal")
            refused = e.kind == LibErrorKind.NO_MATCH and wanted in e.message
        assert_true(refused, "another registered operator or carrier cannot justify a missing conversion")
        if stage == 0:
            _register_acu(dst, "add", "zero")
    var other = dst.literal_kind("target.integer", LiteralImpl.EXACT_INTEGER, dst.import_type("int"), None,
                                 _literal_bindings(dst), _literal_laws(dst))
    var expected = dst.literal(other, LiteralValue(Integer(2)))
    var translated = reuse(src, dst, base, theorem, "translated", [], [], work)
    assert_equal(translated.statement_node(), dst.refl(expected).statement().node())


def test_class_relation() raises:
    var setup = Session.open(_core())
    var sub = _class(setup, "D")
    var sup = _class(setup, "C")
    var unrelated = _class(setup, "E")
    var alpha = setup.type_var("alpha")
    _ = setup.axiom("D_to_C", implies(sub.membership(alpha), sup.membership(alpha)))
    _ = setup.axiom("D_to_E", implies(sub.membership(alpha), unrelated.membership(alpha)))
    var base = setup.seal()
    var source = Session.open(base)
    var target = Session.open(base)
    source.class_relation(source.import_class("D"), source.import_class("C"), source.fact("D_to_C"))
    var v = source.type_var("v", [source.import_class("D")])
    var theorem = source.prove_step("origin", source.of_class(v, source.import_class("C")))
    var work = Budget(1000000)
    target.class_relation(target.import_class("D"), target.import_class("E"), target.fact("D_to_E"))
    var refused = False
    try:
        _ = reuse(source, target, base, theorem, "translated", [], [], work)
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH and "class relation" in e.message
    assert_true(refused, "a checked edge to a different superclass cannot justify this interpretation")
    target.class_relation(target.import_class("D"), target.import_class("C"), target.fact("D_to_C"))
    var result = reuse(source, target, base, theorem, "translated", [], [], work)
    var carrier = target.type_var("v", [target.import_class("D")])
    var expected = target.of_class(carrier, target.import_class("C"))
    assert_equal(target.use(target.base(), result, type_args=[carrier]).statement().node(), expected.statement().node())


def test_shared_binder() raises:
    var setup = Session.open(_core())
    var f = setup.fix(setup.base(), "old", setup.prop_type())
    _ = setup.prove_step("shared", setup.forall_intro(f[0], setup.eq_refl(f[0], f[1])))
    var base = setup.seal()
    var source = Session.open(base)
    var target = Session.open(base)
    var expected = target.cite(target.fact("shared")).statement()
    var work = Budget(1000000)
    var result = reuse(source, target, base, source.fact("shared"), "copied", [], [], work)
    assert_equal(result.statement_node(), expected.node(), "a common-prefix local retains its original fix")
    assert_equal(len(result.axioms()), 0)


def test_opaque_equation_image() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var definition = source.define("source.p", source.true_())
    var p = definition.symbol()
    var origin = source.prove_step("origin", source.convert(source.truth(source.base()), p, [p]))
    var alias = target.define("target.q", target.true_(), transparent=False)
    var q = alias.symbol()
    var wrong = target.prove_step("unrelated", target.truth(target.base()))
    var work = Budget(1000000)
    var refused = False
    try:
        _ = reuse(source, target, base, origin, "translated", [(p, q)], [(definition.equation(), wrong)], work)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "opaque unfolding requires the checked equation")
    var result = reuse(source, target, base, origin, "translated", [(p, q)],
                       [(definition.equation(), alias.equation())], work)
    assert_equal(result.statement_node(), q.node())
    assert_equal(len(result.axioms()), 0)


def test_generic_theorem_application() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var a = source.type_var("A")
    var b = source.type_var("B")
    var x = source.bound_var("x", a)
    var y = source.bound_var("y", b)
    var projection = lambda_(x, lambda_(y, x))
    var frame = source.fix(source.base(), "unused", source.prop_type())
    var general = source.prove_step("project", source.forall_intro(frame[0], source.eq_refl(frame[0], projection)))
    var prop = source.prop_type()
    var used = source.use(source.base(), general, [source.true_()], [prop, arrow(prop, prop)])
    var specialized = source.prove_step("applied", used)
    var work = Budget(UInt64.MAX)
    var proof = reuse(source, target, base, specialized, "translated", [], [], work)
    var q = target.prop_type()
    var u = target.bound_var("u", q)
    var v = target.bound_var("v", arrow(q, q))
    var expected = lambda_(u, lambda_(v, u))
    assert_equal(proof.statement_node(), (expected == expected).node(), "distinct type arguments and the term argument retain their order")
    assert_equal(len(proof.axioms()), 0)


def test_scoped_predicate_replay() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var p = source.symbol("P", arrow(source.prop_type(), source.prop_type()))
    var q = target.symbol("Q", arrow(target.prop_type(), target.prop_type()))
    var x = source.fix(source.base(), "x", source.prop_type())
    var px = p(x[1])
    var h = source.assume(x[0], px)
    var premise = source.imp_intro(h, source.hypothesis(h))
    var both = source.and_intro(premise, source.eq_refl(x[0], px))
    var origin = source.prove_step("origin", source.forall_intro(x[0], both))
    var work = Budget(1_000_000)
    var result = reuse(source, target, base, origin, "translated", [(p, q)], [], work)
    var y = target.fix(target.base(), "y", target.prop_type())
    var qy = q(y[1])
    var implication = target.assume(y[0], qy)
    var expected = target.forall_intro(y[0], target.and_intro(
        target.imp_intro(implication, target.hypothesis(implication)), target.eq_refl(y[0], qy)))
    assert_equal(result.statement_node(), expected.statement().node(), "the assumption and the rule operand use the target fix")
    assert_equal(len(result.axioms()), 0)


def main() raises:
    test_scoped_predicate_replay()
    test_generic_theorem_application()
    test_class_relation()
    test_opaque_equation_image()
    test_shared_binder()
    test_conversion_registrations()
    var budget = Budget(UInt64.MAX)
    var base = _core()
    var target = Session.open(base)
    var other = Session.open(base)
    var p = target.true_()
    var witness = target.prove_step("target.truth", target.truth(target.base()))
    var foreign = other.prove_step("target.truth", other.truth(other.base()))
    assert_equal(witness.declaration(), foreign.declaration())
    var definition = target.define("target.p", p)
    var equation = definition.symbol() == p
    var images: List[_DagProofImage] = [_DagProofImage(p, witness), _DagProofImage(equation, definition.equation())]
    var checked = _checked_proof_images(target, images)
    assert_equal(len(checked), 2)
    assert_equal(checked[0].statement().node(), p.node())
    assert_equal(checked[1].statement().node(), equation.node())
    assert_equal(len(checked[0].axioms()), 0)
    assert_equal(len(checked[1].axioms()), 0)

    var invalid = [_DagProofImage(target.false_(), witness), _DagProofImage(p, foreign),
                   _DagProofImage(other.true_(), witness)]
    for i in range(len(invalid)):
        var refused = False
        try:
            _ = _checked_proof_images(target, [images[0], invalid[i]])
        except e:
            var expected = LibErrorKind.KERNEL if i == 0 else LibErrorKind.WRONG_KERNEL
            refused = e.kind == expected and "proof image 1" in e.message
        assert_true(refused, "the second image must justify its translated statement in this target")
        _ = target.snapshot()  # A leaked transaction would prevent a snapshot.
        assert_equal(checked[0].statement().node(), p.node(), "earlier committed evidence is live")
    var source_p = other.symbol("source.p", other.prop_type())
    var axiom = other.axiom("source.a", source_p)
    var leaf = other.cite(axiom)
    var shared = other.and_intro(leaf, leaf)
    var result = other.prove_step("source.result", other.and_intro(shared, shared))
    var pair = p & p
    var goal = pair & pair
    var replacements: List[Tuple[Fact, Fact]] = [(axiom, witness)]
    var incorrect = target.axiom("target.unrelated", target.false_())
    var wrong = False
    try:
        _ = reuse(other, target, base, result, "target.result", [(source_p, p)], [(axiom, incorrect)], budget)
    except e:
        wrong = e.kind == LibErrorKind.KERNEL and "proof image" in e.message
    assert_true(wrong, "the target fact must establish the independently translated source axiom")
    var proved = reuse(other, target, base, result, "target.result", [(source_p, p)], replacements, budget)
    assert_equal(proved.statement_node(), goal.node(), "a failed replay left the name free")
    assert_equal(len(proved.axioms()), 0, "the source axiom was discharged by independently proved target evidence")
    assert_equal(other.fact("source.result").declaration(), result.declaration(), "source theorem remains live")
    var cited = other.prove_step("source.next", other.and_left(other.cite(result)))
    var next = reuse(other, target, base, cited, "target.next", [(source_p, p)], replacements, budget)
    assert_equal(next.statement_node(), pair.node(), "a citation of an earlier theorem replays that theorem's proof")
    assert_equal(len(next.axioms()), 0)
    # The proof operand is a compound expression; only its source constant is supplied.
    var equality = other.prove_step("source.eq", other.refl(source_p & source_p))
    var mapped = reuse(other, target, base, equality, "target.eq", [(source_p, p)], replacements, budget)
    assert_equal(mapped.statement_node(), (pair == pair).node())
    var used = other.prove_step("source.use", other.use(other.base(), axiom, []))
    var used_image = reuse(other, target, base, used, "target.use", [(source_p, p)], replacements, budget)
    assert_equal(used_image.statement_node(), p.node())
    assert_equal(len(used_image.axioms()), 0)
    var assumed = other.assume(other.base(), source_p)
    var implication = other.prove_step("source.imp", other.imp_intro(assumed, other.hypothesis(assumed)))
    var imp = reuse(other, target, base, implication, "target.imp", [(source_p, p)], replacements, budget)
    var target_assumed = target.assume(target.base(), p)
    assert_equal(imp.statement_node(), target.imp_intro(target_assumed, target.hypothesis(target_assumed)).statement().node())
    assert_equal(len(imp.axioms()), 0)
    var fixed = other.fix(other.base(), "x", other.prop_type())
    var general = other.prove_step("source.all", other.forall_intro(fixed[0], other.eq_refl(fixed[0], fixed[1])))
    var instantiated = other.prove_step("source.instance", other.use(other.base(), general, [source_p]))
    var instance = reuse(other, target, base, instantiated, "target.instance", [(source_p, p)], replacements, budget)
    assert_equal(instance.statement_node(), (p == p).node(), "use instantiates a translated derivation without a target fact")
    assert_equal(len(instance.axioms()), 0)
    var all = reuse(other, target, base, general, "target.all", [(source_p, p)], replacements, budget)
    var y = target.fix(target.base(), "y", target.prop_type())
    assert_equal(all.statement_node(), target.forall_intro(y[0], target.eq_refl(y[0], y[1])).statement().node())
    assert_equal(len(all.axioms()), 0)
    var absent = False
    try:
        _ = reuse(other, target, base, equality, "target.absent", [(source_p, p)], [], budget)
    except e:
        absent = e.kind == LibErrorKind.NO_MATCH and "source.a" in e.message
    assert_true(absent, "even an uncited axiom needs its interpretation obligation")
    var unrelated = _core()
    var mismatched = False
    try:
        _ = reuse(other, target, unrelated, result, "target.wrong_base", [(source_p, p)], replacements, budget)
    except e:
        mismatched = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(mismatched, "equal row numbers in independent banks cannot authenticate a base")
    var small = Budget(1)
    var exhausted = False
    try:
        _ = reuse(other, target, base, result, "target.too_little", [(source_p, p)], replacements, small)
    except e:
        exhausted = e.kind == LibErrorKind.LIMIT
    assert_true(exhausted, "interpretation work refusal keeps its kind")
    _ = target.snapshot()
    _ = other.snapshot()
    print("ST4 proof images and cross-session proof DAG replay: ok")
