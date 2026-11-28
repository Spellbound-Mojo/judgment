"""Saved-theory matching and guarded binder conversion after an ambient ACU change."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_handles import dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_matching import Pattern, match_terms
from judgment_shell._dag_conversions import RewriteWith, UnderBinder
from judgment_shell._dag_store import TheoremStore
from judgment_shell._dag_guards import Guard, normalize, meaning
from judgment_shell._dag_builders import Props
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core, _class


def matching() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    var alpha = z.d.type_var("a")
    var generic = z.d.fix(z.d.base(), "generic", alpha)
    var newer_type = z.d.declare_type("new_type")
    var newer = z.d.symbol("newer", newer_type)
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var saved = z.d.base()
    var x = z.d.fix(saved, "px", z.t)
    var bx = z.d.fix(x[0], "pb", z.t)
    var pattern = dag_lambda(bx[1], z.mul(x[1], bx[1]))
    var target = dag_lambda(z.y, z.mul(z.zero, z.y))
    var unit_pattern = z.mul(x[1], z.one)
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var budget = Budget(100_000_000)
    assert_equal(len(match_terms(z.d, Pattern(z.one, []), z.one, budget, frame=saved)), 1)
    assert_equal(len(match_terms(z.d, Pattern(unit_pattern, [x[1]]), z.zero, budget, frame=saved)), 0,
                 "later multiplication unit cannot match at the captured theory")
    var matches = match_terms(z.d, Pattern(pattern, [x[1]]), target, budget, frame=saved)
    assert_equal(len(matches), 1, "pattern and target retain separate binder chains")
    assert_equal(matches[0].assignment[0][1].node(), z.zero.node())
    var typed = match_terms(z.d, Pattern(generic[1], [generic[1]]), newer, budget, frame=saved)
    assert_equal(len(typed), 1, "a pattern local predating the target type is rebased before substitution")
    assert_equal(typed[0].assignment[0][1].node(), newer.node())
    assert_true(typed[0].type_assignment[0][1].same_as(newer_type))
    try:
        _ = match_terms(z.d, Pattern(z.one, []), z.d.import_symbol("one"), budget, frame=saved)
        raise LibError(LibErrorKind.FORMAT, "later receipt admitted to captured matching")
    except error:
        assert_equal(error.kind, LibErrorKind.SHAPE)


def sorted_matching() raises:
    var d = Session.open(_core(), 100_000_000)
    var kind = d.declare_type("T")
    var cls = _class(d, "C")
    var witness = d.axiom("membership", cls.membership(kind))
    var alpha = d.type_var("sorted", [cls])
    var a = d.symbol("a", kind)
    var x = d.fix(d.base(), "x", alpha)
    var saved = d.base()
    d.instance(kind, cls, witness)
    var budget = Budget(100_000_000)
    assert_equal(len(match_terms(d, Pattern(x[1], [x[1]]), a, budget, frame=saved)), 0,
                 "later class instance does not satisfy a captured sorted pattern")
    assert_equal(len(match_terms(d, Pattern(x[1], [x[1]]), a, budget, frame=d.base())), 1)


def conversions() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    var law = z.d.axiom("rewrite", forall(z.x, implies(z.lt(z.mul(z.x, z.one), z.zero),
                                                                         z.mul(z.x, z.one) == z.add(z.x, z.one))))
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var saved = z.d.base()
    var input = dag_lambda(z.x, z.mul(z.x, z.one))
    var expected = dag_lambda(z.x, z.add(z.x, z.one))
    var condition = forall(z.x, z.lt(z.mul(z.x, z.one), z.zero))
    var expected_proof = implies(condition, input == expected)
    var budget = Budget(100_000_000)
    var store = TheoremStore(z.d)
    var id = store.register(z.d, law, None, budget)
    var atom = z.lt(z.mul(z.one, z.zero), z.zero)
    var guard = Guard.any_(z.d, [Guard.atom(atom), Guard.bottom(z.d), Guard.atom(atom)], budget)
    var original = meaning(z.d, guard, budget)
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    # Recreate the rewriter after the ambient normal form changes: the store's new
    # parameter frames must not become dependencies of the earlier theorem use.
    _ = z.d.axiom("later.unrelated", z.d.true_())
    var conversion = UnderBinder(RewriteWith(z.d, store, id, budget))
    var result = conversion.convert(z.d, saved, input, budget)
    assert_true(Bool(result))
    assert_equal(result.value().output.node(), expected.node(), "independent pre-registration target")
    assert_equal(result.value().proof.statement().node(), expected_proof.node(), "guard remains universally closed at saved theory")
    assert_equal(len(result.value().proof.hypotheses()), 0)
    var normal = normalize(z.d, saved, guard, budget)
    assert_equal(meaning(z.d, normal.normalized, budget, saved).node(), atom.node())
    assert_equal(normal.forward.statement().node(), Props(z.d, saved).imp(original, atom).node())


def main() raises:
    matching()
    sorted_matching()
    conversions()
    print("PASS captured matching, typed reconstruction and guarded binder conversion")
