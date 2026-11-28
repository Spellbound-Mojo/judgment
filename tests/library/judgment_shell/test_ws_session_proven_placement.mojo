"""Moving a local theorem's users to a frame preceding its declaration (D-5, Q-8, I-5)."""
from std.testing import assert_equal, assert_true

from judgment_shell import LibErrorKind
from judgment_shell._dag_derived import _frame_of
from judgment_shell._ws_state import _begin, _fact_key
from judgment_shell._ws_rows import TypeExpr, _base_context, _pool, _settle
from judgment_shell._ws_replay import _Author, _author_term
from judgment_shell._ws_handles import Expr, Fact, Step, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from judgment_core.checker_base import RULE_REFL
from termbank.dag import LocalId
from library.judgment_shell.ws_citation_fixture import _same_equation
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.ws_literal_fixture import _Int


def _shared_derivation() raises:
    var d = Session.open(_core(), work=10000000)
    var basis = d.axiom("basis", d.false_())
    var earlier = d.base()
    var assumption = d.assume(earlier, d.false_())
    var cited = d.cite(d.prove_step("first", d.cite(basis)))
    var wrapped = d.and_left(d.and_intro(cited, cited))
    var last = d.cite(d.prove_step("second", wrapped))
    var later = _frame_of(d, d.lift(d.hypothesis(assumption)))
    var with_hyp = d.and_intro(d.hypothesis(assumption, at=later), last)
    var result = d.lift_to(with_hyp, assumption)
    assert_equal(_frame_of(d, result).context(), assumption.context())
    assert_equal(result.statement().node(), with_hyp.statement().node())
    assert_equal(result.axioms(), d.cite(basis).axioms())
    assert_equal(d.imp_intro(assumption, result).statement().node(),
                 d.imp_intro(assumption, d.and_intro(d.hypothesis(assumption), d.cite(basis))).statement().node())
    var hidden = d.cite(d.axiom("unavailable", d.false_()))
    var refused = False
    try:
        _ = d.lift_to(hidden, earlier)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    var before = d.work_remaining()
    _ = d.lift_to(with_hyp, assumption)
    var cost = before - d.work_remaining()
    var top = d._state[].ws[][].view().top()
    d.spend(d.work_remaining() - (cost - 1))
    var limited = False
    try:
        _ = d.lift_to(with_hyp, assumption)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited)
    assert_equal(d._state[].ws[][].view().top(), top)
    d.add_work(cost + 10000)
    assert_equal(d.lift_to(with_hyp, assumption).proof(), result.proof())


def _instantiated_citations() raises:
    var z = _Int(Session.open(_core(), work=50000000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    var a = z.d.type_var("placed.a")
    var x = z.d.bound_var("identity_arg", a)
    var identity = z.d.define("identity", dag_lambda(x, x), transparent=False)
    var original = z.d.cite(identity.equation())
    var earlier = z.d.base()
    var concrete = z.d.cite(identity.equation(), [z.t])
    var fact = z.d.prove_step("later_identity", original)
    assert_true(fact.statement_node() != original.statement().node())
    var authored = z.d.cite(fact)
    var instantiated = z.d.cite(fact, [z.t])
    var wrapped = z.d.and_left(z.d.and_intro(instantiated, instantiated))
    var fixed = z.d.fix(z.d.base(), "v", a)
    var all_refl = z.d.forall_intro(fixed[0], z.d.eq_refl(fixed[0], fixed[1]))
    var universal = z.d.prove_step("later_reflexivity", all_refl)
    var used = z.d.use(z.d.base(), universal, [z.zero], [z.t])
    var expected = z.d.eq_refl(earlier, z.zero)
    # Every operation below runs with a different ambient canonical signature.
    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    _same_equation(z.d, z.d.lift_to(authored, earlier), original)
    _same_equation(z.d, z.d.lift_to(instantiated, earlier), concrete)
    _same_equation(z.d, z.d.lift_to(wrapped, earlier), concrete)
    var placed = z.d.lift_to(used, earlier)
    _same_equation(z.d, placed, expected)
    assert_equal(_frame_of(z.d, placed).context(), earlier.context())


def _two_type_variables() raises:
    # A polymorphic theorem over two type variables, first occurring as b then a, whose statement is K of its proof's
    # sequent: its type variables are the key's (θ*, Theorem Q-3b), so placing a citation of it before its
    # declaration renames the recorded proof's variables by θ* before converting. Placed after an unrelated
    # declaration, the authored and the instantiated citations keep their statements.
    var d = Session.open(_core(), work=50000000)
    var a = d.type_var("placed2.a")
    var b = d.type_var("placed2.b")
    var y = d.bound_var("first_y", b)
    var x = d.bound_var("first_x", a)
    var first = d.define("first", dag_lambda(y, dag_lambda(x, y)), transparent=False)
    var t = d.declare_type("placed2.t")
    var u = d.declare_type("placed2.u")
    var original = d.cite(first.equation())
    var earlier = d.base()
    var fact = d.prove_step("later_first", original)
    var authored = d.cite(fact)
    var instantiated = d.cite(fact, [t, u])
    _ = d.declare_type("placed2.unrelated")
    _same_equation(d, d.lift_to(authored, earlier), authored)
    var placed = d.lift_to(instantiated, earlier)
    _same_equation(d, placed, instantiated)
    assert_equal(_frame_of(d, placed).context(), earlier.context())


def _open_proof(d: Session, f: Expr, t: TypeExpr, swapped: Bool, name: String) raises -> UInt32:
    # `prove` of a sequent with two free locals on the engine's chain, x then y (y then x when `swapped`):
    # ⊢ f(x, y) = f(x, y), a reflexivity row. Its
    # statement is K, which quantifies the locals in π*'s order whichever order they were fixed in, so one of the two
    # binding orders is not K's. The statement is authored as a snapshot's is (`_ensure_authored`), so it is citable.
    ref st = d._state[]
    _begin(st)
    # The locals extend the engine's chain only for this proof: the session's top is put back after it.
    var top = st.engine.top
    var anchor = st.engine.anchor
    var ty = UInt64(st.types[t._row].node)
    var outer = st.engine.variable(_pool(st, String(name, ".", "y" if swapped else "x")), ty, st.work)
    var inner = st.engine.variable(_pool(st, String(name, ".", "x" if swapped else "y")), ty, st.work)
    var x = st.engine.variable_term(inner if swapped else outer, st.work)
    var y = st.engine.variable_term(outer if swapped else inner, st.work)
    var head = UInt64(f.node())
    var term = st.engine.application(st.engine.application(head, x, st.work), y, st.work)
    var refl = st.engine.nd_row(RULE_REFL, [term], st.work)
    _settle(st)
    st.engine.top = top
    st.engine.anchor = anchor
    return refl


def _open_theorem(d: Session, name: String, proof: UInt32) raises -> Fact:
    var fact = d.prove(name, UInt64(proof))
    ref st = d._state[]
    var author = _Author(_base_context(st))
    st.tables.fact_rows[_fact_key(fact._decl, 0)] = _author_term(st, author, fact._statement)
    _settle(st)
    return fact


def _open_locals() raises:
    # A theorem proved from an open sequent with two locals, cited and placed before its declaration: the recorded
    # proof's closed claim is put in K's binder order (π*) before the conversion, for either binding order.
    var d = Session.open(_core(), work=50000000)
    var t = d.declare_type("open.t")
    var f = d.symbol("open.f", dag_arrow(t, dag_arrow(t, t)))
    var proofs = List[UInt32]()
    for swapped in [False, True]:
        proofs.append(_open_proof(d, f, t, swapped, String("open_refl_", swapped)))
    # Exactly one of the two binding orders is not K's (π* quantifies its inner local first).
    var permuted = 0
    for i in range(2):
        ref st = d._state[]
        var order = st.engine.closure_local_order(UInt64(proofs[i]), st.work)
        var view = st.engine.w[].view()
        if view.local_depth(LocalId(order.locals[0])) > view.local_depth(LocalId(order.locals[1])):
            permuted += 1
    assert_equal(permuted, 1, "one binding order is K's, the other is not")
    var earlier = d.base()
    var cited = List[Step]()
    for i in range(2):
        var fact = _open_theorem(d, String("open_refl_", i == 1), proofs[i])
        cited.append(d.cite(fact))
    _ = d.declare_type("open.unrelated")
    for i in range(2):
        var placed = d.lift_to(cited[i], earlier)
        assert_equal(placed.statement().node(), cited[i].statement().node(), String("the statement, swapped ", i == 1))
        assert_equal(_frame_of(d, placed).context(), earlier.context())


def run() raises:
    _shared_derivation()
    _instantiated_citations()
    _two_type_variables()
    _open_locals()
    print("PASS checked placement of shared, instantiated and applied theorem derivations")


def main() raises:
    run()
