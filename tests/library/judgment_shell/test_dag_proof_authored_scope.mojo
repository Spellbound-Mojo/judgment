"""Captured proofs inspect authored operands before canonical erasure (G3/G9/G15, LG6).

The old authoring API is an independent refusal oracle. Lexical environments distinguish shared bound/free
occurrences; every free local must lie on the captured chain, and every authored declaration in its theory.
Signature admission uses the session's checked expression-signature API.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import Expr, LibError, LibErrorKind, Session, arrow, forall, lambda_
from judgment_shell._ws_rows import TypeExpr, _atom_row
from judgment_shell._ws_handles import Expr, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _erased(s: Session, expression: Expr) raises LibError -> Expr:
    # Genuine beta erasure, independently constructed in the old authoring API. The unused argument remains in
    # authored syntax; arbitrary reflexive equality is deliberately not assumed to reduce to True.
    var template = s.proof()
    var ignored = template.bound_var("erasure.argument", s.prop_type())
    return lambda_(ignored, s.true_())(expression)


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _refuse_header(mut proof: _DagProof, expression: Expr, kind: LibErrorKind) raises:
    var d = proof._state[]._session()
    var rows = _rows(d)
    var syntax = len(d._state[].syntax)
    var frame = proof._state[].goals[0].frame.context()
    var entries = len(proof._state[].entries)
    var names = len(proof._state[].names)
    var revision = proof._state[].goals[0].revision
    for action in range(3):
        var refused = False
        try:
            if action == 0:
                proof.goal(expression)
            elif action == 1:
                _ = proof.given("refused", expression)
            else:
                _ = proof.refl(expression)
        except e:
            refused = e.kind == kind
        assert_true(refused, "goal, premise and reflexivity retain the captured authored boundary")
        assert_equal(_rows(d), rows)
        assert_equal(len(d._state[].syntax), syntax)
        assert_equal(proof._state[].goals[0].frame.context(), frame)
        assert_equal(len(proof._state[].entries), entries)
        assert_equal(len(proof._state[].names), names)
        assert_equal(proof._state[].goals[0].revision, revision)
        assert_true(proof._state[].header_open, "a failed admission leaves the same header retryable")


def test_shared_bound_and_free_occurrences() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var template = s.proof()
    var x = template.bound_var("x", s.prop_type())
    var dx = d.bound_var("x", d.prop_type())
    var shared = _erased(s, x == x)
    var dshared = _erased(d, dx == dx)
    assert_true(shared.same_as(s.true_()), "the old kernel independently checks beta erasure")
    assert_equal(dshared.node(), d.true_().node(), "beta-erased truth must not hide the authored local")
    var closed = forall(x, shared)
    var dclosed = forall(dx, dshared)
    for order in range(2):
        var old = s.theorem(String("old_shared", order))
        var proof = dag_theorem(d, String("shared", order))
        var expression = (closed & shared) if order == 0 else (shared & closed)
        var dexpression = (dclosed & dshared) if order == 0 else (dshared & dclosed)
        var refused = False
        try:
            old.goal(expression)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "the old lexical traversal rejects either shared-row order")
        _refuse_header(proof, dexpression, LibErrorKind.SHAPE)
        proof.goal(dclosed)

    # Reusing a binder in a nested scope restores the enclosing binding on exit. The shared equation is bound
    # in both positions; neither an unrestricted row memo nor a single enter/remove set is sufficient.
    var nested = forall(x, forall(x, shared) & shared)
    var dnested = forall(dx, forall(dx, dshared) & dshared)
    var old_nested = s.theorem("old_nested", nested)
    var new_nested = dag_theorem(d, "nested", dnested)
    assert_equal(new_nested.target().format(), old_nested.target().format())

    # An opaque authored atom still denotes its checked free local even without a local field in its row.
    var row = _atom_row(d._state[], dx.node(), "opaque_x")
    var opaque = Expr(d._state, d._state[].epoch, row)
    var opaque_shared = _erased(d, opaque == opaque)
    var opaque_closed = forall(dx, opaque_shared)
    var opaque_proof = dag_theorem(d, "opaque")
    _refuse_header(opaque_proof, opaque_closed & opaque_shared, LibErrorKind.SHAPE)
    opaque_proof.goal(opaque_closed)
    _ = template^
    _ = bank.committed()


def test_erased_sibling_beside_a_visible_header_local() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var proof = dag_theorem(d, "siblings")
    var sibling = d.fix(proof._state[].root, "sibling", d.prop_type())
    var own = proof.prop("own")
    var outside = _erased(d, sibling[1] == sibling[1])
    var inside = _erased(d, own == own)
    assert_equal(outside.node(), d.true_().node(), "the sibling disappears from the checked beta result")
    assert_equal(outside.node(), inside.node(), "both authored arguments beta-reduce to checked truth")
    var s = Session()
    var old_sibling = s.proof()
    var old_outside = old_sibling.prop("sibling")
    var old = s.theorem("old_siblings")
    var old_own = old.prop("own")
    var erased_outside = _erased(s, old_outside == old_outside)
    var erased_inside = _erased(s, old_own == old_own)
    assert_true(erased_outside.same_as(s.true_()))
    assert_true(erased_inside.same_as(s.true_()))
    for order in range(2):
        var refused = False
        try:
            old.goal((erased_outside & erased_inside) if order == 0 else (erased_inside & erased_outside))
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "old authored scope rejects the erased sibling in either order")
    _refuse_header(proof, outside & inside, LibErrorKind.SHAPE)
    _refuse_header(proof, inside & outside, LibErrorKind.SHAPE)
    var template = d.bound_var("template", d.prop_type())
    var closed = forall(template, template == template)
    _ = proof.given("visible", closed & inside)
    proof.goal(inside == inside)
    proof.rfl()
    _ = proof.finish()
    _ = bank.committed()


def test_erased_later_declarations_and_captured_transformation() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var early = d.symbol("early", d.prop_type())
    var old = s.theorem("old_late")
    var proof = dag_theorem(d, "late_theorem")
    var active = dag_theorem(d, "active", early == early)
    var late = s.prop("late")
    var dlate = d.symbol("late", d.prop_type())
    var erased = _erased(d, dlate == dlate)
    var old_erased = _erased(s, late == late)
    assert_true(old_erased.same_as(s.true_()))
    assert_equal(erased.node(), d.true_().node())
    var refused = False
    try:
        old.goal(old_erased)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "old authored scope refuses a later declaration even when canonical truth remains")
    _refuse_header(proof, erased, LibErrorKind.KERNEL)
    var before = active.format()
    var rows = _rows(d)
    var identities = d._state[].proofs
    refused = False
    try:
        _ = active.transform(erased)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "capturing an independent transformation checks the same authored operands")
    assert_equal(active.format(), before)
    assert_equal(_rows(d), rows)
    assert_equal(d._state[].proofs, identities)

    # A later unrelated declaration is not itself a reason to reject an expression built from early heads.
    var safe = early == early
    proof.goal(safe)
    proof.rfl()
    _ = proof.finish()
    active.rfl()
    _ = active.finish()
    _ = bank.committed()


def test_authored_scope_limits_preserve_header() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var early = d.symbol("early", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var proof = dag_theorem(d, "scope_limits")
    var p = proof.prop("p")
    var shared = (p == p) & (early == early)
    var target = forall(x, (x == x) & shared) & shared
    _ = d.symbol("unrelated", d.prop_type())
    var rows = _rows(d)
    var syntax = len(d._state[].syntax)
    var frame = proof._state[].goals[0].frame.context()
    var revision = proof._state[].goals[0].revision
    var complete = False
    for allowance in range(10000):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        try:
            proof.goal(target)
            complete = True
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        d._state[].budget.remaining = 10000000
        assert_equal(_rows(d), rows)
        assert_equal(len(d._state[].syntax), syntax)
        assert_equal(proof._state[].goals[0].frame.context(), frame)
        assert_equal(len(proof._state[].entries), 1)
        assert_equal(len(proof._state[].names), 1)
        if complete:
            assert_true(allowance > 0)
            break
        assert_true(exhausted, "every short authored/checked traversal allowance remains exact library LIMIT")
        assert_true(proof._state[].header_open)
        assert_equal(proof._state[].goals[0].revision, revision)
    assert_true(complete, "the same header succeeds after the finite allowance sweep")
    assert_equal(proof.target().format(), target.format())
    _ = bank.committed()


def test_erased_foreign_rigid_parameters() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var old_owner = s.theorem("owner")
    var owner = dag_theorem(d, "owner")
    var a = old_owner.type_var("A")
    var da = owner.type_var("A")
    var x = old_owner.bound_var("x", a)
    var dx = d.bound_var("x", da)
    var q = forall(x, x == x)
    var dq = forall(dx, dx == dx)
    var erased = _erased(d, dq)
    var old_erased = _erased(s, q)
    assert_true(old_erased.same_as(s.true_()))
    assert_equal(erased.node(), d.true_().node(), "unused-argument beta erases even the quantifier's type")
    var old_other = s.theorem("old_other")
    var other = dag_theorem(d, "other")
    var refused = False
    try:
        old_other.goal(old_erased)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "old authored rigidity survives nested canonical erasure")
    _refuse_header(other, erased, LibErrorKind.SHAPE)

    # A checked truth step can retain those authored operands too; the proof's evidence path checks them.
    var step = d.eq_refl(other._state[].goals[0].frame, erased)
    var rows = _rows(d)
    refused = False
    try:
        _ = other.use(step)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "specialization cannot import an erased foreign rigid header through a Step")
    assert_equal(_rows(d), rows)
    other.goal(d.true_())
    var before = other.format()
    rows = _rows(d)
    refused = False
    try:
        other.exact(step)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "exact checks the complete authored evidence before publication")
    assert_equal(other.format(), before)
    assert_equal(_rows(d), rows)
    old_owner.goal(old_erased == old_erased)
    owner.goal(erased == erased)
    old_owner.rfl()
    owner.rfl()
    assert_equal(owner.finish().format(), old_owner.finish().format())
    _ = bank.committed()


def test_erased_rigid_explicit_and_inferred_arguments() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var old_rule = s.theorem("argument_rule")
    var rule = dag_theorem(d, "argument_rule")
    var t = old_rule.type_var("T")
    var dt = rule.type_var("T")
    var value = old_rule.var("value", t)
    var dvalue = rule.var("value", dt)
    old_rule.goal(value == value)
    rule.goal(dvalue == dvalue)
    old_rule.rfl()
    rule.rfl()
    var fact = old_rule.finish()
    var dfact = rule.finish()

    var old_owner = s.theorem("foreign_owner")
    var owner = dag_theorem(d, "foreign_owner")
    var a = old_owner.type_var("A")
    var da = owner.type_var("A")
    var x = old_owner.bound_var("x", a)
    var dx = d.bound_var("x", da)
    var q = forall(x, x == x)
    var dq = forall(dx, dx == dx)
    var erased = _erased(s, q)
    var derased = _erased(d, dq)
    assert_true(erased.same_as(s.true_()))
    assert_equal(derased.node(), d.true_().node())
    var prop = s.prop_type()
    var dprop = d.prop_type()
    var safe = s.true_()
    var dsafe = d.true_()
    for infer in range(2):
        var old = s.theorem(String("argument", infer), safe == safe)
        var proof = dag_theorem(d, String("argument", infer), dsafe == dsafe)
        var tactics = old.tactics()
        var dtactics = proof.tactics()
        var refused = False
        try:
            if infer == 0:
                _ = old.apply(fact, type_args=[prop], terms=[erased])
            else:
                _ = old.apply(fact, terms=[erased])
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "old explicit and inferred specialization both retain argument rigidity")
        var before = proof.format()
        var rows = _rows(d)
        var revision = proof._state[].goals[0].revision
        refused = False
        try:
            if infer == 0:
                _ = proof.apply(dfact, type_args=[dprop], terms=[derased])
            else:
                _ = proof.apply(dfact, terms=[derased])
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a canonical True argument cannot hide a foreign type parameter")
        assert_equal(_rows(d), rows)
        assert_equal(proof.format(), before)
        assert_equal(proof._state[].goals[0].revision, revision)
        refused = False
        try:
            if infer == 0:
                _ = old.by(tactics.apply(fact, type_args=[prop], terms=[erased]).or_else(tactics.skip()))
            else:
                _ = old.by(tactics.apply(fact, terms=[erased]).or_else(tactics.skip()))
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "old tactic alternatives cannot absorb invalid authored arguments")
        refused = False
        try:
            if infer == 0:
                _ = proof.by(dtactics.apply(dfact, type_args=[dprop], terms=[derased]).or_else(dtactics.skip()))
            else:
                _ = proof.by(dtactics.apply(dfact, terms=[derased]).or_else(dtactics.skip()))
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "tactic validation keeps an invalid argument distinct from a recoverable mismatch")
        assert_equal(_rows(d), rows)
        assert_equal(proof.format(), before)
        assert_equal(proof._state[].goals[0].revision, revision)
        if infer == 0:
            _ = old.apply(fact, type_args=[prop], terms=[safe])
            _ = proof.apply(dfact, type_args=[dprop], terms=[dsafe])
        else:
            _ = old.apply(fact, terms=[safe])
            _ = proof.apply(dfact, terms=[dsafe])
        assert_equal(proof.finish().format(), old.finish().format(), "same goal retries with a valid argument")
    _ = bank.committed()


def test_rigid_scope_limit_kind_and_header_scan_charge() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var empty = dag_theorem(d, "empty")
    var prop = d.prop_type()
    var prop_node = d._state[].types[prop._row].node
    d._state[].budget.remaining = 2
    var inner_limit = False
    try:
        empty._state[]._rigid_scope(prop_node)
    except e:
        inner_limit = e.kind == LibErrorKind.LIMIT
    d._state[].budget.remaining = 10000000
    assert_true(inner_limit, "exhaustion inside the checked-node reader keeps library LIMIT")
    var proof = dag_theorem(d, "rigid_limits")
    var first = proof.type_var("A")
    for i in range(16):
        _ = proof.type_var(String("T", i))
    var node = d._state[].types[first._row].node
    var rows = _rows(d)
    # Neither allowance may allocate/scan this 17-entry owned-header map before paying its complete charge.
    for allowance in [0, 2]:
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        try:
            proof._state[]._rigid_scope(node)
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        d._state[].budget.remaining = 10000000
        assert_true(exhausted, "both traversal and header membership retain exact LIMIT")
        assert_equal(_rows(d), rows)
        assert_equal(len(proof._state[].params), 17)
    proof._state[]._rigid_scope(node)
    var value = proof.var("value", first)
    proof.goal(value == value)
    proof.rfl()
    _ = proof.finish()
    _ = bank.committed()


def test_unused_definition_actuals_preserve_captured_evidence() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var definition = s.definition("unused_truth")
    _ = definition.type_var("Unused")
    var truth = definition.finish(s.true_())
    var header = dag_proof(d)
    var unused = header.type_var("Unused")
    var declared: List[TypeExpr] = [unused]
    var dtruth = d.define("unused_truth", d.true_(), header_params=Optional(declared^))
    var early = s.declare_type("Early")
    var dearly = d.declare_type("Early")
    var old = s.theorem("captured_actuals")
    var proof = dag_theorem(d, "captured_actuals")
    var p = old.prop("p")
    var dp = proof.prop("p")
    var x = old.bound_var("x", s.prop_type())
    var dx = d.bound_var("x", d.prop_type())
    var late = s.declare_type("Late")
    var dlate = d.declare_type("Late")
    var hidden = truth.symbol([late])
    var dhidden = dtruth.symbol([dlate])
    assert_equal(dhidden.node(), dtruth.symbol([dearly]).node(), "the unused actual is absent from the kernel term")

    # The old scope walk checks the constant, not its erased nonrigid actual. A bound occurrence and an active
    # header local remain valid too; neither may be treated as an escaping free local during evidence admission.
    var quantified = forall(x, (x == x) & (p == p) & (hidden == hidden))
    var dquantified = forall(dx, (dx == dx) & (dp == dp) & (dhidden == dhidden))
    old.goal(quantified == quantified)
    proof.goal(dquantified == dquantified)
    _ = old.refl(truth.symbol([early]))
    _ = proof.refl(dtruth.symbol([dearly]))

    # A Step made in the later context still fails, even though its conclusion is canonical True. This refusal
    # comes from context inclusion, not from inspecting the unused actual or rejecting later expression creation.
    var later = s.proof()
    var dlater = dag_proof(d)
    var late_fact = later.refl(hidden)
    var late_step = dlater.refl(dhidden)
    var refused = False
    try:
        old.exact(late_fact)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "old evidence requires the captured context to extend its creation context")
    var rows = _rows(d)
    var syntax = len(d._state[].syntax)
    var before = proof.format()
    var revision = proof._state[].goals[0].revision
    refused = False
    try:
        proof.exact(late_step)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    assert_equal(_rows(d), rows)
    assert_equal(len(d._state[].syntax), syntax)
    assert_equal(proof.format(), before)
    assert_equal(proof._state[].goals[0].revision, revision)
    var captured = old.refl(quantified)
    var dcaptured = proof.refl(dquantified)
    old.exact(captured)
    proof.exact(dcaptured)
    assert_equal(proof.finish().format(), old.finish().format(), "the same proof recovers with captured evidence")
    _ = bank.committed()


def test_unused_definition_actuals_retain_rigid_ownership() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var definition = s.definition("rigid_truth")
    _ = definition.type_var("Unused")
    var truth = definition.finish(s.true_())
    var header = dag_proof(d)
    var unused = header.type_var("Unused")
    var declared: List[TypeExpr] = [unused]
    var dtruth = d.define("rigid_truth", d.true_(), header_params=Optional(declared^))
    var old_owner = s.proof()
    var owner = dag_proof(d)
    var foreign = old_owner.type_var("Foreign")
    var dforeign = owner.type_var("Foreign")
    var hidden = truth.symbol([foreign])
    var dhidden = dtruth.symbol([dforeign])
    var fact = old_owner.refl(hidden)
    var step = owner.refl(dhidden)
    var old = s.theorem("rigid_actual")
    var proof = dag_theorem(d, "rigid_actual")
    var refused = False
    try:
        old.goal(hidden == hidden)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "old explicit actuals propagate rigidity even when the parameter is unused")
    _refuse_header(proof, dhidden == dhidden, LibErrorKind.SHAPE)
    var valid_symbol = truth.symbol([s.prop_type()])
    var dvalid_symbol = dtruth.symbol([d.prop_type()])
    assert_true(hidden.same_as(valid_symbol), "unused rigid actuals do not change the checked constant")
    assert_equal(dhidden.node(), dvalid_symbol.node())
    old.goal(valid_symbol == valid_symbol)
    proof.goal(dvalid_symbol == dvalid_symbol)
    refused = False
    try:
        old.exact(fact)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    var rows = _rows(d)
    var before = proof.format()
    var revision = proof._state[].goals[0].revision
    refused = False
    try:
        proof.exact(step)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the Step path checks the hidden actual's rigid owner")
    assert_equal(_rows(d), rows)
    assert_equal(proof.format(), before)
    assert_equal(proof._state[].goals[0].revision, revision)
    var valid = old.refl(valid_symbol)
    var dvalid = proof.refl(dvalid_symbol)
    old.exact(valid)
    proof.exact(dvalid)
    assert_equal(proof.finish().format(), old.finish().format())
    _ = bank.committed()


def _definition_evidence_trial(allowance: Optional[UInt64], expect_limit: Bool) raises -> UInt64:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var header = dag_proof(d)
    var first = header.type_var("T0")
    var declared: List[TypeExpr] = [first]
    for i in range(1, 16):
        declared.append(header.type_var(String("T", i)))
    var truth = d.define("bounded_truth", d.true_(), header_params=Optional(declared^))
    var early_actuals = List[TypeExpr]()
    for _ in range(16):
        early_actuals.append(d.prop_type())
    var early = truth.symbol(early_actuals)
    var proof = dag_theorem(d, "bounded_actuals", early == early)
    var late = d.declare_type("Late")
    var actuals: List[TypeExpr] = [late]
    for _ in range(15):
        actuals.append(late)
    var hidden = truth.symbol(actuals)
    assert_equal(hidden.node(), early.node(), "all sixteen unused actuals are absent from the checked constant")
    var step = d.eq_refl(proof._state[].goals[0].frame, hidden)
    var rows = _rows(d)
    var syntax = len(d._state[].syntax)
    var before = proof.format()
    var revision = proof._state[].goals[0].revision
    var granted = allowance.or_else(UInt64(10000000))
    d._state[].work.remaining = UInt64(1) << 40
    d._state[].budget.remaining = granted
    var exhausted = False
    var complete = False
    try:
        proof.exact(step)
        complete = True
    except e:
        exhausted = e.kind == LibErrorKind.LIMIT
    var spent = granted - d._state[].budget.remaining
    d._state[].budget.remaining = 10000000
    if expect_limit:
        assert_true(exhausted and not complete, "a short hidden-actual evidence walk keeps exact LIMIT")
        assert_equal(_rows(d), rows)
        assert_equal(len(d._state[].syntax), syntax)
        assert_equal(proof.format(), before)
        assert_equal(proof._state[].goals[0].revision, revision)
        proof.exact(step)
    else:
        assert_true(complete and not exhausted, "the same evidence succeeds with its measured finite allowance")
    _ = proof.finish()
    _ = bank.committed()
    return spent


def test_unused_definition_evidence_limit_preserves_goal() raises:
    # Fresh identical sessions prevent prior refusal tombstones from moving the measured success threshold.
    # Zero, middle and final-charge refusals retain the same goal/evidence and retry in that same session.
    var cost = _definition_evidence_trial(None, False)
    assert_true(cost > 1)
    var cutoffs: List[UInt64] = [0, cost // 2, cost - 1]
    for cutoff in cutoffs:
        _ = _definition_evidence_trial(Optional(cutoff), True)
    assert_equal(_definition_evidence_trial(Optional(cost), False), cost)


def test_step_evidence_requires_its_authored_signature() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var T = s.declare_type("T")
    var t = d.declare_type("T")
    var add = s.symbol("add", arrow(T, arrow(T, T)))
    var dadd = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
    var zero = s.symbol("zero", T)
    var dzero = d.symbol("zero", t)
    var value = s.symbol("value", T)
    var dvalue = d.symbol("value", t)
    var variables = s.proof()
    var x = variables.bound_var("x", T)
    var y = variables.bound_var("y", T)
    var z = variables.bound_var("z", T)
    var dx = d.bound_var("x", t)
    var dy = d.bound_var("y", t)
    var dz = d.bound_var("z", t)
    var assoc = s.axiom("assoc", forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z))))))
    var comm = s.axiom("comm", forall(x, forall(y, add(x, y) == add(y, x))))
    var unit = s.axiom("unit", forall(x, add(zero, x) == x))
    var dassoc = d.axiom("assoc", forall(dx, forall(dy, forall(dz, dadd(dadd(dx, dy), dz) == dadd(dx, dadd(dy, dz))))))
    var dcomm = d.axiom("comm", forall(dx, forall(dy, dadd(dx, dy) == dadd(dy, dx))))
    var dunit = d.axiom("unit", forall(dx, dadd(dzero, dx) == dx))
    var old = s.theorem("signature_evidence", value == value)
    var proof = dag_theorem(d, "signature_evidence", dvalue == dvalue)
    var before_registration = old.refl(value)
    var dbefore_registration = proof.refl(dvalue)
    var old_captured = s.theorem("captured_reflexivity")
    var captured = dag_theorem(d, "captured_reflexivity")
    _ = s.acu_operator(add, zero, assoc, comm, unit)
    _ = d.acu_operator(dadd, dzero, dassoc, dcomm, dunit)
    var fresh = add(zero, value)
    var dfresh = dadd(dzero, dvalue)
    assert_equal(dfresh.node(), dvalue.node(), "the later signature erases the unit")
    var later = s.proof()
    var dlater = dag_proof(d)
    var fact = later.refl(fresh)
    var step = dlater.refl(dfresh)
    var rows = _rows(d)
    var before = proof.format()
    var revision = proof._state[].goals[0].revision
    for action in range(2):
        var refused = False
        try:
            if action == 0:
                old.exact(fact)
            else:
                _ = old.use(fact)
        except e:
            refused = e.kind == LibErrorKind.SHAPE and "later canonical signature" in String(e)
        assert_true(refused, "old evidence checks its authored signature before moving the judgment")
        refused = False
        try:
            if action == 0:
                proof.exact(step)
            else:
                _ = proof.use(step)
        except e:
            refused = e.kind == LibErrorKind.SHAPE and "later canonical signature" in String(e)
        assert_true(refused, "the new Step path must reach the signature check, not only context inclusion")
        assert_equal(_rows(d), rows)
        assert_equal(proof.format(), before)
        assert_equal(proof._state[].goals[0].revision, revision)

    # Evidence authored before the registration remains valid. Exhaustion in signature inclusion must stay LIMIT
    # and leave the same goal available for the next allowance, even though the current session has a newer signature.
    var complete = False
    for allowance in range(4096):
        d._state[].work.remaining = UInt64(1) << 40
        d._state[].budget.remaining = UInt64(allowance)
        var exhausted = False
        try:
            proof.exact(dbefore_registration)
            complete = True
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        d._state[].budget.remaining = 10000000
        if complete:
            assert_true(allowance > 0)
            break
        assert_true(exhausted, "signature admission preserves exact LIMIT on every short allowance")
        assert_equal(_rows(d), rows)
        assert_equal(proof.format(), before)
        assert_equal(proof._state[].goals[0].revision, revision)
    assert_true(complete)
    old.exact(before_registration)
    assert_equal(proof.finish().format(), old.finish().format())

    # Active acceptance case for the shared captured-reflexivity authored-stamp correction: the old API constructs
    # this equality in its captured theory, even though refl is called after the registration.
    var expected = old_captured.refl(value)
    var actual = captured.refl(dvalue)
    old_captured.goal(expected.statement())
    d.require_expression_signature(captured._state[].goals[0].frame, actual.statement())
    captured.goal(actual.statement())
    old_captured.exact(expected)
    captured.exact(actual)
    assert_equal(captured.finish().format(), old_captured.finish().format())
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
