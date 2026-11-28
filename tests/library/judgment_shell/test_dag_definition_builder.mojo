"""Definition header closure, scope, checked equations and declaration lifetime (LG1–LG6).

Explicit unused/reordered instances are unfolded against the old API, including retained expressions, nested typed
Definition replacements and type specialization. Rejected retention lists leave the transaction usable for retry.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank, DeclId, NodeId
from judgment_shell import Definition, LibErrorKind, Session, arrow, forall, lambda_
from judgment_shell._ws_handles import Definition, Expr, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_authoring_builders import dag_definition
from judgment_shell._dag_interpret_port import expr_type
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_definition_closure_and_checked_equation() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var P = s.prop("P")
    var dP = d.symbol("P", d.prop_type())
    for transparent in range(2):
        var name = String("duplicate", transparent)
        var old = s.definition(name, transparent=Bool(transparent))
        var new = dag_definition(d, name, transparent=Bool(transparent))
        var p = old.prop("p")
        var dp = new.prop("p")
        var definition = old.finish(p & p)
        var current = new.finish(dp & dp)
        assert_equal(current.equation().format(), definition.equation().format())
        assert_equal(current.equation().statement_node(), (current.symbol() == dag_lambda(dp, dp & dp)).node())
        var checked = d._state[].ws[][].verified_view()
        assert_equal(checked.decl_operand(DeclId(current._decl), 3), UInt32(transparent))
        # Independently read the checked declaration's body; the equation must name that exact term.
        var stored_body = checked.decl_operand(DeclId(current._decl), 2)
        var equation = checked.node(NodeId(current.equation().statement_node()))
        assert_equal(checked.child(NodeId(current.equation().statement_node()), Int(equation.arity) - 1).index,
                     stored_body)
        var proof = dag_theorem(d, String("unfold", transparent), current.symbol()(dP) == (dP & dP))
        _ = proof.lhs().unfold(current)
        proof.rfl()
        assert_equal(len(proof.finish().axioms()), 0)
        var citation = dag_proof(d)
        assert_equal(citation.use(current.equation()).statement().node(), current.equation().statement_node())
        var wrong = False
        try:
            _ = new.prop("late")
        except e:
            wrong = e.kind == LibErrorKind.SHAPE
        assert_true(wrong)
    var higher = dag_definition(d, "higher")
    var kind = dag_arrow(d.prop_type(), d.prop_type())
    var f = higher.var("f", kind)
    var identity = higher.finish(f)
    var allowance_owner = d._state.copy()
    assert_equal(expr_type(d, identity.symbol(), allowance_owner[].budget).node(), dag_arrow(kind, kind).node())
    _ = bank.committed()


def test_definition_ordered_unused_headers() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var old = s.definition("first")
    var new = dag_definition(d, "first")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var A = old.type_var("A")
    var a = new.type_var("A")
    var x = old.vars("x y", A)
    var dx = new.vars("x y", a)
    var expected = old.finish(x[0])
    var actual = new.finish(dx[0])
    assert_equal(actual.equation().format(), expected.equation().format())
    var parameters = actual.equation().type_params()
    assert_equal(len(parameters), 2)
    assert_equal(parameters[0].format(), "Unused")
    assert_equal(parameters[1].format(), "A")
    var concrete = actual.symbol([d.prop_type(), d.prop_type()])
    var allowance_owner = d._state.copy()
    var full_type = dag_arrow(d.prop_type(), dag_arrow(d.prop_type(), d.prop_type()))
    assert_equal(expr_type(d, concrete, allowance_owner[].budget).node(), full_type.node())
    var use = dag_proof(d)
    var equation = use.use(actual.equation(), type_args=[d.prop_type(), d.prop_type()])
    var u = d.bound_var("u", d.prop_type())
    var v = d.bound_var("v", d.prop_type())
    assert_equal(equation.statement().node(), (concrete == dag_lambda(u, dag_lambda(v, u))).node())
    assert_equal(len(equation.axioms()), 0)

    var reordered = dag_definition(d, "reordered")
    var first_type = reordered.type_var("First")
    var second_type = reordered.type_var("Second")
    var value = reordered.var("value", second_type)
    _ = reordered.var("ignored", first_type)
    var result = reordered.finish(value)
    var number = d.declare_type("Number")
    var mixed = result.symbol([number, d.prop_type()])
    assert_equal(expr_type(d, mixed, allowance_owner[].budget).node(),
                 dag_arrow(d.prop_type(), dag_arrow(number, d.prop_type())).node())
    var all_unused = dag_definition(d, "all_unused")
    _ = all_unused.type_var("Extra")
    var closed = all_unused.finish(d.true_())
    assert_equal(len(closed.equation().type_params()), 1)
    assert_equal(closed.symbol([number]).format(), "all_unused")
    var bad = False
    try:
        _ = closed.symbol()
    except e:
        bad = e.kind == LibErrorKind.SHAPE
    assert_true(bad, "even an all-unused header requires all actual arguments")
    var class_header = d.class_("C")
    _ = class_header.type_var("c")
    var C = class_header.finish(d.true_())
    var sorted = dag_definition(d, "sorted")
    var sorted_type = sorted.type_var("Sorted", [C])
    var sorted_value = sorted.var("value", sorted_type)
    var sorted_identity = sorted.finish(sorted_value)
    assert_equal(sorted_identity.equation().type_params()[0].node(), sorted_type.node())
    var sorted_use = dag_proof(d)
    var argument = sorted_use.type_var("Argument", [C])
    _ = sorted_use.use(sorted_identity.equation(), type_args=[argument])
    _ = bank.committed()


def test_definition_explicit_unfold_full_partial_and_bare() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var dp = d.symbol("P", d.prop_type())
    var dq = d.symbol("Q", d.prop_type())
    var Number = s.declare_type("Number")
    var number = d.declare_type("Number")
    var old = s.definition("first")
    var new = dag_definition(d, "first")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var A = old.type_var("A")
    var a = new.type_var("A")
    var xy = old.vars("x y", A)
    var dxy = new.vars("x y", a)
    var expected = old.finish(xy[0])
    var definition = new.finish(dxy[0])
    var choose = expected.symbol([Number, s.prop_type()])
    var selected = definition.symbol([number, d.prop_type()])
    assert_equal(selected.node(), definition.symbol([d.prop_type(), d.prop_type()]).node(),
                 "distinct erased actuals share a kernel node but retain separate authored occurrences")
    var full = s.theorem("full", choose(P)(Q) == P)
    var dfull = dag_theorem(d, "full", selected(dp)(dq) == dp)
    assert_equal(dfull.lhs().unfold(definition).expression().format(), full.lhs().unfold(expected).expression().format())
    full.rfl()
    dfull.rfl()
    assert_equal(dfull.finish().format(), full.finish().format())

    var partial = s.theorem("partial")
    var dpartial = dag_theorem(d, "partial")
    var y = partial.prop("y")
    var dy = dpartial.prop("y")
    partial.goal(choose(y) == choose(y))
    dpartial.goal(selected(dy) == selected(dy))
    var old_left = partial.lhs().unfold(expected)
    var new_left = dpartial.lhs().unfold(definition)
    assert_equal(new_left.expression().format(), old_left.expression().format())
    assert_equal(new_left.expression().format(), "λy_1:Prop. y", "remaining parameters avoid capture")
    _ = partial.rhs().unfold(expected)
    _ = dpartial.rhs().unfold(definition)
    partial.rfl()
    dpartial.rfl()
    assert_equal(dpartial.finish().format(), partial.finish().format())

    var bare = s.theorem("bare", choose == choose)
    var dbare = dag_theorem(d, "bare", selected == selected)
    assert_equal(dbare.lhs().unfold(definition).expression().format(), bare.lhs().unfold(expected).expression().format())
    _ = bare.rhs().unfold(expected)
    _ = dbare.rhs().unfold(definition)
    bare.rfl()
    dbare.rfl()
    assert_equal(dbare.finish().format(), bare.finish().format())

    var ordered = s.definition("reordered")
    var dordered = dag_definition(d, "reordered")
    var First = ordered.type_var("First")
    var first = dordered.type_var("First")
    var Second = ordered.type_var("Second")
    var second = dordered.type_var("Second")
    _ = ordered.type_var("Unused")
    _ = dordered.type_var("Unused")
    var value = ordered.var("value", Second)
    var dvalue = dordered.var("value", second)
    _ = ordered.var("ignored", First)
    _ = dordered.var("ignored", first)
    var old_definition = ordered.finish(value)
    var new_definition = dordered.finish(dvalue)
    var n = s.symbol("n", Number)
    var dn = d.symbol("n", number)
    var old_symbol = old_definition.symbol([Number, s.prop_type(), arrow(Number, s.prop_type())])
    var new_symbol = new_definition.symbol([number, d.prop_type(), dag_arrow(number, d.prop_type())])
    var order_proof = s.theorem("ordered", old_symbol(P, n) == P)
    var dorder_proof = dag_theorem(d, "ordered", new_symbol(dp, dn) == dp)
    assert_equal(dorder_proof.lhs().unfold(new_definition).expression().format(),
                 order_proof.lhs().unfold(old_definition).expression().format())
    order_proof.rfl()
    dorder_proof.rfl()
    assert_equal(dorder_proof.finish().format(), order_proof.finish().format())
    _ = bank.committed()


def _unfold_supplied_lambda(later_beta: Bool) raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var old = s.definition("hold")
    var new = dag_definition(d, "hold")
    var f = old.var("f", arrow(s.prop_type(), s.prop_type()))
    var df = new.var("f", dag_arrow(d.prop_type(), d.prop_type()))
    if later_beta:
        _ = old.prop("ignored")
        _ = new.prop("ignored")
    var expected = old.finish(f)
    var definition = new.finish(df)
    var proof = s.theorem("supplied")
    var current = dag_theorem(d, "supplied")
    _ = proof.prop("y")
    _ = current.prop("y")
    # Reserve the destination header name before constructing a separate, closed syntax lambda with that spelling.
    var template = s.proof()
    var y = template.bound_var("y", s.prop_type())
    var dy = d.bound_var("y", d.prop_type())
    var argument = lambda_(y, y)
    var dargument = dag_lambda(dy, dy)
    assert_equal(argument.format(), "λy:Prop. y")
    assert_equal(dargument.format(), argument.format())
    var call = expected.symbol()(argument)
    var dcall = definition.symbol()(dargument)
    if later_beta:
        call = call(s.true_())
        dcall = dcall(d.true_())
    proof.goal(call == call)
    current.goal(dcall == dcall)
    var old_left = proof.lhs().unfold(expected)
    var new_left = current.lhs().unfold(definition)
    var wanted = String("λy_1:Prop. y_1") if later_beta else String("λy:Prop. y")
    assert_equal(old_left.expression().format(), wanted,
                 "a current argument is inserted untouched; a later beta revisits the prior argument")
    assert_equal(new_left.expression().format(), old_left.expression().format())
    assert_equal(argument.format(), "λy:Prop. y", "freshening never mutates the supplied syntax")
    assert_equal(dargument.format(), argument.format())
    _ = proof.rhs().unfold(expected)
    _ = current.rhs().unfold(definition)
    proof.rfl()
    current.rfl()
    var finished = current.finish()
    assert_equal(len(finished.axioms()), 0)
    assert_equal(finished.format(), proof.finish().format())
    _ = bank.committed()


def test_definition_unfold_current_lambda_argument() raises:
    _unfold_supplied_lambda(False)


def test_definition_unfold_previous_beta_lambda_argument() raises:
    _unfold_supplied_lambda(True)


def test_definition_unfold_trailing_lambda_argument() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var consume = s.symbol("consume", arrow(arrow(s.prop_type(), s.prop_type()), s.prop_type()))
    var dconsume = d.symbol("consume", dag_arrow(dag_arrow(d.prop_type(), d.prop_type()), d.prop_type()))
    var old = s.definition("alias")
    var new = dag_definition(d, "alias")
    var expected = old.finish(consume)
    var definition = new.finish(dconsume)
    var proof = s.theorem("trailing")
    var current = dag_theorem(d, "trailing")
    _ = proof.prop("y")
    _ = current.prop("y")
    var template = s.proof()
    var y = template.bound_var("y", s.prop_type())
    var dy = d.bound_var("y", d.prop_type())
    var argument = lambda_(y, y)
    var dargument = dag_lambda(dy, dy)
    var call = expected.symbol()(argument)
    var dcall = definition.symbol()(dargument)
    proof.goal(call == call)
    current.goal(dcall == dcall)
    var old_left = proof.lhs().unfold(expected)
    var new_left = current.lhs().unfold(definition)
    assert_equal(old_left.expression().format(), "consume(λy:Prop. y)")
    assert_equal(new_left.expression().format(), old_left.expression().format(),
                 "arguments appended to a non-lambda definition body retain their own binder names")
    assert_equal(new_left.expression().node(), dconsume(dargument).node())
    assert_equal(dargument.format(), "λy:Prop. y")
    _ = proof.rhs().unfold(expected)
    _ = current.rhs().unfold(definition)
    proof.rfl()
    current.rfl()
    var finished = current.finish()
    assert_equal(len(finished.axioms()), 0)
    assert_equal(finished.format(), proof.finish().format())
    _ = bank.committed()


def test_definition_all_unused_actual_substitution_and_unfold() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var Number = s.declare_type("Number")
    var number = d.declare_type("Number")
    var old = s.definition("truth")
    var new = dag_definition(d, "truth")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var expected = old.finish(s.true_())
    var definition = new.finish(d.true_())
    var left = expected.symbol([Number])
    var right = expected.symbol([s.prop_type()])
    var dleft = definition.symbol([number])
    var dright = definition.symbol([d.prop_type()])
    assert_equal(dleft.node(), dright.node())
    var same = s.theorem("same", left == right)
    var dsame = dag_theorem(d, "same", dleft == dright)
    assert_equal(dsame.lhs().unfold(definition).expression().format(), same.lhs().unfold(expected).expression().format())
    assert_equal(dsame.rhs().unfold(definition).expression().format(), same.rhs().unfold(expected).expression().format())
    same.rfl()
    dsame.rfl()
    assert_equal(dsame.finish().format(), same.finish().format())

    # Only the metadata changes when a theorem specializes this all-unused occurrence: its kernel arity is zero.
    var generic = s.theorem("generic")
    var dgeneric = dag_theorem(d, "generic")
    var A = generic.type_var("A")
    var a = dgeneric.type_var("A")
    generic.goal(expected.symbol([A]) == s.true_())
    dgeneric.goal(definition.symbol([a]) == d.true_())
    _ = generic.lhs().unfold(expected)
    _ = dgeneric.lhs().unfold(definition)
    generic.rfl()
    dgeneric.rfl()
    var theorem = generic.finish()
    var dtheorem = dgeneric.finish()
    var use = s.proof()
    var duse = dag_proof(d)
    var instance = use.use(theorem, type_args=[Number])
    var dinstance = duse.use(dtheorem, type_args=[number])
    assert_equal(dinstance.statement().format(), instance.statement().format())
    var reopened = s.theorem("specialized", instance.statement())
    var dreopened = dag_theorem(d, "specialized", dinstance.statement())
    assert_equal(dreopened.lhs().unfold(definition).expression().format(),
                 reopened.lhs().unfold(expected).expression().format())
    reopened.rfl()
    dreopened.rfl()
    assert_equal(dreopened.finish().format(), reopened.finish().format())
    _ = bank.committed()


def test_definition_erased_actual_validation() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var foreign_bank = DagBank()
    var foreign_writer = ArcPointer(foreign_bank.writer())
    checked_bank(foreign_bank, foreign_writer)
    var foreign_view = foreign_writer[].view()
    var foreign = Session._over(foreign_bank, foreign_view, 0, foreign_view.top(), work=10000000)
    var other = Session(work=10000000)
    var old = s.definition("truth")
    var new = dag_definition(d, "truth")
    _ = old.type_var("UnusedA")
    _ = old.type_var("UnusedB")
    _ = new.type_var("UnusedA")
    _ = new.type_var("UnusedB")
    var expected = old.finish(s.true_())
    var definition = new.finish(d.true_())
    var first = s.proof()
    var second = s.proof()
    var dfirst = dag_proof(d)
    var dsecond = dag_proof(d)
    var A = first.type_var("A")
    var B = second.type_var("B")
    var a = dfirst.type_var("A")
    var b = dsecond.type_var("B")
    for operation in range(2):
        var wanted = LibErrorKind.WRONG_KERNEL if operation == 0 else LibErrorKind.SHAPE
        var refused = False
        try:
            if operation == 0:
                _ = expected.symbol([other.prop_type(), s.prop_type()])
            else:
                _ = expected.symbol([A, B])
        except e:
            refused = e.kind == wanted
        assert_true(refused)
        var rows = _rows(d)
        refused = False
        try:
            if operation == 0:
                _ = definition.symbol([foreign.prop_type(), d.prop_type()])
            else:
                _ = definition.symbol([a, b])
        except e:
            refused = e.kind == wanted
        assert_true(refused, "erased actuals retain owner and compatible rigid-scope validation")
        assert_equal(_rows(d), rows)
    var orphan = expected.symbol([A, A])
    var dorphan = definition.symbol([a, a])
    var valid = expected.symbol([s.prop_type(), s.prop_type()])
    var dvalid = definition.symbol([d.prop_type(), d.prop_type()])
    assert_true(orphan.same_as(valid))
    assert_equal(dorphan.node(), dvalid.node(), "same-node occurrences retain independent erased actual metadata")
    var target = s.theorem("foreign_rigid")
    var dtarget = dag_theorem(d, "foreign_rigid")
    var old_goal = orphan == s.true_()
    var new_goal = dorphan == d.true_()
    var rows = _rows(d)
    var refused = False
    try:
        target.goal(old_goal)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    refused = False
    try:
        dtarget.goal(new_goal)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an erased actual cannot escape its owning proof header through the definition node")
    assert_equal(_rows(d), rows)
    target.goal(valid == s.true_())
    dtarget.goal(dvalid == d.true_())
    _ = target.lhs().unfold(expected)
    _ = dtarget.lhs().unfold(definition)
    target.rfl()
    dtarget.rfl()
    assert_equal(dtarget.finish().format(), target.finish().format())
    _ = foreign_bank.committed()
    _ = bank.committed()


def test_definition_retained_instance_expression_unfold() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var old = s.definition("truth")
    var new = dag_definition(d, "truth")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var expected = old.finish(s.true_())
    var definition = new.finish(d.true_())
    var transaction = s.transaction()
    var dtransaction = d.transaction()
    var Child = s.declare_type("Child")
    var child = d.declare_type("Child")
    var original = expected.symbol([Child])
    var doriginal = definition.symbol([child])
    var retained = transaction.commit(expressions=[original]).expressions()[0]
    var dretained = dtransaction.commit(exprs=[doriginal]).expressions()[0]
    var proof = s.theorem("retained", retained == s.true_())
    var dproof = dag_theorem(d, "retained", dretained == d.true_())
    assert_equal(dproof.lhs().unfold(definition).expression().format(), proof.lhs().unfold(expected).expression().format())
    proof.rfl()
    dproof.rfl()
    assert_equal(dproof.finish().format(), proof.finish().format())
    var refused = False
    try:
        _ = original.same_as(retained)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the old original instance is stale after expression retention")
    refused = False
    try:
        _ = doriginal.node()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the new original instance retains its documented stale-handle kind")

    transaction = s.transaction()
    dtransaction = d.transaction()
    var Gone = s.declare_type("Gone")
    var gone = d.declare_type("Gone")
    var dropped = expected.symbol([Gone])
    var ddropped = definition.symbol([gone])
    transaction.discard()
    dtransaction.discard()
    refused = False
    try:
        _ = dropped.same_as(retained)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    refused = False
    try:
        _ = ddropped.node()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "discard expires an occurrence even when its kernel node predates the transaction")
    refused = False
    try:
        _ = expected.symbol([Gone])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the old symbol path certifies every actual through the kernel, including unused ones")
    var rows = _rows(d)
    refused = False
    try:
        _ = definition.symbol([gone])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "even an erased actual must remain live")
    assert_equal(_rows(d), rows)
    _ = bank.committed()


def test_definition_direct_call_arities() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var R = s.prop("R")
    var S = s.prop("S")
    var T = s.prop("T")
    var dp = d.symbol("P", d.prop_type())
    var dq = d.symbol("Q", d.prop_type())
    var dr = d.symbol("R", d.prop_type())
    var ds = d.symbol("S", d.prop_type())
    var dt = d.symbol("T", d.prop_type())
    var old = s.definition("five", transparent=False)
    var new = dag_definition(d, "five", transparent=False)
    var parameters = old.props("u v w x y")
    var current = new.props("u v w x y")
    var expected = old.finish(parameters[0] & (parameters[1] & (parameters[2] & (parameters[3] & parameters[4]))))
    var definition = new.finish(current[0] & (current[1] & (current[2] & (current[3] & current[4]))))
    var zero = definition()
    assert_equal(zero.node(), definition.symbol().node())
    assert_equal(zero.format(), expected().format())
    var partial = definition(dp, dq)
    assert_equal(partial.format(), expected(P, Q).format())
    assert_equal(definition(dp, dq, dr).format(), expected(P, Q, R).format())
    var full = definition(dp, dq, dr, ds, dt)
    assert_equal(full.format(), expected(P, Q, R, S, T).format(), "the variadic call retains all five operands")
    var allowance_owner = d._state.copy()
    var prop = d.prop_type()
    assert_equal(expr_type(d, partial, allowance_owner[].budget).node(),
                 dag_arrow(prop, dag_arrow(prop, dag_arrow(prop, prop))).node())
    assert_equal(expr_type(d, full, allowance_owner[].budget).node(), prop.node())
    var expanded = dp & (dq & (dr & (ds & dt)))
    assert_true(full.node() != expanded.node(), "calling a definition does not unfold its body")
    var proof = dag_theorem(d, "full_call", full == expanded)
    _ = proof.lhs().unfold(definition)
    proof.rfl()
    assert_equal(len(proof.finish().axioms()), 0)
    var rows = _rows(d)
    var refused = False
    try:
        _ = expected(P, Q, R, S, T, P)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    refused = False
    try:
        _ = definition(dp, dq, dr, ds, dt, dp)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "overapplication retains the checked application's type refusal")
    assert_equal(_rows(d), rows)
    assert_equal(definition(dp, dq, dr, ds, dt).node(), full.node())
    var alias_header = dag_definition(d, "alias")
    var nullary = alias_header.finish(dp)
    assert_equal(nullary().node(), nullary.symbol().node(), "zero arguments also preserve a non-function symbol")
    _ = bank.committed()


def test_definition_direct_call_generic_refusal() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var truth = d.true_()
    var old_truth = s.true_()
    for all_unused in range(2):
        var name = String("generic", all_unused)
        var old = s.definition(name)
        var new = dag_definition(d, name)
        var A = old.type_var("A")
        var a = new.type_var("A")
        var body = truth
        var old_body = old_truth
        if all_unused == 0:
            body = new.var("x", a)
            old_body = old.var("x", A)
        var expected = old.finish(old_body)
        var definition = new.finish(body)
        for arity in range(2):
            var rows = _rows(d)
            var refused = False
            try:
                if arity:
                    _ = expected(old_truth)
                else:
                    _ = expected()
            except e:
                refused = e.kind == LibErrorKind.SHAPE
            assert_true(refused)
            refused = False
            try:
                if arity:
                    _ = definition(truth)
                else:
                    _ = definition()
            except e:
                refused = e.kind == LibErrorKind.SHAPE
            assert_true(refused, "explicit generic and all-unused headers require prior type specialization")
            assert_equal(_rows(d), rows)
        var specialized = definition.symbol([d.prop_type()])
        if all_unused == 0:
            assert_equal(specialized(truth).format(), expected.symbol([s.prop_type()])(old_truth).format())
        else:
            assert_equal(specialized.format(), expected.symbol([s.prop_type()]).format())
    _ = bank.committed()


def test_definition_direct_call_handle_refusals() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var other_bank = DagBank()
    var other_writer = ArcPointer(other_bank.writer())
    checked_bank(other_bank, other_writer)
    var other_view = other_writer[].view()
    var foreign = Session._over(other_bank, other_view, 0, other_view.top(), work=10000000)
    var truth = d.true_()
    var foreign_truth = foreign.true_()
    var header = dag_definition(d, "pair")
    var parameters = header.props("p q")
    var pair = header.finish(parameters[0] & parameters[1])
    var foreign_header = dag_definition(foreign, "pair")
    var foreign_parameters = foreign_header.props("p q")
    var foreign_pair = foreign_header.finish(foreign_parameters[0] & foreign_parameters[1])
    for operation in range(2):
        var rows = _rows(d)
        var foreign_rows = _rows(foreign)
        var refused = False
        try:
            if operation:
                _ = foreign_pair(truth, foreign_truth)
            else:
                _ = pair(truth, foreign_truth)
        except e:
            refused = e.kind == LibErrorKind.WRONG_KERNEL
        assert_true(refused, "the definition and every argument must belong to one session")
        assert_equal(_rows(d), rows)
        assert_equal(_rows(foreign), foreign_rows)
    var tx = d.transaction()
    var stale = d.symbol("temporary", d.prop_type())
    tx.discard()
    var rows = _rows(d)
    var refused = False
    try:
        _ = pair(truth, stale)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a stale later argument cannot be hidden by a valid first argument")
    assert_equal(_rows(d), rows)
    var scalar = d.declare_type("Scalar")
    var wrong_type = d.symbol("scalar", scalar)
    rows = _rows(d)
    refused = False
    try:
        _ = pair(truth, wrong_type)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var valid = pair(truth, truth)
    var proof = dag_theorem(d, "retry_call", valid == (truth & truth))
    _ = proof.lhs().unfold(pair)
    proof.rfl()
    _ = proof.finish()
    _ = other_bank.committed()
    _ = bank.committed()


def test_definition_authored_scope_and_retry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var early = dag_definition(d, "early")
    var q = d.symbol("Later", d.prop_type())
    var b = d.bound_var("ignored", d.prop_type())
    var erased = dag_lambda(b, p)(q)
    assert_equal(erased.node(), p.node(), "the later argument is canonically erased")
    for supplied in [q, erased]:
        var rows = _rows(d)
        var refused = False
        try:
            _ = early.finish(supplied)
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "every authored global must lie in the captured theory")
        assert_equal(_rows(d), rows)
        assert_true(not early._header._state[].finished)
    _ = early.finish(p)

    var local = dag_proof(d)
    var x = local.prop("local")
    var candidate = dag_definition(d, "candidate")
    var hidden_local = dag_lambda(b, p)(x)
    var mixed_binding = (dag_lambda(x, x) == dag_lambda(x, x)) & (x == x)
    for supplied in [x, hidden_local, mixed_binding]:
        var rows = _rows(d)
        var refused = False
        try:
            _ = candidate.finish(supplied)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "an erased or separately bound occurrence cannot hide a free foreign local")
        assert_equal(_rows(d), rows)
    _ = candidate.finish(p)
    var abstract = dag_proof(d)
    var alien = abstract.type_var("Alien")
    var z = d.bound_var("z", alien)
    var own = dag_definition(d, "own")
    var invisible_type = dag_lambda(z, p)
    var rows = _rows(d)
    var refused = False
    try:
        _ = own.finish(invisible_type)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "bound variables still carry their owner's rigid type scope")
    assert_equal(_rows(d), rows)
    _ = own.finish(p)

    var hidden = dag_definition(d, "hidden_type")
    var T = hidden.type_var("T")
    var t = d.bound_var("t", T)
    var id = dag_lambda(t, t)
    var body_only = id == id
    rows = _rows(d)
    refused = False
    try:
        _ = hidden.finish(body_only)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the kernel still forbids body-only type parameters")
    assert_equal(_rows(d), rows)
    var parameter = hidden.var("item", T)
    _ = hidden.finish(parameter)
    _ = bank.committed()


def test_definition_foreign_stale_and_publication_failures() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var other_bank = DagBank()
    var other_writer = ArcPointer(other_bank.writer())
    checked_bank(other_bank, other_writer)
    var other_view = other_writer[].view()
    var foreign = Session._over(other_bank, other_view, 0, other_view.top(), work=10000000)
    var builder = dag_definition(d, "candidate")
    var rows = _rows(d)
    var refused = False
    try:
        _ = builder.finish(foreign.true_())
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var tx = d.transaction()
    var stale = d.symbol("temporary", d.prop_type())
    tx.discard()
    rows = _rows(d)
    refused = False
    try:
        _ = builder.finish(stale)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var T = d.type_var("plain")
    var x = d.bound_var("x", T)
    var unbound_type = dag_lambda(x, x)
    rows = _rows(d)
    refused = False
    try:
        _ = builder.finish(unbound_type)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a present empty header cannot infer an undeclared parameter")
    assert_equal(_rows(d), rows)
    _ = builder.finish(d.true_())
    var duplicate = dag_definition(d, "duplicate")
    _ = d.symbol("duplicate", d.prop_type())
    rows = _rows(d)
    refused = False
    try:
        _ = duplicate.finish(d.true_())
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the current session's occupied-name mapping is preserved")
    assert_equal(_rows(d), rows)
    assert_true(not duplicate._header._state[].finished)
    _ = other_bank.committed()
    _ = bank.committed()


def test_definition_captured_canonical_signature() raises:
    """Acceptance blocker until session expressions retain their authored canonical signature."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var T = s.declare_type("T")
    var t = d.declare_type("T")
    var add = s.symbol("add", arrow(T, arrow(T, T)))
    var da = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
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
    var dassoc = d.axiom("assoc", forall(dx, forall(dy, forall(dz, da(da(dx, dy), dz) == da(dx, da(dy, dz))))))
    var dcomm = d.axiom("comm", forall(dx, forall(dy, da(dx, dy) == da(dy, dx))))
    var dunit = d.axiom("unit", forall(dx, da(dzero, dx) == dx))
    var old = s.definition("captured")
    var new = dag_definition(d, "captured")
    var ordinary = s.definition("ordinary_control")
    var dordinary = dag_definition(d, "ordinary_control")
    _ = s.symbol("unrelated", T)
    _ = d.symbol("unrelated", t)
    assert_equal(dordinary.finish(dvalue).equation().format(), ordinary.finish(value).equation().format(),
                 "an unrelated later declaration does not invalidate an earlier-authored body")
    _ = s.acu_operator(add, zero, assoc, comm, unit)
    _ = d.acu_operator(da, dzero, dassoc, dcomm, dunit)
    var fresh = add(zero, value)
    var dfresh = da(dzero, dvalue)
    assert_equal(dfresh.node(), dvalue.node(), "the new canonical signature erases the registered unit")
    var refused = False
    try:
        _ = old.finish(fresh)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the old builder refuses a body authored under a later canonical signature")
    var rows = _rows(d)
    refused = False
    try:
        _ = new.finish(dfresh)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "preserve the old refusal even though every global head predates the builder")
    assert_equal(_rows(d), rows)
    assert_true(not new._header._state[].finished)
    assert_equal(new.finish(dvalue).equation().format(), old.finish(value).equation().format(),
                 "the same header retries with its earlier-authored body")
    var reopened = dag_definition(d, "fresh_signature")
    _ = reopened.finish(dfresh)
    _ = bank.committed()


def _escaped_definition() raises -> Tuple[Definition, Expr]:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var private_session = Session._over(bank, view, 0, view.top(), work=10000000)
    var header = dag_definition(private_session, "escaped")
    var truth = private_session.true_()
    return (header.finish(truth), truth)


def test_definition_handle_lifetime() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var escaped = _escaped_definition()
    var copy = escaped[0]
    assert_equal(copy.equation().statement_node(), (copy.symbol() == escaped[1]).node())
    var tx = d.transaction()
    var header = dag_definition(d, "ephemeral")
    var expired = header.finish(d.false_())
    var declaration = expired._decl
    tx.discard()
    var replacement = dag_definition(d, "ephemeral")
    var current = replacement.finish(d.false_())
    assert_equal(current._decl, declaration, "exercise row reuse as well as name reuse")
    for operation in range(3):
        var refused = False
        try:
            if operation == 0:
                _ = expired.equation()
            elif operation == 1:
                _ = expired.symbol()
            else:
                _ = expired()
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "an old Definition never resolves a replacement by name")
    tx = d.transaction()
    var retained_header = dag_definition(d, "equation_retained")
    _ = retained_header.type_var("Unused")
    var inside = retained_header.finish(d.true_())
    var retained = tx.commit(facts=[inside.equation()]).facts()[0]
    assert_equal(len(retained.type_params()), 1)
    var proof = dag_proof(d)
    assert_equal(len(proof.use(retained, type_args=[d.prop_type()]).axioms()), 0)
    var refused = False
    try:
        _ = inside.equation()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "retaining the equation does not renew the original Definition handle")
    _ = bank.committed()


def _expired_definitions(old: List[Definition], new: List[Definition]) raises:
    assert_equal(len(old), len(new))
    for i in range(len(old)):
        var refused = False
        try:
            _ = old[i].equation().format()
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "old Definition equations expire with their transaction")
        refused = False
        try:
            _ = new[i].equation().format()
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "new Definition handles require the retained replacement")


def test_definition_nested_typed_retention() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var outer = s.transaction()
    var douter = d.transaction()
    var Number = s.declare_type("Number")
    var number = d.declare_type("Number")
    var n = s.symbol("n", Number)
    var dn = d.symbol("n", number)
    var P = s.prop("P")
    var dp = d.symbol("P", d.prop_type())
    var inner = s.transaction()
    var dinner = d.transaction()

    var old = s.definition("opaque", transparent=False)
    var new = dag_definition(d, "opaque", transparent=False)
    var p = old.prop("p")
    var q = new.prop("p")
    var opaque = old.finish(p & p)
    var dopaque = new.finish(q & q)
    old = s.definition("choose", transparent=False)
    new = dag_definition(d, "choose", transparent=False)
    var First = old.type_var("First")
    var first = new.type_var("First")
    var Second = old.type_var("Second")
    var second = new.type_var("Second")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var value = old.var("value", Second)
    var dvalue = new.var("value", second)
    _ = old.var("ignored", First)
    _ = new.var("ignored", first)
    var choose = old.finish(value)
    var dchoose = new.finish(dvalue)
    old = s.definition("truth", transparent=False)
    new = dag_definition(d, "truth", transparent=False)
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    _ = old.type_var("AlsoUnused")
    _ = new.type_var("AlsoUnused")
    var truth = old.finish(s.true_())
    var dtruth = new.finish(d.true_())
    # Requested order differs from declaration order. The two closes must preserve it and each full header.
    var kept = inner.commit(definitions=[truth, choose, opaque]).definitions()
    var dkept = dinner.commit(definitions=[dtruth, dchoose, dopaque]).definitions().copy()
    _expired_definitions([opaque, choose, truth], [dopaque, dchoose, dtruth])
    for generation in range(2):
        assert_equal(len(kept), 3)
        assert_equal(len(dkept), 3)
        for i in range(3):
            assert_equal(dkept[i].equation().format(), kept[i].equation().format())
        var params = dkept[1].equation().type_params()
        assert_equal(len(params), 3)
        assert_equal(params[0].format(), "First")
        assert_equal(params[1].format(), "Second")
        assert_equal(params[2].format(), "Unused")
        params = dkept[0].equation().type_params()
        assert_equal(len(params), 2)
        assert_equal(params[0].format(), "Unused")
        assert_equal(params[1].format(), "AlsoUnused")
        assert_equal(dkept[2](dp).format(), "opaque(P)", "retention does not make an opaque call unfold")
        var proof = s.theorem(String("opaque_retained", generation), kept[2](P) == (P & P))
        var dproof = dag_theorem(d, String("opaque_retained", generation), dkept[2](dp) == (dp & dp))
        assert_equal(dproof.lhs().unfold(dkept[2]).expression().format(),
                     proof.lhs().unfold(kept[2]).expression().format())
        proof.rfl()
        dproof.rfl()
        assert_equal(dproof.finish().format(), proof.finish().format())

        # Stored occurrence order is Second/First; retained explicit actuals remain First/Second/Unused.
        var chosen = kept[1].symbol([Number, s.prop_type(), arrow(Number, s.prop_type())])(P)(n)
        var dchosen = dkept[1].symbol([number, d.prop_type(), dag_arrow(number, d.prop_type())])(dp)(dn)
        proof = s.theorem(String("choose_retained", generation), chosen == P)
        dproof = dag_theorem(d, String("choose_retained", generation), dchosen == dp)
        assert_equal(dproof.lhs().unfold(dkept[1]).expression().format(), "P")
        assert_equal(proof.lhs().unfold(kept[1]).expression().format(), "P")
        proof.rfl()
        dproof.rfl()
        assert_equal(dproof.finish().format(), proof.finish().format())
        var unused = kept[0].symbol([Number, s.prop_type()])
        var dunused = dkept[0].symbol([number, d.prop_type()])
        assert_equal(dunused.format(), "truth")
        proof = s.theorem(String("truth_retained", generation), unused == s.true_())
        dproof = dag_theorem(d, String("truth_retained", generation), dunused == d.true_())
        _ = proof.lhs().unfold(kept[0])
        _ = dproof.lhs().unfold(dkept[0])
        proof.rfl()
        dproof.rfl()
        var old_fact = proof.finish()
        var fact = dproof.finish()
        assert_equal(fact.format(), old_fact.format())
        assert_equal(len(fact.axioms()), 0)
        if generation == 0:
            var next = outer.commit(expressions=[P, n], types=[Number], definitions=kept)
            var dnext = douter.commit(exprs=[dp, dn], types=[number], definitions=dkept)
            _expired_definitions(kept, dkept)
            kept = next.definitions()
            dkept = dnext.definitions().copy()
            P = next.expressions()[0]
            n = next.expressions()[1]
            Number = next.types()[0]
            dp = dnext.expressions()[0]
            dn = dnext.expressions()[1]
            number = dnext.types()[0]
    _expired_definitions([opaque, choose, truth], [dopaque, dchoose, dtruth])
    _ = bank.committed()


def test_definition_retention_late_invalid_entry_and_retry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var P = s.prop("P")
    var dp = d.symbol("P", d.prop_type())
    var remote = Session(work=10000000)
    var dremote = Session._over(bank, view, 0, view.top(), work=10000000)
    var foreign_header = remote.definition("foreign")
    var dforeign_header = dag_definition(dremote, "foreign")
    var foreign = foreign_header.finish(remote.true_())
    var dforeign = dforeign_header.finish(dremote.true_())
    var transaction = s.transaction()
    var dtransaction = d.transaction()
    var old = s.definition("identity")
    var new = dag_definition(d, "identity")
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var A = old.type_var("A")
    var a = new.type_var("A")
    var x = old.var("x", A)
    var dx = new.var("x", a)
    var identity = old.finish(x)
    var didentity = new.finish(dx)
    var discarded = s.transaction()
    var ddiscarded = d.transaction()
    old = s.definition("replacement")
    new = dag_definition(d, "replacement")
    var stale = old.finish(s.false_())
    var dstale = new.finish(d.false_())
    discarded.discard()
    ddiscarded.discard()
    old = s.definition("replacement")
    new = dag_definition(d, "replacement")
    var replacement = old.finish(s.true_())
    var dreplacement = new.finish(d.true_())
    assert_equal(dreplacement._decl, dstale._decl, "the invalid handle shares a live replacement's name and row")
    for invalid in range(2):
        var bad = stale if invalid == 0 else foreign
        var dbad = dstale if invalid == 0 else dforeign
        var old_rows = _rows(s)
        var old_theory = s._state[].engine.theory
        var old_epoch = s._state[].epoch
        var old_names = len(s._state[].tables.names)
        var old_metadata = s._state[].tables.header_params.size()
        var rows = _rows(d)
        var theory = d._state[].engine.theory
        var epoch = d._state[].epoch
        var names = len(d._state[].tables.names)
        var metadata = d._state[].tables.header_params.size()
        var refused = False
        try:
            _ = transaction.commit(definitions=[identity, bad])
        except e:
            refused = e.kind == (LibErrorKind.KERNEL if invalid == 0 else LibErrorKind.WRONG_KERNEL)
        assert_true(refused, "old retention rejects the second entry before closing the transaction")
        refused = False
        try:
            _ = dtransaction.commit(definitions=[didentity, dbad])
        except e:
            refused = e.kind == (LibErrorKind.KERNEL if invalid == 0 else LibErrorKind.WRONG_KERNEL)
        assert_true(refused, "typed retention validates every requested definition before committing")
        assert_equal(_rows(s), old_rows)
        assert_equal(s._state[].engine.theory, old_theory)
        assert_equal(s._state[].epoch, old_epoch)
        assert_equal(len(s._state[].tables.names), old_names)
        assert_equal(s._state[].tables.header_params.size(), old_metadata)
        assert_equal(len(s._state[].scopes), 1)
        assert_equal(_rows(d), rows)
        assert_equal(d._state[].engine.theory, theory)
        assert_equal(d._state[].epoch, epoch)
        assert_equal(len(d._state[].tables.names), names)
        assert_equal(d._state[].tables.header_params.size(), metadata)
        assert_equal(len(d._state[].scopes), 1)
        assert_equal(didentity.equation().format(), identity.equation().format())
    var kept = transaction.commit(definitions=[replacement, identity]).definitions()
    var dkept = dtransaction.commit(definitions=[dreplacement, didentity]).definitions().copy()
    _expired_definitions([replacement, identity], [dreplacement, didentity])
    _expired_definitions([stale], [dstale])
    var proof = s.theorem("retried_identity", kept[1].symbol([s.prop_type(), s.prop_type()])(P) == P)
    var dproof = dag_theorem(d, "retried_identity", dkept[1].symbol([d.prop_type(), d.prop_type()])(dp) == dp)
    _ = proof.lhs().unfold(kept[1])
    _ = dproof.lhs().unfold(dkept[1])
    proof.rfl()
    dproof.rfl()
    assert_equal(dproof.finish().format(), proof.finish().format())
    proof = s.theorem("retried_replacement", kept[0]() == s.true_())
    dproof = dag_theorem(d, "retried_replacement", dkept[0]() == d.true_())
    _ = proof.lhs().unfold(kept[0])
    _ = dproof.lhs().unfold(dkept[0])
    proof.rfl()
    dproof.rfl()
    assert_equal(dproof.finish().format(), proof.finish().format())
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
