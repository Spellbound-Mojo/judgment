"""Checked opening and equality closure for authored lambda and quantifier bodies."""
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_state import _OP_EXISTS, _OP_FORALL, _begin, _undone
from ._ws_rows import _arrow_node, _atom_row, _core_constant, _node_type, _settle
from ._ws_handles import Expr, Frame, Step, _run_expr
from .ws_session import Session
from ._dag_equalities import abstract_equality, apply_equalities, dag_equality
from ._dag_proof_state import _DagProofState, _open_universal


def _binder_name(proof: ArcPointer[_DagProofState], entry: Int, original: String,
                 active: List[String]) raises LibError -> String:
    # The name excludes syntax-variable reservations but includes captured and enclosing names.
    var suffix = 0
    proof[]._charge(UInt64(original.byte_length()))
    var name = original.copy()
    while True:
        proof[]._charge(UInt64(name.byte_length()) + 1)
        var taken = name in proof[].names
        for current in active:
            proof[]._charge(UInt64(name.byte_length()) + 1)
            taken = taken or name == current
        for local in proof[].local_names:
            proof[]._charge(UInt64(name.byte_length()) + 1)
            if name == local[1]:
                taken = taken or proof[]._reaches(entry, local[0])
        taken = taken or proof[]._declared(name)
        if not taken:
            return name^
        if suffix == Int.MAX:
            raise LibError(LibErrorKind.LIMIT, "binder name capacity exhausted")
        suffix += 1
        proof[]._charge(UInt64(original.byte_length()) + 21)
        name = String(original, "_", suffix)


def _freshen_binder_names(proof: ArcPointer[_DagProofState], entry: Int,
                         expression: Expr, opening_name: String) raises LibError -> Expr:
    # Only authored display rows change: each copied row retains its checked node and local identity. The mapping
    # distinguishes nested binding scopes even when canonicalization erases an occurrence from the kernel term.
    ref st = proof[].session[]
    st.fmt_charge(UInt64(opening_name.byte_length()) + 1)
    var pending: List[Tuple[Int, Int, Int]] = [(expression._row, 0, -1)]
    var results = List[Int]()
    var bindings = List[Tuple[UInt32, Int]]()
    var names: List[String] = [opening_name]
    # Scope ids follow binder entry order and include both renaming and active-name environments.
    var scopes: List[Int] = [0]
    var next_scope = 0
    var memo = Dict[Tuple[Int, Int], Int]()
    while len(pending):
        st.fmt_charge(1)
        var event = pending.pop()
        var row = event[0]
        var form = st.syntax[row].form
        if event[1] == 2:
            var body = results.pop()
            _ = bindings.pop()
            _ = names.pop()
            _ = scopes.pop()
            st.fmt_charge(UInt64(st.syntax[row].label.byte_length()) + 2)
            var result = row
            if st.syntax[row].binder != event[2] or st.syntax[row].args[0] != body:
                var copied = st.syntax[row].copy()
                copied.binder = event[2]
                copied.args[0] = body
                st.syntax.append(copied^)
                result = len(st.syntax) - 1
            memo[(row, scopes[len(scopes) - 1])] = result
            results.append(result)
        elif event[1] == 1:
            var count = len(st.syntax[row].args)
            var base = len(results) - count
            var has_function = st.syntax[row].function >= 0
            st.fmt_charge(UInt64(count) + UInt64(st.syntax[row].label.byte_length()) + 1)
            var copied = st.syntax[row].copy()
            var changed = False
            for i in range(count):
                changed = changed or copied.args[i] != results[base + i]
                copied.args[i] = results[base + i]
            if has_function:
                changed = changed or copied.function != results[base - 1]
                copied.function = results[base - 1]
                count += 1
            for _ in range(count):
                _ = results.pop()
            var result = row
            if changed:
                st.syntax.append(copied^)
                result = len(st.syntax) - 1
            memo[(row, scopes[len(scopes) - 1])] = result
            results.append(result)
        elif (row, scopes[len(scopes) - 1]) in memo:
            results.append(memo.get((row, scopes[len(scopes) - 1])).value())
        elif form == 0:
            var replacement = row
            for offset in range(len(bindings)):
                st.fmt_charge(1)
                var binding = bindings[len(bindings) - offset - 1]
                if st.syntax[row].node == binding[0]:
                    replacement = binding[1]
                    break
            memo[(row, scopes[len(scopes) - 1])] = replacement
            results.append(replacement)
        elif form == 3 or form == 4 or form == 7:
            var binder = st.syntax[row].binder
            var name = _binder_name(proof, entry, st.syntax[binder].label, names)
            st.fmt_charge(UInt64(name.byte_length()) + UInt64(st.syntax[binder].label.byte_length()) + 3)
            var fresh = binder
            if st.syntax[binder].label != name:
                var variable = st.syntax[binder].copy()
                variable.label = name.copy()
                st.syntax.append(variable^)
                fresh = len(st.syntax) - 1
            if next_scope == Int.MAX:
                raise LibError(LibErrorKind.LIMIT, "binder scope capacity exhausted")
            next_scope += 1
            scopes.append(next_scope)
            bindings.append((st.syntax[binder].node, fresh))
            names.append(name^)
            pending.append((row, 2, fresh))
            pending.append((st.syntax[row].args[0], 0, -1))
        else:
            var count = len(st.syntax[row].args)
            st.fmt_charge(UInt64(count) + 2)
            pending.append((row, 1, -1))
            for offset in range(count):
                pending.append((st.syntax[row].args[count - offset - 1], 0, -1))
            if st.syntax[row].function >= 0:
                pending.append((st.syntax[row].function, 0, -1))
    return Expr(proof[].session, st.epoch, results[0])


def _open_binder_body(d: Session, frame: Frame, name: String,
                     selected: Expr) raises LibError -> Tuple[Frame, Expr, Expr]:
    # Preserve authored structure and independently check substitution against beta application.
    d.require_expression_signature(frame, selected)
    d._state[].fmt_charge(UInt64(selected._state[].syntax[selected._row].label.byte_length()) + 2)
    var row = selected._state[].syntax[selected._row].copy()
    if row.form != 3 and row.form != 4 and row.form != 7:
        raise LibError(LibErrorKind.SHAPE, "under requires a selected lambda or quantifier")
    var opened = _open_universal(d, frame, name, selected)
    var original_variable = Expr(selected._state, selected._generation, row.binder)
    var original_body = Expr(selected._state, selected._generation, row.args[0])
    var function = d.lambda_at(frame, original_variable, original_body)
    var expected = d.apply_at(opened[0], function, [opened[1]])
    if expected.node() != opened[2].node():
        raise LibError(LibErrorKind.SHAPE, "opened body differs from checked binder application")
    return opened


def _close_binder_body(d: Session, parent: Frame, binder: Frame, selected: Expr,
                      variable: Expr, input: Expr, output: Expr,
                      evidence: Step) raises LibError -> Tuple[Expr, Step]:
    # The equality helpers preserve used premises even when the kernel canonicalizes an equation to True.
    d.require_expression_signature(parent, selected)
    d.require_expression_signature(binder, variable)
    d.require_expression_signature(binder, output)
    var signature = d._site_signature(parent)
    var equality = abstract_equality(d, binder, dag_equality(d, input, output, evidence))
    var form = d._state[].syntax[selected._row].form
    var replacement = equality.right
    if form != 4:
        replacement = _run_expr(d._state, _OP_FORALL if form == 3 else _OP_EXISTS, output._row, [],
                                String("∀" if form == 3 else "∃"), variable._row, signature)
        var function_node = equality.left.node()
        var selected_node = selected.node()
        ref st = d._state[]
        _begin(st)
        var marks = d._marks()
        var head: Expr
        try:
            var kind = _arrow_node(st, _node_type(st, function_node, signature),
                                   _node_type(st, selected_node, signature))
            var node = _core_constant(st, "Data.Bool.!" if form == 3 else "Data.Bool.?", kind, signature)
            var row = _atom_row(st, node, "forall" if form == 3 else "exists", signature=signature)
            _settle(st)
            head = Expr(d._state, st.epoch, row)
        except e:
            raise _undone(st, marks, e, String("binder congruence: ", e))
        var reflexive = dag_equality(d, head, head, d.eq_refl(parent, head))
        # Separate pointer origins keep the call legal; both references still debit the same stored allowance.
        var allowance_owner = d._state.copy()
        equality = apply_equalities(d, parent, reflexive, [equality], allowance_owner[].budget)
    var result = d.convert(equality.proof, d.equal_at(parent, selected, replacement))
    d._require_step_scope(result, parent)
    return (replacement, result)
