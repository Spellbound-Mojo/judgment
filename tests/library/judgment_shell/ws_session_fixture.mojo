"""Checked-core setup and header inspection shared by the session tests."""
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_snapshots import Snapshot, _snapshot
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Class
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _core() raises -> Snapshot:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    return _snapshot(bank^, w, 0, core_end)


def _decls_above_core(d: Session) raises -> Int:
    ref st = d._state[]
    var v = st.ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL]) - Int(v.counts_at(st.core_end)[T_DECL])


def _type_names(params: List[TypeExpr]) raises -> String:
    var result = String()
    for p in params:
        result += p.format() + ";"
    return result


def _class(d: Session, name: String) raises -> Class:
    var cb = d.class_(name)
    _ = cb.type_var(String("a_", name))
    return cb.finish(d.true_())
