"""A session over the core and the classical profile, with row and file helpers, shared by the article tests."""
from std.memory import ArcPointer
from std.testing import assert_equal
from termbank import Budget
from termbank.dag import CtxId, DagBank, DagView, DagWriter, DeclId, DSetId, HSetId, NodeId, T_DECL, TheoryId
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store._check_dag import _check_all
from judgment_store._construction_dag import _DagConstruction
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories


def classical_engine(mut bank: DagBank, w: ArcPointer[DagWriter]) raises -> _DagConstruction:
    """A Store construction engine over the checked classical profile, for direct writer fixtures."""
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var engine = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), PROFILE_CLASSICAL, budget)
    _st9_decide_theories(bank)
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "the profile checks")
    return engine^


def classical_session(mut bank: DagBank, w: ArcPointer[DagWriter]) raises -> Session:
    """The core and the classical profile, decided and checked, and a session over them with the profile's marker."""
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var core_end = w[].view().top()
    var first = Int(w[].view().count[T_DECL]())
    _ = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), PROFILE_CLASSICAL, b)
    _ = w[].publish()
    _st9_decide_theories(bank)
    var report = _check_all(bank, 4)
    assert_equal(len(report.refused), 0, "the profile checks")
    var count = Int(w[].view().count[T_DECL]()) - first
    var view = w[].view()
    return Session._over(bank, view, PROFILE_CLASSICAL, core_end, Optional(ProfileMarker(PROFILE_CLASSICAL, count)))


def commit(session: Session, rule: UInt8, ops: List[UInt64]) raises -> UInt64:
    """Intern a proof row of `rule` over `ops` in the session's bank, its conclusion computed by the engine."""
    ref st = session._state[]
    var b = Budget(UInt64.MAX)
    var f = st.engine.conclusion(rule, Span(ops), b)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    return UInt64(st.engine.w[].intern_proof(rule, Span(narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                             CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), b).index)


def read(path: String) raises -> String:
    """A text file's contents."""
    with open(path, "r") as f:
        return f.read()


def name_of(view: DagView, d: Int) raises -> String:
    """Declaration `d`'s name."""
    var bytes = List[UInt8]()
    view.append_bytes(view.decl(DeclId(UInt32(d))).name, bytes)
    return String(unsafe_from_utf8=bytes)
