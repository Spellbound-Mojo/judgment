"""Shared construction and immutable identification of Store's built-in profiles."""
from std.collections import Array
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core import ScratchLimits
from ._construction_dag import _DagConstruction
from ._identity_types import Identity
from ._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE, _foundation_engine
from ._profile_descriptors import _CLASSICAL, _ISABELLE
from ._st9_bank import _St9Core, _st9_decide_theories
from .errors import StoreError, StoreErrorKind


def _profile_name(profile: Int) -> String:
    if profile == PROFILE_CLASSICAL:
        return "classical"
    if profile == PROFILE_ISABELLE:
        return "isabelle"
    return "none"


def _profiled(mut bank: DagBank, w: ArcPointer[DagWriter], mut core: _St9Core, profile: Int,
              mut budget: Budget) raises StoreError -> _DagConstruction:
    # The construction engine over the core and the profile, which `core` then records (as convert_dag does).
    if profile == PROFILE_NONE:
        return _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var first = Int(w[].view().count[T_DECL]())
    var engine = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), profile, budget)
    _st9_decide_theories(bank)
    var decls = List[UInt32]()
    for d in range(first, Int(w[].view().count[T_DECL]())):
        decls.append(UInt32(d))
    core.add_profile(w[].view(), decls, budget)
    return engine^


def _profile_identities(profile: Int) raises StoreError -> List[Identity]:
    # A profile's declarations' identities, as a manifest lists them: built in a bank of their own.
    var budget = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    _ = _profiled(bank, w, core, profile, budget)
    return core.profile()


def _matches[N: Int](ids: List[Identity], expected: Array[StaticString, N]) raises StoreError -> Bool:
    if len(ids) != N:
        return False
    for i in range(N):
        if ids[i] != Identity.from_hex(String(expected[i])):
            return False
    return True


def _st9_profile_of(ids: List[Identity]) raises StoreError -> Int:
    """Identify an already checked manifest's exact sorted profile, without constructing banks."""
    if len(ids) == 0:
        return PROFILE_NONE
    if _matches(ids, materialize[_CLASSICAL]()):
        return PROFILE_CLASSICAL
    if _matches(ids, materialize[_ISABELLE]()):
        return PROFILE_ISABELLE
    raise StoreError(StoreErrorKind.LIBRARY, "the library was written over a profile this build does not know")
