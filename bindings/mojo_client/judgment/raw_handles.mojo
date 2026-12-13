"""Raw handle borrowing and ownership transfer across shared-library boundaries.

Every Mojo image in one process shares the same `libjudgment` / `libjudgment_store`
session registry and data arena through the shared Mojo runtime. This module lets a
host Mojo image lend live `judgment` handles to a dynamically loaded Mojo shared
library (`OwnedDLHandle` / `abi("C")`) and receive newly created handles back with
checked ownership semantics:

- **Borrowing (`*_borrow_raw`)** wraps an existing core id or handle without taking
  ownership (`owned = False`). Dropping the borrowed client object never frees the
  underlying session or slot; any *new* handles created through a borrowed `Session`
  are still owned and freed normally when dropped.
- **Ownership transfer (`*_into_owned_raw` / `*_from_owned_raw`)** detaches an owned
  handle from its client wrapper (clearing it so no copy can double-free it) and
  re-attaches ownership in the receiving image.

Safety contracts:
- A borrowed `Session` or handle must not outlive the owner's live handle, and the
  borrower must not seal a borrowed `Session`. Because Mojo destroys values as soon
  as possible after their last use (ASAP destruction), callers lending raw ids or
  handles across an `abi("C")` call must keep the owning `Session` and handle
  values alive past the foreign call (for example, by referencing or explicitly
  dropping `_ = handle^` after the call returns).
- Every `UInt64` returned by `*_into_owned_raw` must be adopted exactly once via the
  matching `*_from_owned_raw` (or released via `jd_handle_free` / `jd_data_free`).
- Passing a wrong-kind, stale, or foreign-session raw handle is never memory-unsafe:
  `libjudgment` validates kind, slot, generation serial, and session ownership on
  every call and reports `LibErrorKind.BAD_HANDLE` or `LibErrorKind.WRONG_KERNEL`.
"""

from ._runtime import _DataHandle, _Handle, _ensure_core
from .api import (
    ClaimAttachment, ClaimTable, Declaration, Expr, Fact, Frame, Session,
    Snapshot, Step, StopSignal, TypeExpr,
)
from .errors import LibError, LibErrorKind


def _require_session_and_handle(session: Session, handle: UInt64, type_name: String) raises LibError:
    if session._s[].id == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, String("cannot attach ", type_name, " handle to a null session"))
    if handle == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, String("cannot wrap null ", type_name, " handle"))


def _take_owned_handle(mut slot: _Handle, type_name: String) raises LibError -> UInt64:
    if not slot.owned:
        raise LibError(
            LibErrorKind.BAD_HANDLE,
            String("cannot transfer ownership of a borrowed ", type_name, " handle"),
        )
    var h = slot.h
    if h == 0:
        raise LibError(
            LibErrorKind.BAD_HANDLE,
            String("cannot transfer ownership of an empty or already-transferred ", type_name, " handle"),
        )
    slot.owned = False
    slot.h = 0
    return h


def _take_owned_data_handle(mut slot: _DataHandle, type_name: String) raises LibError -> UInt64:
    if not slot.owned:
        raise LibError(
            LibErrorKind.BAD_HANDLE,
            String("cannot transfer ownership of a borrowed ", type_name, " handle"),
        )
    var h = slot.h
    if h == 0:
        raise LibError(
            LibErrorKind.BAD_HANDLE,
            String("cannot transfer ownership of an empty or already-transferred ", type_name, " handle"),
        )
    slot.owned = False
    slot.h = 0
    return h


# ---------------------------------------------------------------------------
# Session


def session_raw_id(session: Session) -> UInt64:
    """Return the raw core session id for lending across an `abi("C")` boundary.

    Args:
        session: The live session whose raw id to read.

    Returns:
        The core session id (`UInt64`). Keep `session` alive for the full lifetime
        of any borrower created from this id.
    """
    return session._s[].id


def session_is_owned(session: Session) -> Bool:
    """Return whether dropping `session` will free the underlying core session.

    Args:
        session: The session handle to inspect.

    Returns:
        `True` for an owning session, `False` for a borrowed session.
    """
    return session._s[].owned


def session_borrow_raw(id: UInt64) raises LibError -> Session:
    """Borrow an existing core session by raw id without taking ownership.

    Verifies core ABI and build-identity compatibility before wrapping `id`.
    Dropping the returned `Session` does not close the owner's session, while
    temporary handles created through it remain owned and are freed normally.

    Args:
        id: Non-zero core session id from `session_raw_id`.

    Returns:
        A non-owning `Session` bound to `id`.

    Raises:
        LibError: With `BAD_HANDLE` if `id == 0`, or `UNSUPPORTED` if the loaded
            core does not match this client's ABI or build identity.
    """
    _ensure_core()
    if id == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, "cannot borrow null session id")
    var out = Session(_id=id)
    out._s[].owned = False
    return out^


# ---------------------------------------------------------------------------
# Expr


def expr_raw_handle(value: Expr) -> UInt64:
    """Return the raw core handle of an `Expr` (or `0` if already transferred).

    Args:
        value: The expression handle to inspect.

    Returns:
        The core `Expr` handle (`UInt64`).
    """
    return value._h[].h


def expr_borrow_raw(session: Session, handle: UInt64) raises LibError -> Expr:
    """Borrow an existing `Expr` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Expr` handle from `expr_raw_handle`.

    Returns:
        A non-owning `Expr` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Expr")
    var out = Expr(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def expr_into_owned_raw(var value: Expr) raises LibError -> UInt64:
    """Detach ownership of an `Expr` and return its raw core handle.

    Invalidates the underlying handle slot in this image so no lingering copy can
    double-free or reuse it.

    Args:
        value: An owned `Expr` handle to transfer.

    Returns:
        The raw `Expr` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "Expr")


def expr_from_owned_raw(session: Session, handle: UInt64) raises LibError -> Expr:
    """Adopt an owned raw `Expr` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Expr` handle from `expr_into_owned_raw`.

    Returns:
        An owning `Expr` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Expr")
    return Expr(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# TypeExpr


def type_expr_raw_handle(value: TypeExpr) -> UInt64:
    """Return the raw core handle of a `TypeExpr` (or `0` if already transferred).

    Args:
        value: The type expression handle to inspect.

    Returns:
        The core `TypeExpr` handle (`UInt64`).
    """
    return value._h[].h


def type_expr_borrow_raw(session: Session, handle: UInt64) raises LibError -> TypeExpr:
    """Borrow an existing `TypeExpr` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `TypeExpr` handle from `type_expr_raw_handle`.

    Returns:
        A non-owning `TypeExpr` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "TypeExpr")
    var out = TypeExpr(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def type_expr_into_owned_raw(var value: TypeExpr) raises LibError -> UInt64:
    """Detach ownership of a `TypeExpr` and return its raw core handle.

    Args:
        value: An owned `TypeExpr` handle to transfer.

    Returns:
        The raw `TypeExpr` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "TypeExpr")


def type_expr_from_owned_raw(session: Session, handle: UInt64) raises LibError -> TypeExpr:
    """Adopt an owned raw `TypeExpr` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `TypeExpr` handle from `type_expr_into_owned_raw`.

    Returns:
        An owning `TypeExpr` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "TypeExpr")
    return TypeExpr(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# Frame


def frame_raw_handle(value: Frame) -> UInt64:
    """Return the raw core handle of a `Frame` (or `0` if already transferred).

    Args:
        value: The frame handle to inspect.

    Returns:
        The core `Frame` handle (`UInt64`).
    """
    return value._h[].h


def frame_borrow_raw(session: Session, handle: UInt64) raises LibError -> Frame:
    """Borrow an existing `Frame` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Frame` handle from `frame_raw_handle`.

    Returns:
        A non-owning `Frame` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Frame")
    var out = Frame(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def frame_into_owned_raw(var value: Frame) raises LibError -> UInt64:
    """Detach ownership of a `Frame` and return its raw core handle.

    Args:
        value: An owned `Frame` handle to transfer.

    Returns:
        The raw `Frame` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "Frame")


def frame_from_owned_raw(session: Session, handle: UInt64) raises LibError -> Frame:
    """Adopt an owned raw `Frame` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Frame` handle from `frame_into_owned_raw`.

    Returns:
        An owning `Frame` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Frame")
    return Frame(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# Step


def step_raw_handle(value: Step) -> UInt64:
    """Return the raw core handle of a `Step` (or `0` if already transferred).

    Args:
        value: The proof step handle to inspect.

    Returns:
        The core `Step` handle (`UInt64`).
    """
    return value._h[].h


def step_borrow_raw(session: Session, handle: UInt64) raises LibError -> Step:
    """Borrow an existing `Step` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Step` handle from `step_raw_handle`.

    Returns:
        A non-owning `Step` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Step")
    var out = Step(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def step_into_owned_raw(var value: Step) raises LibError -> UInt64:
    """Detach ownership of a `Step` and return its raw core handle.

    Args:
        value: An owned `Step` handle to transfer.

    Returns:
        The raw `Step` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "Step")


def step_from_owned_raw(session: Session, handle: UInt64) raises LibError -> Step:
    """Adopt an owned raw `Step` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Step` handle from `step_into_owned_raw`.

    Returns:
        An owning `Step` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Step")
    return Step(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# Fact


def fact_raw_handle(value: Fact) -> UInt64:
    """Return the raw core handle of a `Fact` (or `0` if already transferred).

    Args:
        value: The fact handle to inspect.

    Returns:
        The core `Fact` handle (`UInt64`).
    """
    return value._h[].h


def fact_borrow_raw(session: Session, handle: UInt64) raises LibError -> Fact:
    """Borrow an existing `Fact` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Fact` handle from `fact_raw_handle`.

    Returns:
        A non-owning `Fact` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Fact")
    var out = Fact(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def fact_into_owned_raw(var value: Fact) raises LibError -> UInt64:
    """Detach ownership of a `Fact` and return its raw core handle.

    Args:
        value: An owned `Fact` handle to transfer.

    Returns:
        The raw `Fact` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "Fact")


def fact_from_owned_raw(session: Session, handle: UInt64) raises LibError -> Fact:
    """Adopt an owned raw `Fact` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Fact` handle from `fact_into_owned_raw`.

    Returns:
        An owning `Fact` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Fact")
    return Fact(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# Declaration


def declaration_raw_handle(value: Declaration) -> UInt64:
    """Return the raw core handle of a `Declaration` (or `0` if already transferred).

    Args:
        value: The declaration handle to inspect.

    Returns:
        The core `Declaration` handle (`UInt64`).
    """
    return value._h[].h


def declaration_borrow_raw(session: Session, handle: UInt64) raises LibError -> Declaration:
    """Borrow an existing `Declaration` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Declaration` handle from `declaration_raw_handle`.

    Returns:
        A non-owning `Declaration` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Declaration")
    var out = Declaration(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def declaration_into_owned_raw(var value: Declaration) raises LibError -> UInt64:
    """Detach ownership of a `Declaration` and return its raw core handle.

    Args:
        value: An owned `Declaration` handle to transfer.

    Returns:
        The raw `Declaration` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "Declaration")


def declaration_from_owned_raw(session: Session, handle: UInt64) raises LibError -> Declaration:
    """Adopt an owned raw `Declaration` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `Declaration` handle from `declaration_into_owned_raw`.

    Returns:
        An owning `Declaration` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "Declaration")
    return Declaration(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# ClaimAttachment


def claim_attachment_raw_handle(value: ClaimAttachment) -> UInt64:
    """Return the raw core handle of a `ClaimAttachment` (or `0` if already transferred).

    Args:
        value: The claim attachment handle to inspect.

    Returns:
        The core `ClaimAttachment` handle (`UInt64`).
    """
    return value._h[].h


def claim_attachment_borrow_raw(session: Session, handle: UInt64) raises LibError -> ClaimAttachment:
    """Borrow an existing `ClaimAttachment` handle without taking ownership.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `ClaimAttachment` handle from `claim_attachment_raw_handle`.

    Returns:
        A non-owning `ClaimAttachment` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "ClaimAttachment")
    var out = ClaimAttachment(_session=session._s, _handle=handle)
    out._h[].owned = False
    return out^


def claim_attachment_into_owned_raw(var value: ClaimAttachment) raises LibError -> UInt64:
    """Detach ownership of a `ClaimAttachment` and return its raw core handle.

    Args:
        value: An owned `ClaimAttachment` handle to transfer.

    Returns:
        The raw `ClaimAttachment` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `value` is borrowed or already transferred.
    """
    return _take_owned_handle(value._h[], "ClaimAttachment")


def claim_attachment_from_owned_raw(session: Session, handle: UInt64) raises LibError -> ClaimAttachment:
    """Adopt an owned raw `ClaimAttachment` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `ClaimAttachment` handle from `claim_attachment_into_owned_raw`.

    Returns:
        An owning `ClaimAttachment` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "ClaimAttachment")
    return ClaimAttachment(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# ClaimTable (movable session-owned handle)


def claim_table_raw_handle(table: ClaimTable) -> UInt64:
    """Return the raw core handle of a `ClaimTable` (or `0` if already transferred).

    Args:
        table: The claim table to inspect.

    Returns:
        The core `ClaimTable` handle (`UInt64`).
    """
    return table._h.h


def claim_table_borrow_raw(session: Session, handle: UInt64) raises LibError -> ClaimTable:
    """Borrow an existing `ClaimTable` handle without taking ownership.

    Mutations through the borrowed `ClaimTable` update the owner's table in place;
    dropping the borrowed `ClaimTable` does not free `handle`.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `ClaimTable` handle from `claim_table_raw_handle`.

    Returns:
        A non-owning `ClaimTable` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "ClaimTable")
    var out = ClaimTable(_session=session._s, _handle=handle)
    out._h.owned = False
    return out^


def claim_table_into_owned_raw(var table: ClaimTable) raises LibError -> UInt64:
    """Detach ownership of a `ClaimTable` and return its raw core handle.

    Args:
        table: An owned `ClaimTable` to transfer.

    Returns:
        The raw `ClaimTable` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `table` is borrowed or already transferred.
    """
    return _take_owned_handle(table._h, "ClaimTable")


def claim_table_from_owned_raw(session: Session, handle: UInt64) raises LibError -> ClaimTable:
    """Adopt an owned raw `ClaimTable` handle transferred from another image.

    Args:
        session: The session owning `handle` (owned or borrowed).
        handle: Non-zero raw `ClaimTable` handle from `claim_table_into_owned_raw`.

    Returns:
        An owning `ClaimTable` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `session` or `handle` is null.
    """
    _require_session_and_handle(session, handle, "ClaimTable")
    return ClaimTable(_session=session._s, _handle=handle)


# ---------------------------------------------------------------------------
# StopSignal (process-wide data handle)


def stop_signal_raw_handle(signal: StopSignal) -> UInt64:
    """Return the raw core data handle of a `StopSignal` (or `0` if transferred).

    Args:
        signal: The stop signal handle to inspect.

    Returns:
        The core data handle (`UInt64`).
    """
    return signal._h[].h


def stop_signal_borrow_raw(handle: UInt64) raises LibError -> StopSignal:
    """Borrow an existing `StopSignal` handle without taking ownership.

    Args:
        handle: Non-zero raw `StopSignal` handle from `stop_signal_raw_handle`.

    Returns:
        A non-owning `StopSignal` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `handle == 0`, or `UNSUPPORTED` if the loaded
            core does not match this client's ABI or build identity.
    """
    _ensure_core()
    if handle == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, "cannot borrow null StopSignal handle")
    var out = StopSignal(_handle=handle)
    out._h[].owned = False
    return out^


def stop_signal_into_owned_raw(var signal: StopSignal) raises LibError -> UInt64:
    """Detach ownership of a `StopSignal` and return its raw core data handle.

    Args:
        signal: An owned `StopSignal` to transfer.

    Returns:
        The raw `StopSignal` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `signal` is borrowed or already transferred.
    """
    return _take_owned_data_handle(signal._h[], "StopSignal")


def stop_signal_from_owned_raw(handle: UInt64) raises LibError -> StopSignal:
    """Adopt an owned raw `StopSignal` handle transferred from another image.

    Args:
        handle: Non-zero raw `StopSignal` handle from `stop_signal_into_owned_raw`.

    Returns:
        An owning `StopSignal` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `handle == 0`, or `UNSUPPORTED` if the loaded
            core does not match this client's ABI or build identity.
    """
    _ensure_core()
    if handle == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, "cannot wrap null StopSignal handle")
    return StopSignal(_handle=handle)


# ---------------------------------------------------------------------------
# Snapshot (process-wide data handle)


def snapshot_raw_handle(snapshot: Snapshot) -> UInt64:
    """Return the raw core data handle of a `Snapshot` (or `0` if transferred).

    Args:
        snapshot: The snapshot handle to inspect.

    Returns:
        The core data handle (`UInt64`).
    """
    return snapshot._h[].h


def snapshot_borrow_raw(handle: UInt64) raises LibError -> Snapshot:
    """Borrow an existing `Snapshot` handle without taking ownership.

    Args:
        handle: Non-zero raw `Snapshot` handle from `snapshot_raw_handle`.

    Returns:
        A non-owning `Snapshot` whose destructor will not free `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `handle == 0`, or `UNSUPPORTED` if the loaded
            core does not match this client's ABI or build identity.
    """
    _ensure_core()
    if handle == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, "cannot borrow null Snapshot handle")
    var out = Snapshot(_handle=handle)
    out._h[].owned = False
    return out^


def snapshot_into_owned_raw(var snapshot: Snapshot) raises LibError -> UInt64:
    """Detach ownership of a `Snapshot` and return its raw core data handle.

    Args:
        snapshot: An owned `Snapshot` to transfer.

    Returns:
        The raw `Snapshot` handle (`UInt64`), now owned by the caller.

    Raises:
        LibError: With `BAD_HANDLE` if `snapshot` is borrowed or already transferred.
    """
    return _take_owned_data_handle(snapshot._h[], "Snapshot")


def snapshot_from_owned_raw(handle: UInt64) raises LibError -> Snapshot:
    """Adopt an owned raw `Snapshot` handle transferred from another image.

    Args:
        handle: Non-zero raw `Snapshot` handle from `snapshot_into_owned_raw`.

    Returns:
        An owning `Snapshot` whose destructor will release `handle`.

    Raises:
        LibError: With `BAD_HANDLE` if `handle == 0`, or `UNSUPPORTED` if the loaded
            core does not match this client's ABI or build identity.
    """
    _ensure_core()
    if handle == 0:
        raise LibError(LibErrorKind.BAD_HANDLE, "cannot wrap null Snapshot handle")
    return Snapshot(_handle=handle)
