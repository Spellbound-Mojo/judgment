"""Shared-library plugin fixture for `test_raw_handles.mojo`.

Compiled as an independent shared library (`mojo build --emit shared-lib`) and
loaded via `OwnedDLHandle` to test borrowing `Session`, `Frame`, `Expr`,
`ClaimTable`, and `StopSignal` across an `abi("C")` boundary and transferring
newly created `Step` and `Frame` handles back to the host.
"""

from judgment import Budget, assume_claim
from judgment.raw_handles import (
    claim_table_borrow_raw,
    expr_borrow_raw,
    frame_borrow_raw,
    frame_into_owned_raw,
    session_borrow_raw,
    step_into_owned_raw,
    stop_signal_borrow_raw,
)


@export
def plugin_prove_and_claim(
    session_id: UInt64,
    frame_h: UInt64,
    expr_h: UInt64,
    claims_h: UInt64,
    stop_h: UInt64,
    out_step_ptr: Int,
    out_claim_frame_ptr: Int,
) abi("C") -> Int32:
    """Borrow host handles, allocate temporary terms, build a checked Step, mutate ClaimTable/StopSignal, and return owned handles."""
    try:
        var s = session_borrow_raw(session_id)
        var frame = frame_borrow_raw(s, frame_h)
        var expr = expr_borrow_raw(s, expr_h)
        var claims = claim_table_borrow_raw(s, claims_h)
        var stop = stop_signal_borrow_raw(stop_h)

        # Allocate temporary handles inside the plugin; all must be released on return.
        var acc = expr
        for _ in range(16):
            acc = acc & expr
        _ = acc.format()

        # Mutate the host's process-wide StopSignal in place.
        stop.request()

        # Produce a checked equality-reflexivity step inside the borrowed frame.
        var step = s.eq_refl(frame, expr)

        # Mutate the host's movable ClaimTable in place and return the new claim frame.
        var budget = Budget(UInt64(10000))
        var claim_frame = assume_claim(
            s, claims, frame, expr, "plugin-query", "test-plugin", "1.0", budget
        )

        var raw_step = step_into_owned_raw(step^)
        var raw_claim_frame = frame_into_owned_raw(claim_frame^)
        Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=out_step_ptr)[] = raw_step
        Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=out_claim_frame_ptr)[] = raw_claim_frame
        return 0
    except:
        return 1
