"""Reading literals from the DAG: `literal_of` (K2.3's DAG form).

`literal_of(v, s, theory, t)` reads the `SIGNATURE` answer of `theory`
(failing closed, `UNREADY`, when there is none). A node under a
`lit:<name>` head is a literal of that head's kind when the kind is
visible in the theory: its value is its pool bytes decoded by the kind's
implementation, and a non-canonical encoding or one of the values 0 and 1
is refused (`MISMATCH`). Any other stored node is read through the
signature's `BINDING` answer: an instance bound to `ZERO` or `ONE` reads as
that value of the binding kind. Anything else is nothing. The reading is
the checker's own (`checker_engine.read_literal`), so a client and the
checker never read one node as two values.
"""
from ..checker_base import (
    CheckFail, DETAIL_SIGNATURE, K_LITERAL, NONE, OP_ONE, OP_ZERO, Ref, RefusalKind, fail, is_scratch,
)
from ..checker_engine import read_literal
from ..checker_facts import th_after, th_includes
from ..checker_scratch import Scratch
from ..checker_terms import t_head
from ..literal_values import LiteralImpl, LiteralValue
from ..literals import unit_value
from .dag_view import DagCheckView


struct LiteralRead(Copyable, Movable):
    """A literal's kind and value."""

    var kind: UInt32
    """The literal kind's declaration."""
    var value: LiteralValue
    """Its value."""

    def __init__(out self, kind: UInt32, var value: LiteralValue):
        """Pair a kind with a value.

        Args:
            kind: The kind.
            value: The value.
        """
        self.kind = kind
        self.value = value^


def literal_of(v: DagCheckView, mut s: Scratch, theory: UInt32, t: Ref) raises CheckFail -> Optional[LiteralRead]:
    """Read a stored node as a literal of the theory's signature.

    Args:
        v: A checked view.
        s: The scratch, charged for the decoding.
        theory: The theory the node is used in.
        t: A stored node, canonical for the theory's signature.

    Returns:
        Its kind and value, or nothing.

    Raises:
        CheckFail: `UNREADY` before the theory's signature is published; `MISMATCH` for a non-canonical literal atom;
            `CAPACITY`.
    """
    var sig = v.signature_of(theory)
    if sig == NONE:
        raise fail(RefusalKind.UNREADY, DETAIL_SIGNATURE)
    if is_scratch(t):
        return None
    var h = t_head(v, s, t)
    if v.head_class(h) == K_LITERAL:
        var kind = v.head_decl(h)
        if kind == NONE or not th_includes(v, s, UInt64(theory), th_after(v, s, kind)):
            return None
        var value = unit_value(LiteralImpl(v.lit_impl(kind)), False)
        if read_literal(v, s, kind, t, value):
            return LiteralRead(kind, value^)
        return None
    var bound = v.sig_binding(sig, UInt32(t))
    if bound == NONE:
        return None
    var op = Int(bound & 15)
    if op != OP_ZERO and op != OP_ONE:
        return None
    var kind = bound >> 4
    return LiteralRead(kind, unit_value(LiteralImpl(v.lit_impl(kind)), op == OP_ONE))
