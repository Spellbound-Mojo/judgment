"""Local checks of the propositional natural-deduction rules: truth, ∧, ∨ and ⊥ (KC1.7; Definition LC-11).

The rules of the deduction page's (⊤I), (∧I), (∧E₁), (∧E₂), (∨I₁), (∨I₂),
(∨E) and (⊥E) are the authoring kinds `truth` (0x42), `and_intro` (0x45),
`and_left` (0x46), `and_right` (0x47), `or_left` (0x48), `or_right`
(0x49), `or_elim` (0x4A) and `false_elim` (0x4B) of TD1.8. This module
holds each rule's step: the shape of its premises' conclusions and the
conclusion it builds. The shared steps (premises read as claims, the
site, term arguments, and the summary equations of Definition LC-10) are
`checker_rules`'s, as for every natural-deduction row.
"""
from .checker_base import (
    CheckFail, Ref, RefusalKind, fail, DETAIL_PREMISE, DETAIL_MIDDLE, DETAIL_CONCLUSION, DETAIL_RULE,
    RULE_TRUTH, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_OR_ELIM,
    RULE_FALSE_ELIM,
)
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_terms import t_head, t_arity, t_child
from .checker_engine import make_spine


def is_nd_logic(rule: UInt8) -> Bool:
    """Whether a kind is one of this module's rules.

    Args:
        rule: The kind (TD1.8).

    Returns:
        Whether it is `truth`, an ∧ rule, an ∨ rule or `false_elim`.
    """
    return rule == RULE_TRUTH or (rule >= RULE_AND_INTRO and rule <= RULE_FALSE_ELIM)


def _binary[V: CheckView](v: V, s: Scratch, phi: Ref, head: UInt32) raises CheckFail -> Bool:
    # Whether phi is head(a, b) for a binary connective of the core.
    return t_head(v, s, phi) == head and t_arity(v, s, phi) == 2


def _connective[V: CheckView](v: V, mut s: Scratch, sig: UInt32, head: UInt32, a: Ref, b: Ref) raises CheckFail -> Ref:
    # head(a, b), canonical for sig: the connectives have no type parameter.
    var at = len(s.refs)
    s.refs.append(a)
    s.refs.append(b)
    return make_spine(v, s, sig, head, at)


def nd_logic_conclusion[V: CheckView](v: V, mut s: Scratch, sig: UInt32, rule: UInt8, at: Int) raises CheckFail -> Ref:
    """Check a propositional rule's step and build its conclusion (Definition LC-11's table).

    `s.refs[at:]` holds, in operand order, each premise's claim conclusion
    (Definition LC-21(1)) and each term argument; a frame operand holds
    none. The caller has checked that each term argument is a canonical
    proposition. The entries are popped.

    - `truth(Γ)`: `True`.
    - `and_intro(p, q)`: `A_p ∧ A_q`.
    - `and_left(p)`, `and_right(p)`: `A_p` is `A ∧ B`; `A`, or `B`.
    - `or_left(p, B)`: `A_p ∨ B`; `or_right(A, p)`: `A ∨ A_p`.
    - `or_elim(d, l, r)`: `A_d` is `A ∨ B`, `A_l` is `A → C` and `A_r` is
      `B → C`, by identity; `C`.
    - `false_elim(p, Q)`: `A_p` is `False`; `Q`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The row's signature.
        rule: The row's kind, one for which `is_nd_logic` holds.
        at: Where the operands' terms start on `s.refs`.

    Returns:
        The conclusion, canonical for `sig`.

    Raises:
        CheckFail: `MISMATCH` (`PREMISE`) when a premise's conclusion does not have the rule's shape;
            `SIDE_CONDITION` (`MIDDLE`) when a case of `or_elim` does not start with its disjunct, and
            (`CONCLUSION`) when the cases' conclusions differ.
    """
    var core = v.core()
    var a = List[Ref]()
    for i in range(at, len(s.refs)):
        a.append(s.refs[i])
    s.refs.shrink(at)
    if rule == RULE_TRUTH:
        return Ref(core.true_)
    if rule == RULE_AND_INTRO:
        return _connective(v, s, sig, core.and_, a[0], a[1])
    if rule == RULE_AND_LEFT or rule == RULE_AND_RIGHT:
        if not _binary(v, s, a[0], core.and_):
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
        return t_child(v, s, a[0], 0 if rule == RULE_AND_LEFT else 1)
    if rule == RULE_OR_LEFT or rule == RULE_OR_RIGHT:
        return _connective(v, s, sig, core.or_, a[0], a[1])
    if rule == RULE_OR_ELIM:
        var d = a[0]
        var l = a[1]
        var r = a[2]
        if not _binary(v, s, d, core.or_):
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
        if not _binary(v, s, l, core.imp):
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 1)
        if not _binary(v, s, r, core.imp):
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 2)
        if t_child(v, s, l, 0) != t_child(v, s, d, 0):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE, 1)
        if t_child(v, s, r, 0) != t_child(v, s, d, 1):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE, 2)
        var c = t_child(v, s, l, 1)
        if t_child(v, s, r, 1) != c:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_CONCLUSION, 2)
        return c
    if rule == RULE_FALSE_ELIM:
        if a[0] != Ref(core.false_):
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
        return a[1]
    raise fail(RefusalKind.UNSUPPORTED, DETAIL_RULE)
