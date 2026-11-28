"""Constructive proofs of the eight quantified connective laws over the bank session.

`ConnectiveLaws` and `connective_laws` work over a `Session`. Each law is derived under fresh fixed propositions, its two directions discharged and folded
into `↔`, then generalized innermost first: a closed step at the base frame resting on no assumption or axiom.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_handles import Expr, Frame, Step
from .ws_session import Session
from ._dag_derived import _fresh_fix, _cases, fresh_name, iff_intro


comptime _charge = _charge_work["connective law work: ", True]


struct ConnectiveLaws(ImplicitlyCopyable):
    """Eight constructive biconditionals, as `ConnectiveLaws`: their variables quantified in argument order,
    associativity left to right, units (`True`, `False`) on the right. Closed steps at the session's base frame."""

    var and_assoc: Step
    """`∀a b c. (a ∧ b) ∧ c ↔ a ∧ (b ∧ c)`."""
    var and_comm: Step
    """`∀a b. a ∧ b ↔ b ∧ a`."""
    var and_idem: Step
    """`∀a. a ∧ a ↔ a`."""
    var and_unit: Step
    """`∀a. a ∧ True ↔ a`."""
    var or_assoc: Step
    """`∀a b c. (a ∨ b) ∨ c ↔ a ∨ (b ∨ c)`."""
    var or_comm: Step
    """`∀a b. a ∨ b ↔ b ∨ a`."""
    var or_idem: Step
    """`∀a. a ∨ a ↔ a`."""
    var or_unit: Step
    """`∀a. a ∨ False ↔ a`."""

    def __init__(out self, laws: List[Step]):
        """The laws in field order.

        Args:
            laws: Eight steps.
        """
        self.and_assoc = laws[0]
        self.and_comm = laws[1]
        self.and_idem = laws[2]
        self.and_unit = laws[3]
        self.or_assoc = laws[4]
        self.or_comm = laws[5]
        self.or_idem = laws[6]
        self.or_unit = laws[7]


def _law(d: Session, number: Int, mut budget: Budget) raises LibError -> Step:
    _charge(budget)
    var prop = d.prop_type()
    var form = number % 4
    var frames = List[Frame]()
    var count = 3 if form == 0 else 2 if form == 1 else 1
    var last = d.root()
    var names: List[StaticString] = ["a", "b", "c"]
    var held = Dict[Int, Int]()
    for i in range(count):
        _charge(budget)
        var fixed = _fresh_fix(d, last, names[i], prop, held)
        frames.append(fixed[0])
        last = fixed[0]
    var aa = Expr(frames[0]._state, frames[0]._generation, frames[0]._row)
    var bb = Expr(frames[1]._state, frames[1]._generation, frames[1]._row) if count > 1 else aa
    var cc = Expr(frames[2]._state, frames[2]._generation, frames[2]._row) if count > 2 else aa
    var disjunction = number >= 4
    var lhs: Expr
    var rhs: Expr
    if form == 0:
        lhs = (aa | bb) | cc if disjunction else (aa & bb) & cc
        rhs = aa | (bb | cc) if disjunction else aa & (bb & cc)
    elif form == 1:
        lhs = aa | bb if disjunction else aa & bb
        rhs = bb | aa if disjunction else bb & aa
    elif form == 2:
        lhs = aa | aa if disjunction else aa & aa
        rhs = aa
    else:
        lhs = aa | d.false_() if disjunction else aa & d.true_()
        rhs = aa
    var directions = List[Step]()
    for reverse in range(2):
        _charge(budget)
        var h = d.assume(last, rhs if reverse else lhs)
        var premise = d.hypothesis(h)
        var result: Step
        if not disjunction:
            if form == 0:
                var l = d.and_left(premise)
                var r = d.and_right(premise)
                if reverse:
                    result = d.and_intro(d.and_intro(l, d.and_left(r)), d.and_right(r))
                else:
                    result = d.and_intro(d.and_left(l), d.and_intro(d.and_right(l), r))
            elif form == 1:
                result = d.and_intro(d.and_right(premise), d.and_left(premise))
            elif not reverse:
                result = d.and_left(premise)
            elif form == 2:
                result = d.and_intro(premise, premise)
            else:
                result = d.and_intro(premise, d.truth(h))
        elif form == 0:
            var ab = aa | bb
            var bc = bb | cc
            if not reverse:
                var hab = d.assume(h, ab)
                var hc = d.assume(h, cc)
                var ha = d.assume(hab, aa)
                var hb = d.assume(hab, bb)
                var a_case = d.or_left(d.hypothesis(ha), bc)
                var b_case = d.or_right(aa, d.or_left(d.hypothesis(hb), cc))
                var ab_case = _cases(d, d.hypothesis(hab), ha, a_case, hb, b_case)
                var c_case = d.or_right(aa, d.or_right(bb, d.hypothesis(hc)))
                result = _cases(d, premise, hab, ab_case, hc, c_case)
            else:
                var ha = d.assume(h, aa)
                var hbc = d.assume(h, bc)
                var hb = d.assume(hbc, bb)
                var hc = d.assume(hbc, cc)
                var a_case = d.or_left(d.or_left(d.hypothesis(ha), bb), cc)
                var b_case = d.or_left(d.or_right(aa, d.hypothesis(hb)), cc)
                var c_case = d.or_right(ab, d.hypothesis(hc))
                var bc_case = _cases(d, d.hypothesis(hbc), hb, b_case, hc, c_case)
                result = _cases(d, premise, ha, a_case, hbc, bc_case)
        elif form == 1:
            var left_term = bb if reverse else aa
            var right_term = aa if reverse else bb
            var l = d.assume(h, left_term)
            var r = d.assume(h, right_term)
            var l_case = d.or_right(right_term, d.hypothesis(l))
            var r_case = d.or_left(d.hypothesis(r), left_term)
            result = _cases(d, premise, l, l_case, r, r_case)
        elif reverse:
            result = d.or_left(premise, aa if form == 2 else d.false_())
        else:
            var l = d.assume(h, aa)
            var r = d.assume(h, aa if form == 2 else d.false_())
            var r_case = d.hypothesis(r)
            if form == 3:
                r_case = d.false_elim(r_case, aa)
            result = _cases(d, premise, l, d.hypothesis(l), r, r_case)
        directions.append(d.imp_intro(h, result))
    var result = iff_intro(d, directions[0], directions[1])
    var i = count - 1
    while i >= 0:
        _charge(budget)
        result = d.forall_intro(frames[i], result)
        i -= 1
    return result


def connective_laws(session: Session, mut budget: Budget) raises LibError -> ConnectiveLaws:
    """Derive standard associativity, commutativity, idempotence, and unit laws for `∧` and `∨`.

    Args:
        session: Owning session.
        budget: Work allowance.

    Returns:
        Checked `ConnectiveLaws`.

    Raises:
        LibError: `LIMIT` on exhaustion; `KERNEL` for a refused row.
    """
    var laws = List[Step]()
    for number in range(8):
        _charge(budget)
        laws.append(_law(session, number, budget))
    return ConnectiveLaws(laws)
