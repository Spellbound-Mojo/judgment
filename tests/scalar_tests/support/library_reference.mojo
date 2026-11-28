"""Canonical display of theorem parameters and guards for the Scalar reference page.

The finite parameter lists, guard trees and insertion-sort prefixes bound each
traversal; Budget also bounds abstraction, child copies, sorting and printing.
"""
from std.testing import assert_false
from termbank import Budget
from judgment_shell import Expr, Frame, Guard, Session, meaning, show


def closed(d: Session, frame: Frame, term: Expr, variables: List[Expr], mut budget: Budget) raises -> String:
    # Reverse parameter traversal terminates at zero; each abstraction and rendering spends budget.
    var body = term
    for i in range(len(variables) - 1, -1, -1):
        budget.charge(1)
        body = d.lambda_at(frame, variables[i], body)
    var text = show(d, body, budget, 100_000)
    assert_false("…" in text, "the reference page must not contain truncated expressions")
    return text.replace("|", "\\|")


def guard_meaning(d: Session, frame: Frame, guard: Guard, variables: List[Expr], mut budget: Budget) raises -> Expr:
    # Recursion descends the finite guard tree; bounded insertion sort and reconstruction spend budget.
    if guard.kind() <= Guard.ATOM or guard.child_count() == 0:
        return meaning(d, guard, budget, frame)
    var children = List[Tuple[String, Expr]]()
    for i in range(guard.child_count()):
        var value = guard_meaning(d, frame, guard.child(i, budget), variables, budget)
        var key = closed(d, frame, value, variables, budget)
        var at = len(children)
        children.append((key^, value))
        while at > 0 and children[at][0] < children[at - 1][0]:
            budget.charge(1)
            children.swap_elements(at - 1, at)
            at -= 1
    var value = children[len(children) - 1][1]
    for i in range(len(children) - 2, -1, -1):
        budget.charge(1)
        value = (children[i][1] & value) if guard.kind() == Guard.ALL else (children[i][1] | value)
    return value
