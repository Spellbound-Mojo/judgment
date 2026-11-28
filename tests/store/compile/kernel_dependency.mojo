# output: kernel ok: declarations listed, heads read, proof operands in their layout
"""Check that the stateless kernel builds and offers what serialization needs (ST1.4)."""

from judgment_core import LiteralImpl, RuleTag, rule_layout
from judgment_shell import Session, interpretation_members
from termbank import Budget


def main() raises:
    var s = Session()
    var C = s.declare_type("probe.C")
    var a = s.symbol("probe.a", C)
    var budget = Budget(UInt64.MAX)
    var listed = interpretation_members(s, 0, False, budget)
    if len(listed) < 2 or listed[len(listed) - 1].name != "probe.a" or listed[len(listed) - 2].name != "probe.C":
        raise Error("interpretation_members does not end with the declarations just made")
    if LiteralImpl.EXACT_INTEGER == LiteralImpl.EXACT_RATIONAL:
        raise Error("literal implementations are not distinct")
    var step = s.eq_refl(s.base(), a)
    if not step.statement().same_as(a == a):
        raise Error("eq_refl did not prove a = a")
    if String(rule_layout(RuleTag.EQ_REFL)) != "CR":
        raise Error("eq_refl's rule layout changed")
    print("kernel ok: declarations listed, heads read, proof operands in their layout")
