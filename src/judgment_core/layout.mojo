"""The operand layouts of the natural-deduction rules."""
from termbank.dag import AUTHORING_RULES, RULE_FIRST_AUTHORING, proof_layout
from .inspect import RuleTag


def rule_layout(tag: RuleTag) -> StaticString:
    """Give the operand layout of a rule's proof node: the grammar its operands follow.

    The operands of an authoring `PROOF` row, of kind 0x40 + the tag's
    code, follow the layout of its tag exactly (TD1.8). Each letter is one
    operand: `C` a context, `H` a hypothesis, `J` a
    judgment (or a reference to an earlier node, `PROOF`), `R` a
    term, `T` a type, `D` a declaration, `L` a local. `*` is one count
    operand n, after which the letters up to the next `;` occur n times,
    in order; groups do not nest. `CERTIFICATE` and `SEALED` have the
    empty layout: no checker exists, and a sealed leaf has no
    operands. An existing tag's layout never changes; a new tag gets
    a new layout.

    Args:
        tag: The rule.

    Returns:
        The layout; empty for `CERTIFICATE`, `SEALED`, and a code that is not a tag.
    """
    comptime assert RuleTag.COUNT == AUTHORING_RULES, "each rule tag has an authoring kind in termbank.dag (TD1.8)"
    if Int(tag.code) >= RuleTag.COUNT:
        return ""
    return proof_layout(RULE_FIRST_AUTHORING + UInt8(tag.code))
