"""Explicit teaching assumptions for reusable exact arithmetic profiles.

These are assumed ordered-ring/field laws over an abstract carrier, not a
construction of the mathematical integers or rationals.
"""

from judgment_shell import Arithmetic, ArithmeticLaws, Expr, Fact, Session, TypeExpr, arrow, iff, implies, not_


@fieldwise_init
struct NumericSetup(Copyable):
    """Typed operations and the complete explicit law bundle."""

    var kind: TypeExpr
    var numbers: Arithmetic
    var lt: Expr
    var le: Expr
    var inv: Optional[Expr]
    var laws: ArithmeticLaws


def numeric_setup(mut s: Session, prefix: String, rational: Bool) raises -> NumericSetup:
    """Declare operations and visibly admit every required law, without registration."""
    var T = s.declare_type(prefix + ".T")
    var zero = s.symbol(prefix + ".zero", T)
    var one = s.symbol(prefix + ".one", T)
    var binary = arrow(T, arrow(T, T))
    var add = s.symbol(prefix + ".add", binary)
    var mul = s.symbol(prefix + ".mul", binary)
    var neg = s.symbol(prefix + ".neg", arrow(T, T))
    var relation = arrow(T, arrow(T, s.prop_type()))
    var lt = s.symbol(prefix + ".lt", relation)
    var le = s.symbol(prefix + ".le", relation)
    var inv: Optional[Expr] = None
    if rational:
        inv = s.symbol(prefix + ".inv", arrow(T, T))
    var numbers = s.arithmetic(T, zero, one, add, mul, neg)
    var names: List[String] = ["add_assoc", "add_comm", "add_zero", "mul_assoc", "mul_comm", "mul_one", "add_inverse", "left_distrib", "lt_irrefl", "lt_trans", "lt_total", "lt_add", "lt_mul", "zero_lt_one", "le_iff"]
    var arities: List[Int] = [3, 2, 1, 3, 2, 1, 1, 3, 1, 3, 2, 3, 2, 0, 2]
    if rational:
        names.append("mul_inverse")
        arities.append(1)
    var entries = List[Tuple[String, Fact]]()
    for i in range(len(names)):
        var law = s.axiom(prefix + "." + names[i])
        var x = zero
        var y = zero
        var z = zero
        if arities[i] > 0:
            x = law.var("x", T)
        if arities[i] > 1:
            y = law.var("y", T)
        if arities[i] > 2:
            z = law.var("z", T)
        var statement: Expr
        if i == 0:
            statement = (x + y) + z == x + (y + z)
        elif i == 1:
            statement = x + y == y + x
        elif i == 2:
            statement = zero + x == x
        elif i == 3:
            statement = (x * y) * z == x * (y * z)
        elif i == 4:
            statement = x * y == y * x
        elif i == 5:
            statement = one * x == x
        elif i == 6:
            statement = x + (-x) == zero
        elif i == 7:
            statement = x * (y + z) == x * y + x * z
        elif i == 8:
            statement = not_(lt(x, x))
        elif i == 9:
            statement = implies(lt(x, y), implies(lt(y, z), lt(x, z)))
        elif i == 10:
            statement = lt(x, y) | ((x == y) | lt(y, x))
        elif i == 11:
            statement = implies(lt(x, y), lt(x + z, y + z))
        elif i == 12:
            statement = implies(lt(zero, x), implies(lt(zero, y), lt(zero, x * y)))
        elif i == 13:
            statement = lt(zero, one)
        elif i == 14:
            statement = iff(le(x, y), lt(x, y) | (x == y))
        else:
            statement = implies(not_(x == zero), x * inv.value()(x) == one)
        entries.append((names[i], law.finish(statement)))
    return NumericSetup(T, numbers, lt, le, inv, ArithmeticLaws(entries^))
