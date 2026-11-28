"""Checked integer operations and ACU/literal laws shared by session and Store fixtures."""
from judgment_core import LiteralLaw, LiteralOp
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, forall, dag_iff, implies
from judgment_shell.ws_session import Session


struct _Int(Movable):
    var d: Session
    var t: TypeExpr
    var zero: Expr
    var one: Expr
    var add: Expr
    var mul: Expr
    var neg: Expr
    var lt: Expr
    var le: Expr
    var x: Expr
    var y: Expr
    var w: Expr
    var defs: List[Fact]

    def __init__(out self, var d: Session) raises:
        self.t = d.declare_type("int")
        var unary = dag_arrow(self.t, self.t)
        var binary = dag_arrow(self.t, unary)
        var relation = dag_arrow(self.t, dag_arrow(self.t, d.prop_type()))
        self.zero = d.symbol("zero", self.t)
        self.one = d.symbol("one", self.t)
        self.add = d.symbol("add", binary)
        self.mul = d.symbol("mul", binary)
        self.neg = d.symbol("neg", unary)
        self.lt = d.symbol("lt", relation)
        self.le = d.symbol("le", relation)
        self.x = d.bound_var("x", self.t)
        self.y = d.bound_var("y", self.t)
        self.w = d.bound_var("w", self.t)
        self.defs = List[Fact]()
        self.d = d^

    def acu_laws(self, f: Expr, unit: Expr, tag: String) raises -> List[Fact]:
        var x = self.x
        var y = self.y
        var w = self.w
        var assoc = forall(x, forall(y, forall(w, f(f(x, y), w) == f(x, f(y, w)))))
        var comm = forall(x, forall(y, f(x, y) == f(y, x)))
        var unit_law = forall(x, f(unit, x) == x)
        return [self.d.axiom(String(tag, ".assoc"), assoc), self.d.axiom(String(tag, ".comm"), comm),
                self.d.axiom(String(tag, ".unit"), unit_law)]

    def literal_laws(self) raises -> List[Tuple[LiteralLaw, Fact]]:
        # R6, R7 and O1–O7 for a kind with no domain.
        var x = self.x
        var y = self.y
        var w = self.w
        var add = self.add
        var mul = self.mul
        var lt = self.lt
        var zero = self.zero
        var stmts: List[Tuple[LiteralLaw, Expr]] = [
            (LiteralLaw(0, 6), forall(x, add(x, self.neg(x)) == zero)),
            (LiteralLaw(0, 7), forall(x, forall(y, forall(w, mul(x, add(y, w)) == add(mul(x, y), mul(x, w)))))),
            (LiteralLaw(1, 1), forall(x, ~lt(x, x))),
            (LiteralLaw(1, 2), forall(x, forall(y, forall(w, implies(lt(x, y), implies(lt(y, w), lt(x, w))))))),
            (LiteralLaw(1, 3), forall(x, forall(y, lt(x, y) | ((x == y) | lt(y, x))))),
            (LiteralLaw(1, 4), forall(x, forall(y, forall(w, implies(lt(x, y), lt(add(x, w), add(y, w))))))),
            (LiteralLaw(1, 5), forall(x, forall(y, implies(lt(zero, x), implies(lt(zero, y), lt(zero, mul(x, y))))))),
            (LiteralLaw(1, 6), lt(zero, self.one)),
            (LiteralLaw(1, 7), forall(x, forall(y, dag_iff(self.le(x, y), lt(x, y) | (x == y))))),
        ]
        var out = List[Tuple[LiteralLaw, Fact]]()
        for i in range(len(stmts)):
            out.append((stmts[i][0], self.d.axiom(String("int.law", i), stmts[i][1])))
        return out^


def _binds(z: _Int) -> List[Tuple[LiteralOp, Expr]]:
    return [
        (LiteralOp.ZERO, z.zero), (LiteralOp.ONE, z.one), (LiteralOp.ADD, z.add), (LiteralOp.MUL, z.mul),
        (LiteralOp.NEG, z.neg), (LiteralOp.LT, z.lt), (LiteralOp.LE, z.le),
    ]
