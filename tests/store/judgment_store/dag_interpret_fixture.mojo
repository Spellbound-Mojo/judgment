"""IN-1 transport across independent sessions: source syntax is never target authority."""
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DagBank, T_DECL
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core import LiteralLaw, LiteralOp
from judgment_shell import Class, Expr, Fact, Session, Snapshot, TypeExpr, arrow, forall, iff, implies
from judgment_shell._ws_snapshots import _snapshot


def _core() raises -> Snapshot:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var view = w[].view()
    var top = view.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var theory = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), ts)
    _ = bank.submit(theory^.take())
    var checked = bank.check_view()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(UInt64.MAX), scratch)
    _ = bank.submit(rows_verdict(checked, verdict))
    var core_end = UInt64(bank.committed())
    return _snapshot(bank^, w, 0, core_end)


def _binary_base() raises -> Snapshot:
    var initial = Session.open(_core())
    var prop = initial.prop_type()
    _ = initial.symbol("g", arrow(prop, arrow(prop, prop)))
    return initial.seal()


def _class(d: Session, name: String) raises -> Class:
    var cb = d.class_(name)
    _ = cb.type_var(String("a_", name))
    return cb.finish(d.true_())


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
        var unary = arrow(self.t, self.t)
        var binary = arrow(self.t, unary)
        var relation = arrow(self.t, arrow(self.t, d.prop_type()))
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
            (LiteralLaw(1, 7), forall(x, forall(y, iff(self.le(x, y), lt(x, y) | (x == y))))),
        ]
        var out = List[Tuple[LiteralLaw, Fact]]()
        for i in range(len(stmts)):
            out.append((stmts[i][0], self.d.axiom(String("int.law", i), stmts[i][1])))
        return out^


def _literal_laws(session: Session) raises -> List[Tuple[LiteralLaw, Fact]]:
    var codes: List[LiteralLaw] = [LiteralLaw(0, 6), LiteralLaw(0, 7), LiteralLaw(1, 1), LiteralLaw(1, 2),
                                   LiteralLaw(1, 3), LiteralLaw(1, 4), LiteralLaw(1, 5), LiteralLaw(1, 6), LiteralLaw(1, 7)]
    var result = List[Tuple[LiteralLaw, Fact]]()
    for i in range(len(codes)):
        result.append((codes[i], session.import_fact(String("int.law", i))))
    return result^


def _literal_bindings(session: Session) raises -> List[Tuple[LiteralOp, Expr]]:
    var names: List[String] = ["zero", "one", "add", "mul", "neg", "lt", "le"]
    var codes: List[LiteralOp] = [LiteralOp.ZERO, LiteralOp.ONE, LiteralOp.ADD, LiteralOp.MUL, LiteralOp.NEG,
                                LiteralOp.LT, LiteralOp.LE]
    var result = List[Tuple[LiteralOp, Expr]]()
    for i in range(len(names)):
        result.append((codes[i], session.import_symbol(names[i])))
    return result^


def _top(session: Session) raises -> UInt64:
    return session._state[].ws[][].view().top()


def _decls(session: Session) raises -> UInt32:
    var view = session._state[].ws[][].view()
    return view.counts_at(view.top())[T_DECL]
