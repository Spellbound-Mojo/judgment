"""Every recipe operand dispatches its original payload exactly once, preserving a visitor's typed error."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell.ws_session import Session
from judgment_shell._dag_recipes import (
    ContextArg, DeclArg, DeclList, HypArg, LocalArg, Operand, OperandVisitor,
    RecipeStepRef, TermArg, TermPath, TermPaths, TypeArg, visit_operand,
)
from library.support.dag_identity import checked_bank


struct _Read(OperandVisitor):
    comptime Out = String
    comptime Err = LibError
    var session: ArcPointer[Session]
    var seen: List[Int]
    var refuse: Int

    def __init__(out self, session: ArcPointer[Session], refuse: Int = -1):
        self.session = session.copy()
        self.seen = List[Int]()
        self.refuse = refuse

    def _record(mut self, which: Int) raises LibError:
        self.seen.append(which)
        if which == self.refuse:
            raise LibError(LibErrorKind.NO_MATCH, String("visitor refusal ", which))

    def step(mut self, form: RecipeStepRef) raises LibError -> String:
        self._record(0)
        return String(form.index)

    def term(mut self, form: TermArg) raises LibError -> String:
        self._record(1)
        return form.term.format()

    def type_(mut self, form: TypeArg) raises LibError -> String:
        self._record(2)
        return form.type.format()

    def decl(mut self, form: DeclArg) raises LibError -> String:
        self._record(3)
        return self.session[].cite(form.fact).statement().format()

    def local(mut self, form: LocalArg) raises LibError -> String:
        self._record(4)
        return String(form.frame.context())

    def hyp(mut self, form: HypArg) raises LibError -> String:
        self._record(5)
        return String(form.frame.context())

    def context(mut self, form: ContextArg) raises LibError -> String:
        self._record(6)
        return String(form.frame.context())

    def decls(mut self, form: DeclList) raises LibError -> String:
        self._record(7)
        return String(form.constants[0].format(), ",", form.constants[1].format())

    def position(mut self, form: TermPath) raises LibError -> String:
        self._record(8)
        return String(form.path[0], ",", form.path[1])

    def positions(mut self, form: TermPaths) raises LibError -> String:
        self._record(9)
        return String(len(form.paths[0]), ";", form.paths[1][0])


def test_dispatch() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var ax = d.axiom("axiom_p", p)
    var fixed = d.fix(d.base(), "x", d.prop_type())
    var assumed = d.assume(fixed[0], q)
    var operands: List[Operand] = [
        Operand.step(RecipeStepRef(17)), Operand.term(p), Operand.type_(d.prop_type()), Operand.decl(ax),
        Operand.local(fixed[0]), Operand.hyp(assumed), Operand.context(d.base()),
        Operand.decls([p, q]), Operand.position([2, 0]), Operand.positions([[], [3]]),
    ]
    var expected: List[String] = ["17", "p", "Prop", "p", String(fixed[0].context()), String(assumed.context()),
                                 String(d.base().context()), "p,q", "2,0", "0;3"]
    var session = ArcPointer(d^)
    var read = _Read(session)
    for i in range(len(operands)):
        assert_equal(Int(operands[i].kind()), i, "the Never-error tag visitor follows the same dispatch")
        assert_equal(visit_operand(operands[i], read), expected[i], "the original payload")
    assert_equal(read.seen, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], "each form calls exactly its own visitor method")
    for i in range(len(operands)):
        var refusal = _Read(session, i)
        var got = -1
        var message = String()
        try:
            _ = visit_operand(operands[i], refusal)
        except e:
            got = Int(e.kind.code)
            message = e.message.copy()
        assert_equal(got, Int(LibErrorKind.NO_MATCH.code), "the visitor's typed error")
        assert_equal(message, String("visitor refusal ", i), "the visitor's message")
        assert_equal(refusal.seen, [i], "a raising method is called once")
        assert_equal(visit_operand(operands[i], read), expected[i], "dispatch never consumes the payload")
    _ = bank.committed()


def run() raises:
    """Run exhaustive operand dispatch checks."""
    test_dispatch()
    print("test_dag_operand_visitor: ok")


def main() raises:
    run()
