"""Non-runnable helpers for captured-frame inspection and proof traversal."""
from termbank import Budget
from termbank.dag import HeadId, NodeId
from judgment_shell.errors import LibError
from judgment_shell._ws_rows import _atom_row, _settle
from judgment_shell._ws_handles import Expr, Frame
from judgment_shell.ws_session import Session
from judgment_shell._dag_equalities import Equality, abstract_equality, apply_equalities, read_equality
from judgment_shell._dag_traversal import DagEqualityWalker


def let_term(d: Session, lam: Expr, value: Expr) raises -> Expr:
    # Test-only physical let, using the same checked writer/settlement as the ordinary view fixture.
    ref st = d._state[]
    var view = st.ws[][].view()
    var node = NodeId(lam.node())
    var children: List[NodeId] = [view.child(node, 0), NodeId(value.node()), view.child(node, 1)]
    var budget = Budget(UInt64.MAX)
    var made = st.engine.w[].intern_node(HeadId(view.core().let_), 0, Span(children), budget)
    _settle(st)
    return Expr(d._state, st.epoch, _atom_row(st, made.index, "let", signature=st.syntax[lam._row].signature))


@fieldwise_init
struct AssumptionWalker(DagEqualityWalker):
    var target: UInt32
    var first: Frame
    var second: Frame
    var visits: Int

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[Equality]:
        if term.node() == self.target:
            self.visits += 1
            var premise = self.first if self.visits == 1 else self.second
            return read_equality(d.hypothesis(premise, at=frame))
        return None

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        return apply_equalities(d, frame, function, arguments, budget)

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        return abstract_equality(d, inner, body)
