"""A numeric program: the operations of a selected syntax graph, in row order, and its roots. Kernel-free: the
proof-DAG session's compiler (`_dag_numeric`) builds it, and the evaluator (`_numeric_run`) reads it.
"""
from apn_mojo import Rational
from termbank import TermId
from ._op_codes import _OpCode
from ._syntax_payload import _SyntaxPayload


@fieldwise_init
struct _Op(Copyable, _SyntaxPayload):
    var code: _OpCode
    var args: List[Int]
    var literal: Optional[Rational]
    var assignment: Int
    var node: TermId

    def set_children(mut self, children: List[Int]):
        self.args = children.copy()


@fieldwise_init
struct _Program(Copyable):
    var ops: List[_Op]
    var roots: List[Int]
