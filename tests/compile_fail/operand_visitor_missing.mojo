# expect: 'NoPositions' does not implement all requirements for 'OperandVisitor'
"""L2: a read of recipe operands that lacks a form, here several paths, does not compile, so no form falls through to another's case."""
from judgment_shell import ContextArg, DeclArg, DeclList, HypArg, LocalArg, OperandVisitor, RecipeStepRef, TermArg, TermPath, TypeArg


struct NoPositions(OperandVisitor):
    comptime Out = Int
    comptime Err = Never

    def __init__(out self):
        pass

    def step(mut self, form: RecipeStepRef) -> Int:
        return 0

    def term(mut self, form: TermArg) -> Int:
        return 0

    def type_(mut self, form: TypeArg) -> Int:
        return 0

    def decl(mut self, form: DeclArg) -> Int:
        return 0

    def local(mut self, form: LocalArg) -> Int:
        return 0

    def hyp(mut self, form: HypArg) -> Int:
        return 0

    def context(mut self, form: ContextArg) -> Int:
        return 0

    def decls(mut self, form: DeclList) -> Int:
        return 0

    def position(mut self, form: TermPath) -> Int:
        return 0


def main():
    var v = NoPositions()
    _ = v^
