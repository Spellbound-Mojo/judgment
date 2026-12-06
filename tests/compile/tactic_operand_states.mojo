# output:
"""Integer, missing and traversal states are constructible; expression operands run in the Library gate."""
from judgment_shell._dag_proof_tactics import (
    _DataValue, _OperandInteger, _OperandMissing,
    _ResolutionPhase, _Resolving, _ResolutionStopped,
)


def main():
    var values = [_DataValue(_OperandInteger(1)), _DataValue(_OperandMissing())]
    var phases = [_ResolutionPhase(_Resolving()), _ResolutionPhase(_ResolutionStopped())]
    _ = (values^, phases^)
