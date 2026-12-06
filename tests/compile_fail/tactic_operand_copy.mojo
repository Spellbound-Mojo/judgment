# expect: invalid call to 'copy': violated constraint
"""Resolution results are moved through the fold, not copied."""
from judgment_shell._dag_proof_tactics import _DataValue, _OperandMissing


def main():
    var value = _DataValue(_OperandMissing())
    var duplicate = value.copy()
