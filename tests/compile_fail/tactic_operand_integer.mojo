# expect: is not a constructor of judgment_shell._dag_proof_tactics._DataValueForm
"""An unclassified integer cannot stand in for a resolved operand."""
from judgment_shell._dag_proof_tactics import _DataValue


def main():
    var value = _DataValue(Int(0))
    _ = value
