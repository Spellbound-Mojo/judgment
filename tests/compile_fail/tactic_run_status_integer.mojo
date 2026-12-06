# expect: is not a constructor of judgment_shell._dag_proof_tactics._RunStatusForm
"""An integer cannot construct the interpreter's closed run state."""
from judgment_shell._dag_proof_tactics import _RunStatus


def main():
    var status = _RunStatus(Int(0))
    _ = status
