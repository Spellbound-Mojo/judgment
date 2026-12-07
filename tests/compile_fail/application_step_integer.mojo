# expect: is not a constructor of judgment_shell._dag_proof_state._ApplicationForm
"""An application step cannot be a raw integer discriminator."""
from judgment_shell._dag_proof_state import _DagApplyStep


def main():
    var step = _DagApplyStep(0)
    _ = step
