# expect: is not a constructor of judgment_shell._dag_proof_infer._EvidenceForm
"""A resolved theorem source cannot omit its evidence."""
from judgment_shell import Step
from judgment_shell._dag_proof_infer import _ResolvedEvidence


def main():
    var source = _ResolvedEvidence(Optional[Step]())
    _ = source
