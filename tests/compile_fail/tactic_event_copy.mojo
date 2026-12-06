# expect: invalid call to 'copy': violated constraint
"""Interpreter continuations own their payloads and cannot be copied."""
from judgment_shell._dag_proof_tactics import _DagEvent, _RequireClosed


def main():
    var event = _DagEvent(_RequireClosed())
    var duplicate = event.copy()
