# expect: cannot call function that may raise in a context that cannot raise
"""Numeric evidence construction requires handling validation failure."""
from judgment_shell import EvidenceLevel


def main():
    var level = EvidenceLevel(2)
    print(level)
