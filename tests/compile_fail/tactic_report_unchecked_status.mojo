# expect: cannot call function that may raise in a context that cannot raise
"""Constructing a report from a string requires handling validation failure."""
from judgment_shell import TacticReport


def main():
    var report = TacticReport("unknown", False)
    print(report.status())
