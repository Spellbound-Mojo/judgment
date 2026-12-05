# error-regex: fp\.match: constructor Ready has no clause that cannot decline
"""Removing a closed alternative's clause must fail compilation."""
import fp
from types_and_traversal import Ready, Status, waiting_value
from fp.adt import Choice


def main():
    var status: Choice[Status] = Ready(7)
    _ = fp.match(status, waiting_value)
