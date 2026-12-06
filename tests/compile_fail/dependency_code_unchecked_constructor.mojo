# expect: cannot call function that may raise in a context that cannot raise
"""Numeric dependency construction requires handling validation failure."""
from judgment_shell import DependencyClass


def main():
    var category = DependencyClass(11)
    print(category)
