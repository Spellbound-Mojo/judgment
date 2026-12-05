# expect: cannot call function that may raise in a context that cannot raise
"""A numeric constructor requires handling validation failure."""
from judgment_search import SearchEvidence


def main():
    var invalid = SearchEvidence(UInt8(3))
    print(invalid)
