# expect: value has no attribute 'index'
"""Queries expose their captured theory, not a borrowed head index."""
from judgment_shell._dag_query import dag_query_view
from library.judgment_shell.dag_query_fixture import Workspace


def main() raises:
    var w = Workspace()
    var query = dag_query_view(w.d, w.store, w.facts, w.bundles, w.expanders, w.engines)
    _ = query.index()
