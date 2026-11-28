# expect: invalid use of mutating method
"""The query's borrowed theorem store cannot be mutated."""
from termbank import Budget
from judgment_shell._dag_query import dag_query_view
from library.judgment_shell.dag_query_fixture import Workspace


def main() raises:
    var w = Workspace()
    var b = Budget(100_000_000)
    var fact = w.d.axiom("fact", w.p)
    var query = dag_query_view(w.d, w.store, w.facts, w.bundles, w.expanders, w.engines)
    _ = query.store().register(w.d, fact, None, b)
