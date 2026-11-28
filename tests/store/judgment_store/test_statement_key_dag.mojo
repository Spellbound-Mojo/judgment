"""The checker's statement key (Definition I-5) on statements with several type variables.

Closed statements with two and three type variables are built through the
construction engine in a DAG bank and keyed. The key's structural hash is
invariant under type-variable renaming and its variable order is deterministic
and content-based (T1.6).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_core import ScratchLimits, Scratch, DagCheckView, statement_key
from judgment_core.checker_terms import t_shash
from judgment_store._construction_dag import _DagConstruction
from judgment_store._isabelle_foundation_dag import _Terms
from store.support.st9_bank import Core


def _dag(three: Bool, a_name: StaticString, b_name: StaticString, c_name: StaticString) raises -> List[UInt64]:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    var budget = Budget(UInt64.MAX)
    var e = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var t = _Terms(w)
    var ft = t.arrow(e, t.tvar(e, a_name, budget), t.tvar(e, b_name, budget), budget)
    if three:
        ft = t.arrow(e, ft, t.tvar(e, c_name, budget), budget)
    var f = t.local(e, "f", ft, budget)
    var fv = t.var(e, f, budget)
    var all = t.quantifier(e, "Data.Bool.!", f, ft, t.eq(e, ft, fv, fv, budget), budget)
    _ = w[].publish()
    var v = DagCheckView.producing(w[].view(), core.root)
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    s.steps = UInt64.MAX
    var key = statement_key(v, s, core.root, UInt64(all))
    var out: List[UInt64] = [t_shash(v, s, UInt64(all)), t_shash(v, s, key.node)]
    for i in range(key.count):
        out.append(t_shash(v, s, s.words[key.order_start + i]))
    return out^


def run() raises:
    """Run the test's checks."""
    for three in [False, True]:
        var expected_vars = 3 if three else 2
        var first = _dag(three, "A", "B", "C")
        var again = _dag(three, "A", "B", "C")
        var renamed = _dag(three, "X", "Y", "Z")
        assert_equal(len(first), 2 + expected_vars, "statement hash, key hash, and type-variable order")
        assert_equal(len(renamed), len(first), "same number of type variables after renaming")
        for i in range(len(first)):
            assert_equal(first[i], again[i], "deterministic hashes")
        assert_true(first[0] != renamed[0], "distinct variable names produce distinct raw statement hashes")
        assert_equal(first[1], renamed[1], "statement key is invariant under type-variable renaming")
        for i in range(2, len(first)):
            for j in range(i + 1, len(first)):
                assert_true(first[i] != first[j], "ordered type variables are distinct")


def main() raises:
    run()
    print("statement keys: DAG keys verified for two and three type variables")
