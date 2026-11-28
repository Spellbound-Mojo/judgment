"""One library change with two exports of one keyed statement under different names, and more (Rule L1, ST9.9).

The second export of a statement is not declared again: its name becomes
an alias of the statement the first provides (section 4), and a later
export's declaration follows the first's. Before, the second was declared,
the writer left it out as a restatement, and the next declaration's theory
still named it: "a published row cites a declaration the partition neither
owns nor imports" (S2's repro). Also: a later change that restates a base
theorem under a new name, with another export after it, aliases the base
provider's statement. Both versions load whole.

A change that replaces a base theorem's proof (I4b) and adds another
export of the same statement, in either order (S2's review): the replace
keeps the theorem's declaration identity, and the added name aliases the
statement, which the replacement provides. Each version loads whole.

The proofs are plain sequent rows (sym of a definition's equation).
"""
from std.memory import ArcPointer
from std.tempfile import mkdtemp

from termbank import Budget
from termbank.dag import DagBank, DeclId, DECL_DEFINITION, T_DECL
from judgment_core.checker_base import RULE_DEFINE_CONST, RULE_SYM
from judgment_shell import TheoremExport
from judgment_store import Library
from judgment_store._library_dir import _current
from judgment_store._st9_bank import _St9Core
from judgment_store._st9_library import _st9_load_into
from judgment_store._profiles import _profiled
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL
from std.testing import assert_equal, assert_true
from store.support.session import classical_session, name_of


def turned(definition: String, name: String) raises -> TheoremExport:
    # A fresh classical session: the definition's equation c = b turned to b = c, proved and exported.
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    var d = -1
    for i in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(i))) == DECL_DEFINITION and name_of(view, i) == definition:
            d = i
    var equation = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(d), 0], b)
    return session.export(session.prove(name, UInt64(st.engine.nd_row(RULE_SYM, [UInt64(equation)], b))), name)


def turned_thrice(definition: String, name: String) raises -> TheoremExport:
    # Another proof of `turned`'s statement: sym three times.
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    var d = -1
    for i in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(i))) == DECL_DEFINITION and name_of(view, i) == definition:
            d = i
    var row = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(d), 0], b)
    for _ in range(3):
        row = st.engine.nd_row(RULE_SYM, [UInt64(row)], b)
    return session.export(session.prove(name, UInt64(row)), name)


def count_theorems(lib: Library) raises -> Int:
    var n = 0
    for t in lib.theorems():
        if t.kind == "theorem":
            n += 1
    return n


def replace_and_add(path: String, added: String, replace_first: Bool) raises:
    """Replace repro.exists_a's proof and add another export of its statement as `added`, in the given order."""
    var before = Library.open(path)
    var a = before.find("repro.exists_a").value().copy()
    var change = before.change()
    if replace_first:
        change.replace("repro.exists_a", turned_thrice("core.exists", "repro.exists_a"))
        change.add(turned("core.exists", added))
    else:
        change.add(turned("core.exists", added))
        change.replace("repro.exists_a", turned_thrice("core.exists", "repro.exists_a"))
    _ = change.publish()
    var after = Library.open(path)
    var now = after.find("repro.exists_a").value().copy()
    var x = after.find(added)
    var order = String("replace first") if replace_first else String("add first")
    assert_true(now.sid == a.sid and now.provider == a.provider,
                String(order, ": the replaced theorem keeps its statement and declaration identity"))
    assert_true(Bool(x) and x.value().sid == a.sid and x.value().provider == a.provider,
                String(order, ": the added name aliases the statement the replacement provides"))
    assert_equal(count_theorems(after), count_theorems(before), String(order, ": no new theorem"))
    assert_true(whole(path) > 0, String(order, ": the version loads whole"))


def whole(path: String) raises -> Int:
    """Load the current version whole into a fresh bank over the classical profile, rechecked; its declarations."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    _ = _profiled(bank, w, core, PROFILE_CLASSICAL, b)
    return len(_st9_load_into(path, bank, w, core, 2, b).decls)


def main() raises:
    var path = String(mkdtemp(), "/lib")
    _ = Library.create(path, "classical")
    var lib = Library.open(path)
    var change = lib.change()
    change.add(turned("core.exists", "repro.exists_a"))  # keyed: ∃ is polymorphic
    change.add(turned("core.exists", "repro.exists_b"))  # the same statement again
    change.add(turned("core.not", "repro.not"))  # any third export
    _ = change.publish()
    var v1 = Library.open(path)
    var a = v1.find("repro.exists_a")
    var b = v1.find("repro.exists_b")
    var n = v1.find("repro.not")
    assert_true(Bool(a) and Bool(b) and Bool(n), "each export's name is found")
    assert_true(a.value().sid == b.value().sid, "the two names alias one statement")
    assert_true(not (a.value().sid == n.value().sid), "the third is another statement")
    assert_equal(count_theorems(v1), 2, "two theorems: the duplicate is not declared again")
    assert_true(whole(path) > 0, "the version loads whole")
    # A later change restating a base theorem under a new name, with another export after it.
    var change2 = Library.open(path).change()
    change2.add(turned("core.exists", "repro.exists_c"))
    change2.add(turned("core.not", "repro.not_again"))
    _ = change2.publish()
    var v2 = Library.open(path)
    var c = v2.find("repro.exists_c")
    var d = v2.find("repro.not_again")
    assert_true(Bool(c) and c.value().sid == a.value().sid, "a base statement's new name aliases it")
    assert_true(Bool(d) and d.value().sid == n.value().sid, "and the second export's too")
    assert_true(Bool(v2.find("repro.exists_a")), "the base's aliases stay")
    assert_true(whole(path) > 0, "the later version loads whole")
    # A replace and another export of the replaced theorem's statement, in both orders.
    replace_and_add(path, "repro.exists_j", True)
    replace_and_add(path, "repro.exists_k", False)
    print("library keyed duplicate: two names of one statement and a third export publish; a later restatement aliases its base statement;",
          " a replace with another export of its statement, in both orders")
