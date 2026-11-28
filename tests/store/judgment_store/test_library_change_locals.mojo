"""Export replay of locals (`_library_change`, ST7.6): fixed locals are replayed by `fix` with their names (TD1.7).

Two session theorems over the classical profile, each from its own
session, published by one change:

- `locals.both`: (∀x:bool. x = x) ∧ (∀x:bool. x ⇒ x), both x fixed over
  the session's base frame: one binding site, one local in the session;
- `locals.nested`: ∀x:bool. ∀y:bool. x = x, y fixed over x's fix frame,
  one level deeper.

The replay fixes each export's locals by name and type over the replay's
base frame, which moves to the theory after each declared theorem. So
the change's partitions store one `LOCAL` row of x : bool per export,
each over its own base frame, and one of y over the second x's fix
frame, each followed by its fix frame. The version loads whole and both
names are found.

Not tested, because no export can carry them today: an ACU spine over
locals replayed at another depth (an ACU spine over locals at another depth), since no
profile or article declares an ACU operator and `Session.export` refuses a
session's own declarations; and a free local without its fix frame, since
an exported local always comes with the frame its contexts reach. The
replay's free-variable branch stays as defensive code.
"""
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank
from judgment_core.checker_base import RULE_AND_INTRO, RULE_EQ_REFL, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_INTRO
from judgment_shell import TheoremExport
from judgment_store import Library
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL
from judgment_store._profiles import _profiled
from judgment_store._library_dir import _current
from judgment_store._manifest import _decode_manifest
from judgment_store._st9_bank import _St9Core
from judgment_store._st9_codec import _st9_decode_after
from judgment_store._st9_library import _st9_load_into
from judgment_store._st9_partition import _st9_read_partition
from judgment_store._st9_rows import _T_CONTEXT, _T_LOCAL
from store.support.session import classical_session


def exported(name: String, nested: Bool) raises -> TheoremExport:
    """A fresh classical session's theorem `name`: (∀x. x = x) ∧ (∀x. x ⇒ x), or ∀x. ∀y. x = x when `nested`."""
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var prop = UInt64(st.engine.w[].view().core().prop)
    var x_name = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var x = st.engine.nd_fix(st.engine.top, UInt64(x_name.index), prop, b)
    var xt = st.engine.variable_term(UInt64(x[0]), b)
    var top: UInt32
    if nested:
        var y_name = st.engine.w[].intern_bytes(String("y").as_bytes(), b)
        var y = st.engine.nd_fix(x[1], UInt64(y_name.index), prop, b)
        var inner = st.engine.nd_row(RULE_EQ_REFL, [UInt64(y[1]), xt], b)
        var row = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(y[0]), UInt64(inner)], b)
        top = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(x[0]), UInt64(row)], b)
    else:
        var refl = st.engine.nd_row(RULE_EQ_REFL, [UInt64(x[1]), xt], b)
        var left = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(x[0]), UInt64(refl)], b)
        # x again: the same name, type and frame, so the same local and frame.
        var again = st.engine.nd_fix(st.engine.top, UInt64(x_name.index), prop, b)
        assert_true(again[0] == x[0] and again[1] == x[1], "one binding site, one local")
        var a = st.engine.nd_assume(x[1], xt, b)
        var h = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b)
        var imp = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(a), UInt64(h)], b)
        var right = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(x[0]), UInt64(imp)], b)
        top = st.engine.nd_row(RULE_AND_INTRO, [UInt64(left), UInt64(right)], b)
    return session.export(session.prove(name, UInt64(top)), name)


def bool_locals(path: String, name: String) raises -> Int:
    """The `LOCAL` rows named `name` of the current version's partitions whose type is `y`'s, bool; every `LOCAL` row
    is checked to be followed by its fix frame."""
    var b = Budget(UInt64.MAX)
    var data: List[UInt8]
    with open(String(path, "/manifests/", _current(path).value(), ".jlm"), "r") as f:
        data = f.read_bytes()
    var m = _decode_manifest(data, b)
    var prior = List[UInt8]()
    var names = List[String]()
    var types = List[Int]()
    for p in m.partitions:
        if p.detached:
            prior.clear()
        var file: List[UInt8]
        with open(String(path, "/parts/", p.file, ".jlp"), "r") as f:
            file = f.read_bytes()
        var sections = _st9_read_partition(file, b)
        var rows = _st9_decode_after(sections.directory, sections.blocks, None, Span(prior),
                                     (len(sections.contents[0]) - 4) // 32, p.declarations, b)
        for r in range(rows.base, rows.end()):
            if rows.tag(r) == _T_LOCAL:
                assert_true(r + 1 < rows.end() and rows.tag(r + 1) == _T_CONTEXT and rows.op(r + 1, 1) == 1,
                            "a LOCAL row is followed by its fix frame")
                var at = Int(rows.op(r, 1))
                if at >= rows.base:
                    var start = rows.byte_start(at)
                    names.append(String(unsafe_from_utf8=Span(rows.bytes)[start:start + rows.byte_count(at)]))
                    types.append(Int(rows.op(r, 0)))
            prior.append(rows.tag(r))
    var bool_type = -1
    for i in range(len(names)):
        if names[i] == "y":
            bool_type = types[i]
    assert_true(bool_type >= 0, "y is stored")
    var n = 0
    for i in range(len(names)):
        if names[i] == name and types[i] == bool_type:
            n += 1
    return n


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
    var change = Library.open(path).change()
    change.add(exported("locals.both", False))
    change.add(exported("locals.nested", True))
    _ = change.publish()
    var lib = Library.open(path)
    for name in ["locals.both", "locals.nested"]:
        assert_true(Bool(lib.find(name)), String(name, " is found"))
    assert_equal(bool_locals(path, "x"), 2, "x : bool, one binding site per export")
    assert_equal(bool_locals(path, "y"), 1, "y : bool over the second x's frame")
    assert_equal(whole(path), 2, "the version loads whole: two theorems")
    print("library change: fixed locals replayed by binding site: one x per export over its base frame, y over x's;",
          "the version loads whole")
