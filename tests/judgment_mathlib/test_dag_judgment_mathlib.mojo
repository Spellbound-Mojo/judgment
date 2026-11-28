"""The judgment_mathlib port over a proof-DAG session (P5.2, item 2), on the committed fixture.

1. **The fixture.** The committed library (`fixtures/dag_judgment_mathlib`) opens at `FIXTURE_VERSION`, and converting its
   article again in a scratch directory publishes the same version (G1), and the committed article is the generator's:
   the fixture is in step with its generator.
2. **The pinned version.** `judgment_mathlib_version()` is `JUDGMENT_MATHLIB_VERSION`. Both ways in open the pin unless the caller
   names a version, so on the fixture, which does not hold it, both are refused (`FORMAT`); the snapshot route refuses
   a library over another profile (`LIBRARY`). The path is `JUDGMENT_MATHLIB`, else the default directory, an empty
   value counting as unset.
3. **Statements.** `scalar_roots` finds the two `scalar_x82_*` roots by `root_name`, charged per theorem (`LIMIT`);
   `open_judgment_mathlib` imports them statement-only. Their closure (`Real.real`, `Groups.zero_class.zero`, the
   two-argument `Product_Type.prod`, the polymorphic `Product_Type.Pair`) and the profile's own `HOL.type` and
   `classical.epsilon` resolve by kind and theory-qualified name, and `judgment_mathlib_entities` gives the `(kind, name,
   session name)` rows Scalar's `_DagNatives` records; `Transcendental.pi`, outside the closure, and an unknown name
   do not. `judgment_mathlib_entities` refuses (`NO_MATCH`) naming the first that does not, leaving no transaction open; an
   unknown kind is `SHAPE`.
4. **Refusals are not answers.** On a closed session (a merged fork) lookups raise `SHAPE`, and on an exhausted
   allowance (the smallest fork that opens) `LIMIT`, instead of answering "none".
5. **The whole version.** `open_judgment_mathlib_snapshot` loads and rechecks the fixture; the roots are the session's facts
   by library name, and all the article's entities, `Transcendental.pi` too, resolve there.
6. **The real library.** With the library at its default directory or `JUDGMENT_MATHLIB`, the 35 Scalar roots import from
   its pinned version and the model's 26 entities (test_dag_model's list) and `HOL.type` resolve; otherwise the step
   says it is skipped.
"""
from std.os import listdir, remove, rmdir
from std.os.path import isdir, join
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from judgment_shell import LibErrorKind, lambda_
from judgment_store import Identity, Library, StoreErrorKind
from scalar_tests.support.judgment_mathlib import (
    JUDGMENT_MATHLIB_VERSION, JudgmentMathlib, judgment_mathlib_entities, judgment_mathlib_full_name, judgment_mathlib_path,
    judgment_mathlib_version, open_judgment_mathlib, open_judgment_mathlib_snapshot, root_name, root_theory, scalar_roots,
)
from scalar_tests.support.judgment_mathlib import _library_path
from judgment_mathlib.fixtures.dag_judgment_mathlib import FIXTURE_ARTICLE, FIXTURE_LIBRARY, FIXTURE_VERSION, article, build
from termbank import Budget


def remove_tree(path: String) raises:
    for name in listdir(path):
        var child = join(path, name)
        if isdir(child):
            remove_tree(child)
        else:
            remove(child)
    rmdir(path)


comptime T1 = "judgment_mathlib.judgment_mathlib.scalar_x82_t1"
comptime T2 = "judgment_mathlib.judgment_mathlib.scalar_x82_t2"
comptime OTHER = "judgment_mathlib.judgment_mathlib.other_root"


def fixture() raises:
    var expected = Identity.from_hex(FIXTURE_VERSION)
    var library = Library.open(FIXTURE_LIBRARY, Optional(expected))
    assert_true(library.version() == expected, "the committed fixture is at FIXTURE_VERSION")
    var committed: String
    with open(FIXTURE_ARTICLE, "r") as f:
        committed = f.read()
    assert_equal(committed, article(), "the committed article is the generator's")
    var dir = mkdtemp()
    var again = build(String(dir, "/dag_judgment_mathlib.art"), String(dir, "/dag_judgment_mathlib"))
    remove_tree(dir)
    assert_true(again == expected, "converting the article again publishes the same version")
    print("dag judgment_mathlib: the committed fixture is at its version, and the generator reproduces it")


comptime NOT_HELD = "is not CURRENT or an ancestor of it"


def _refused(path: String, version: Identity) -> Bool:
    # Whether opening the version is refused because the directory does not hold it (`FORMAT`).
    try:
        _ = Library.open(path, Optional(version))
        return False
    except e:
        return e.kind == StoreErrorKind.FORMAT and NOT_HELD in String(e)


def pinned() raises:
    var budget = Budget(UInt64.MAX)
    assert_equal(String(judgment_mathlib_version()), JUDGMENT_MATHLIB_VERSION, "the pin")
    assert_true(_refused(FIXTURE_LIBRARY, judgment_mathlib_version()), "the fixture does not hold the pinned version")
    # Without an explicit version, both ways in open the pin, which the fixture does not hold.
    var kind = StoreErrorKind.KERNEL
    try:
        _ = open_judgment_mathlib(FIXTURE_LIBRARY, [T1], budget)
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.FORMAT, "open_judgment_mathlib takes the pin")
    kind = StoreErrorKind.KERNEL
    try:
        _ = open_judgment_mathlib_snapshot(FIXTURE_LIBRARY, budget)
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.FORMAT, "open_judgment_mathlib_snapshot takes the pin")
    # A library over another profile: the snapshot route refuses it (`LIBRARY`).
    var dir = mkdtemp()
    var classical = Library.create(String(dir, "/classical"), "classical")
    kind = StoreErrorKind.KERNEL
    try:
        _ = open_judgment_mathlib_snapshot(String(dir, "/classical"), budget, version=Optional(classical.version()))
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.LIBRARY, "a library over the classical profile is refused")
    # The statement route, over the library's profile snapshot, refuses it too.
    kind = StoreErrorKind.KERNEL
    try:
        _ = open_judgment_mathlib(String(dir, "/classical"), List[String](), budget, version=Optional(classical.version()))
    except e:
        kind = e.kind
    remove_tree(dir)
    assert_true(kind == StoreErrorKind.LIBRARY, "the statement route refuses the classical profile")
    # The path: JUDGMENT_MATHLIB before its alias, an empty value as unset.
    assert_equal(_library_path("a", "/nonexistent").value(), "a")
    assert_false(Bool(_library_path("", "/nonexistent")), "no explicit path and no library at the default: none")
    print("dag judgment_mathlib: both ways in open the pinned version unless told otherwise; another profile is refused")


def _open_fixture(mut budget: Budget) raises -> JudgmentMathlib:
    var version = Identity.from_hex(FIXTURE_VERSION)
    var wanted = scalar_roots(Library.open(FIXTURE_LIBRARY, Optional(version)), budget)
    return open_judgment_mathlib(FIXTURE_LIBRARY, wanted, budget, version=Optional(version))


def statements() raises:
    var budget = Budget(UInt64.MAX)
    var version = Identity.from_hex(FIXTURE_VERSION)
    var wanted = scalar_roots(Library.open(FIXTURE_LIBRARY, Optional(version)), budget)
    assert_equal(len(wanted), 2, "two scalar_x82_* roots")
    assert_equal(wanted[0], T1, "named by its source, normalized")
    assert_equal(wanted[0], root_name("scalar_x82_T1"))
    assert_equal(root_theory(), "judgment_mathlib.judgment_mathlib")
    assert_equal(wanted[1], T2)
    var short = Budget(2)
    var kind = StoreErrorKind.KERNEL
    try:
        _ = scalar_roots(Library.open(FIXTURE_LIBRARY, Optional(version)), short)
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.LIMIT, "listing the roots is charged: three theorems, two units")
    var m = open_judgment_mathlib(FIXTURE_LIBRARY, wanted, budget, version=Optional(version))
    assert_true(Bool(m.root(T1).imported()), "imported statement-only")
    assert_equal(m.full_name("type", "Real.real").value(), "Isabelle.Isabelle2025-2.HOL.type.Real.real")
    assert_equal(m.full_name("constant", "Groups.zero_class.zero").value(),
                 "Isabelle.Isabelle2025-2.HOL.constant.Groups.zero_class.zero")
    assert_equal(m.full_name("type", "Product_Type.prod").value(), "Isabelle.Isabelle2025-2.HOL.type.Product_Type.prod",
                 "a type of two arguments")
    assert_equal(m.full_name("constant", "Product_Type.Pair").value(),
                 "Isabelle.Isabelle2025-2.HOL.constant.Product_Type.Pair", "a polymorphic constant")
    _ = m.constant("Product_Type.Pair", [m.type("Real.real"), m.type("Real.real")])
    assert_equal(m.full_name("class", "HOL.type").value(), "HOL.type", "the profile's class")
    assert_equal(m.full_name("constant", "classical.epsilon").value(), "classical.epsilon", "the profile's choice")
    _ = m.class_("HOL.type")
    _ = m.type("Real.real")
    _ = m.constant("Groups.zero_class.zero")
    var rows = judgment_mathlib_entities(m.session, [("type", "Real.real"), ("constant", "Groups.zero_class.zero"),
                                            ("constant", "classical.epsilon"), ("type", "Product_Type.prod")])
    assert_equal(len(rows), 4)
    assert_equal(rows[0][2], "Isabelle.Isabelle2025-2.HOL.type.Real.real")
    assert_equal(rows[1][1], "Groups.zero_class.zero")
    assert_equal(rows[2][2], "classical.epsilon")
    assert_false(Bool(m.full_name("constant", "Transcendental.pi")), "pi is only in the other root's closure")
    assert_false(Bool(m.full_name("type", "Complex.complex")), "an unknown type")
    assert_false(Bool(m.full_name("class", "Real.real")), "no class of that name")
    var lib_kind = LibErrorKind.KERNEL
    var message = String()
    try:
        _ = judgment_mathlib_entities(m.session, [("type", "Real.real"), ("constant", "Transcendental.pi")])
    except e:
        lib_kind = e.kind
        message = String(e)
    assert_true(lib_kind == LibErrorKind.NO_MATCH, "an entity that does not resolve: NO_MATCH")
    assert_true("constant Transcendental.pi" in message, String("refused naming pi: ", message))
    # The probes' transaction was discarded: a snapshot, refused while one is open, can be taken.
    _ = m.session.snapshot()
    lib_kind = LibErrorKind.KERNEL
    try:
        _ = m.full_name("theorem", "Real.real")
    except e:
        lib_kind = e.kind
    assert_true(lib_kind == LibErrorKind.SHAPE, "an unknown kind: SHAPE")
    lib_kind = LibErrorKind.KERNEL
    try:
        _ = m.constant("Transcendental.pi")
    except e:
        lib_kind = e.kind
    assert_true(lib_kind == LibErrorKind.NO_MATCH, "a constant outside the closure is refused")
    print("dag judgment_mathlib: the scalar roots imported statement-only; their closure and the profile resolve by name,",
          "other names do not, and a failed lookup leaves no transaction open")


def closed_and_limit() raises:
    var budget = Budget(UInt64.MAX)
    var m = _open_fixture(budget)
    # A closed session: a fork merged back. Its lookups are refused (SHAPE), not answered "none".
    var fork = m.session.fork()
    m.session.merge(fork)
    var kind = LibErrorKind.KERNEL
    try:
        _ = judgment_mathlib_full_name(fork, "class", "HOL.type")
    except e:
        kind = e.kind
    assert_true(kind == LibErrorKind.SHAPE, "a closed session's class lookup is refused")
    kind = LibErrorKind.KERNEL
    try:
        _ = judgment_mathlib_entities(fork, [("type", "Real.real")])
    except e:
        kind = e.kind
    assert_true(kind == LibErrorKind.SHAPE, "a closed session's entities are refused")
    # An exhausted allowance: the smallest fork that opens has nothing left, and a lookup raises LIMIT.
    var low = UInt64(0)
    var high = UInt64(1)
    while True:
        try:
            _ = m.session.fork(high)
            break
        except e:
            assert_true(e.kind == LibErrorKind.LIMIT, "a fork refused for its allowance")
            low = high
            high *= 2
    while high - low > 1:
        var mid = low + (high - low) // 2
        try:
            _ = m.session.fork(mid)
            high = mid
        except:
            low = mid
    var spent = m.session.fork(high)
    kind = LibErrorKind.KERNEL
    try:
        _ = judgment_mathlib_full_name(spent, "type", "Real.real")
    except e:
        kind = e.kind
    assert_true(kind == LibErrorKind.LIMIT, "a lookup on an exhausted allowance raises LIMIT, not none")
    print("dag judgment_mathlib: a closed session's lookups raise SHAPE and an exhausted one's LIMIT")


def snapshot() raises:
    var budget = Budget(UInt64.MAX)
    var version = Identity.from_hex(FIXTURE_VERSION)
    var session = open_judgment_mathlib_snapshot(FIXTURE_LIBRARY, budget, 2, version=Optional(version))
    _ = session.import_fact(T1)
    _ = session.import_fact(OTHER)
    _ = session.import_fact(T2)
    assert_equal(judgment_mathlib_full_name(session, "constant", "Transcendental.pi").value(),
                 "Isabelle.Isabelle2025-2.HOL.constant.Transcendental.pi", "the whole version holds pi")
    var rows = judgment_mathlib_entities(session, [("type", "Real.real"), ("constant", "Groups.zero_class.zero"),
                                          ("constant", "Transcendental.pi"), ("class", "HOL.type"),
                                          ("constant", "classical.epsilon"), ("constant", "Product_Type.Pair")])
    assert_equal(rows[0][2], "Isabelle.Isabelle2025-2.HOL.type.Real.real")
    assert_equal(rows[1][2], "Isabelle.Isabelle2025-2.HOL.constant.Groups.zero_class.zero")
    assert_equal(rows[3][2], "HOL.type")
    # The Isabelle profile's class `HOL.type` has its predicate's definition (defineConst [d, 1] after its
    # definitionThm), so a membership is proved from it: here `HOL.type` of `bool` (S4's X8.2 route).
    var ht = session.import_class("HOL.type")
    var base = session.base()
    var membership = ht.membership(session.prop_type())
    var applied = session.congruence(ht.definition_at(session.prop_type()),
                                     [session.eq_refl(base, ht.token(session.prop_type()))])
    var reduced = session.convert(applied, membership == session.true_())
    var b = session.bound_var("b", session.prop_type())
    var substituted = session.eq_subst(lambda_(b, b), session.eq_sym(reduced), session.truth(base))
    assert_equal(session.convert(substituted, membership).statement().format(), membership.format(),
                 "HOL.type(bool), from the profile class's definition")
    print("dag judgment_mathlib: the whole version loads and rechecks; the roots are facts and the article's entities resolve")


def real_library() raises:
    var path = judgment_mathlib_path()
    if not path:
        print("real v6: skipped (no library at JUDGMENT_MATHLIB or the default directory)")
        return
    var budget = Budget(UInt64.MAX)
    var library = Library.open(path.value(), Optional(judgment_mathlib_version()))
    assert_true(library.version() == judgment_mathlib_version(), "the directory holds the pinned version")
    var wanted = scalar_roots(library, budget)
    assert_equal(len(wanted), 35, "the 35 scalar_x82_* roots")
    var m = open_judgment_mathlib(path.value(), wanted, budget)
    # The entities Scalar's model reads (test_dag_model's `_model_natives`), and the profile's class.
    var rows = judgment_mathlib_entities(m.session, [
        ("type", "Nat.nat"), ("type", "Real.real"), ("type", "Complex.complex"), ("type", "Product_Type.prod"),
        ("constant", "Groups.zero_class.zero"), ("constant", "Groups.one_class.one"), ("constant", "Nat.Suc"),
        ("constant", "Real_Vector_Spaces.norm_class.norm"), ("constant", "Product_Type.Pair"),
        ("constant", "Product_Type.prod.fst"), ("constant", "Product_Type.prod.snd"),
        ("constant", "Complex.complex.Re"), ("constant", "Complex.complex.Im"),
        ("constant", "Complex.imaginary_unit"), ("constant", "Orderings.ord_class.less"),
        ("constant", "Real_Vector_Spaces.of_real"), ("constant", "Rings.divide_class.divide"),
        ("constant", "Groups.uminus_class.uminus"), ("constant", "Groups.plus_class.plus"),
        ("constant", "Groups.times_class.times"), ("constant", "Fields.inverse_class.inverse"),
        ("constant", "Transcendental.powr"), ("constant", "Transcendental.ln_class.ln"),
        ("constant", "Transcendental.exp"), ("constant", "Transcendental.pi"), ("constant", "classical.epsilon"),
        ("class", "HOL.type")])
    assert_equal(len(rows), 27)
    print("real v6: 35 roots, 26 entities, version", judgment_mathlib_version())


def main() raises:
    fixture()
    pinned()
    statements()
    closed_and_limit()
    snapshot()
    real_library()
    print("test_dag_judgment_mathlib: ok")
