"""TD1.7 binding sites in termbank.dag: a local is its frame, type and name, and a local atom's structural hash is the
T1.5 fold over the `local` head's key, its binding depth, its name's hash and its type's hash, so two banks that build
one chain in different id layouts agree on it; sibling workspaces that fix one binding site commit onto one local;
workspaces open any number of children; forks dropped on workers in any order leave the same rows. Also run in the `weak_hash` build."""
from std.memory import ArcPointer
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime import run as run_io
from termbank import BankErrorKind, Budget, combine, fnv1a64
from termbank.dag import (
    AnswerRow, CtxId, DSetId, DagBank, DagLimits, DagWriter, DeclId, FactRow, HeadId, LocalId, NodeId, PoolId, T_CONTEXT, T_LOCAL,
    TheoryId, VERDICT_THEORY, Verdict, Workspace,
)

comptime WEAK = get_defined_string["TEST_VARIANT", ""]() == "weak_hash"


def _budget() -> Budget:
    return Budget(UInt64.MAX)


struct _Chain(Movable):
    """A bank with a `local` head, a type, a root frame and a chain of fixes."""

    var bank: DagBank
    var w: DagWriter
    var local: HeadId
    var nat: NodeId
    var bool_: NodeId
    var root: CtxId
    var none: DSetId

    def __init__(out self, padding: Int) raises:
        # `padding` unrelated rows first, so that ids differ between two chains of equal content.
        self.bank = DagBank()
        self.w = self.bank.writer()
        var b = _budget()
        var lit = self.w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
        for i in range(padding):
            _ = self.w.intern_node(lit, UInt64(1000 + i), Span(List[NodeId]()), b)
            _ = self.w.intern_bytes(String("pad", i).as_bytes(), b)
        self.local = self.w.register_head(String("local").as_bytes(), 0, False, 1, 0, False, 1, DeclId.none(), b, local=True)
        var ty = self.w.register_head(String("type").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
        self.nat = self.w.intern_node(ty, 1, Span(List[NodeId]()), b)
        self.bool_ = self.w.intern_node(ty, 2, Span(List[NodeId]()), b)
        var theory = self.w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
        self.none = self.w.intern_dset(Span(List[UInt64]()), b)
        self.root = self.w.intern_context(CtxId.none(), theory, self.none)

    def name(mut self, text: String) raises -> PoolId:
        var b = _budget()
        return self.w.intern_bytes(text.as_bytes(), b)

    def atom(mut self, l: LocalId) raises -> NodeId:
        var b = _budget()
        return self.w.intern_node(self.local, UInt64(l.index), Span(List[NodeId]()), b)

    def shash(mut self, n: NodeId) raises -> UInt64:
        _ = self.w.publish()
        return self.bank.check_view().node(n).shash


def _expected(depth: UInt32, name: String, type_hash: UInt64) -> UInt64:
    # T1.5's fold, written out: the `local` head's key, then depth, name hash and type hash.
    var key = fnv1a64(String("local").as_bytes())
    return combine(combine(combine(combine(0, key), UInt64(depth)), fnv1a64(name.as_bytes())), type_hash)


def _hash() raises:
    """A local atom's hash is the fold of T1.5, and depends on content, not on ids."""
    var a = _Chain(0)
    var b = _Chain(7)  # Seven rows of padding: other ids for the same chain.
    var xa = a.w.fix(a.root, a.nat, a.name("x"), a.none)
    var xb = b.w.fix(b.root, b.nat, b.name("x"), b.none)
    var ya = a.w.fix(xa[1], a.bool_, a.name("y"), a.none)
    var yb = b.w.fix(xb[1], b.bool_, b.name("y"), b.none)
    var ha = a.shash(a.atom(ya[0]))
    var hb = b.shash(b.atom(yb[0]))
    comptime if WEAK:
        assert_equal(ha, 0, "weak_hash: every structural hash is 0")
    else:
        assert_equal(ha, _expected(2, "y", a.bank.check_view().node(a.bool_).shash), "the T1.5 fold at depth 2")
    assert_equal(ha, hb, "one chain in two id layouts: one hash")
    assert_equal(a.bank.check_view().local_depth(ya[0]), UInt32(2), "y is fixed over x's frame")
    # Siblings at one depth with different names or types hash apart (G3).
    var p = a.w.fix(a.root, a.nat, a.name("p"), a.none)
    var q = a.w.fix(a.root, a.nat, a.name("q"), a.none)
    var r = a.w.fix(a.root, a.bool_, a.name("p"), a.none)
    var hp = a.shash(a.atom(p[0]))
    var hq = a.shash(a.atom(q[0]))
    var hr = a.shash(a.atom(r[0]))
    comptime if not WEAK:
        assert_true(hp != hq and hp != hr and hq != hr, "siblings of other names or types hash apart")
    # Interning a local atom again gives the same node.
    assert_equal(a.atom(p[0]).index, a.atom(p[0]).index, "a local atom is deduplicated")


def _siblings() raises:
    """Two sibling workspaces fix one binding site and commit in turn: the second maps onto the first's rows."""
    var c = _Chain(0)
    var b = _budget()
    var x = c.name("x")
    var top = c.w.publish()
    _ = c.bank.submit(Verdict(c.bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var one = c.bank.workspace(c.bank.check_view())
    var two = c.bank.workspace(c.bank.check_view())
    var f1 = one.writer().fix(c.root, c.nat, x, c.none)
    var f2 = two.writer().fix(c.root, c.nat, x, c.none)
    _ = one.writer().intern_node(c.local, UInt64(f1[0].index), Span(List[NodeId]()), b)
    _ = two.writer().intern_node(c.local, UInt64(f2[0].index), Span(List[NodeId]()), b)
    _settle(one)
    _settle(two)
    var t1 = one^.commit(c.w, b)
    var locals = c.bank.check_view().count[T_LOCAL]()
    var frames = c.bank.check_view().count[T_CONTEXT]()
    var t2 = two^.commit(c.w, b)
    _ = c.w.publish()
    var view = c.bank.check_view()
    assert_equal(view.count[T_LOCAL](), locals, "the second commit appends no local")
    assert_equal(view.count[T_CONTEXT](), frames, "nor a frame")
    assert_equal(t1.index(T_LOCAL, f1[0].index), t2.index(T_LOCAL, f2[0].index), "both map to one local")
    assert_equal(t1.index(T_CONTEXT, f1[1].index), t2.index(T_CONTEXT, f2[1].index), "and to one fix frame")


def _settle(mut ws: Workspace) raises:
    # Publish, verify and decide every row, as a commit requires (TD1.12(6)).
    var end = ws.writer().publish()
    _ = ws.submit(Verdict(ws.view(), ws.watermark(), end, end, 0, List[FactRow](), List[AnswerRow]()))
    _ = ws.submit(Verdict(ws.view(), ws.theory_mark(), end, end, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))


def _many_children() raises:
    """A workspace opens any number of children, in sequence and nested in pairs (TD1.12(2))."""
    var c = _Chain(0)
    var top = c.w.publish()
    _ = c.bank.submit(Verdict(c.bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var ws = c.bank.workspace(c.bank.check_view())
    var n = 2000 if WEAK else 100000
    for _ in range(n):
        var child = ws.child()
        child^.discard()
    for _ in range(n // 2):
        var child = ws.child()
        var grandchild = child.child()
        grandchild^.discard()
        child^.discard()
    var mark = ws.mark()
    ws.truncate(mark)


def _split_prefix() raises:
    """A watermark between a local and its fix frame: a workspace's prefix stops before the local, so a fix in the
    workspace never returns another frame as the local's (TD1.7)."""
    var c = _Chain(0)
    var x = c.name("x")
    var before = c.w.publish()
    var f = c.w.fix(c.root, c.nat, x, c.none)
    var top = c.w.publish()
    # The checker passed the LOCAL row and stopped at its frame.
    _ = c.bank.submit(Verdict(c.bank.check_view(), 0, top, before + 1, 0, List[FactRow](), List[AnswerRow]()))
    var ws = c.bank.workspace(c.bank.check_view())
    assert_equal(ws.prefix_seq(), before, "the prefix stops before the local")
    var a = ws.writer().assume(c.root, c.bool_, c.none)
    var g = ws.writer().fix(c.root, c.nat, x, c.none)
    assert_true(g[1].index != a.index, "an assume frame is never a local's fix frame")
    var row = ws.writer().view().context(g[1])
    assert_true(row.entry_kind == 1 and row.entry == g[0].index, "the workspace's own local and its frame")
    _ = f


def _fill(limit: UInt64) raises -> UInt64:
    # A bank one row short of a log chunk, its memory share `limit`; then a fix whose frame's log entry needs a new
    # chunk. Returns the bytes charged before the fix.
    var lim = DagLimits()
    lim.memory_bytes = limit
    var bank = DagBank(lim)
    var w = bank.writer()
    var b = _budget()
    var local = w.register_head(String("local").as_bytes(), 0, False, 1, 0, False, 1, DeclId.none(), b, local=True)
    _ = local
    var ty = w.register_head(String("type").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var nat = w.intern_node(ty, 1, Span(List[NodeId]()), b)
    var theory = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var none = w.intern_dset(Span(List[UInt64]()), b)
    var root = w.intern_context(CtxId.none(), theory, none)
    _ = w.fix(root, nat, w.intern_bytes(String("x").as_bytes(), b), none)
    var y = w.intern_bytes(String("y").as_bytes(), b)
    var lit = w.register_head(String("pad").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var i = 0
    while w.sequence() < 65535:
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
        i += 1
    var charged = bank.charged_bytes()
    var locals = w.count[T_LOCAL]()
    var frames = w.count[T_CONTEXT]()
    var seq = w.sequence()
    var raised = False
    try:
        _ = w.fix(root, nat, y, none)
    except:
        raised = True
    if raised:
        assert_equal(w.count[T_LOCAL](), locals, "no local without its frame")
        assert_equal(w.count[T_CONTEXT](), frames, "no frame")
        assert_equal(w.sequence(), seq, "no row")
    else:
        assert_equal(w.count[T_LOCAL](), locals + 1, "a local")
        assert_equal(w.count[T_CONTEXT](), frames + 1, "with its frame")
        assert_equal(w.sequence(), seq + 2, "two rows")
    return charged


def _atomic_fix() raises:
    """A fix whose frame's log entry cannot be allocated writes neither row (G4)."""
    var charged = _fill(UInt64.MAX)
    _ = _fill(charged)


struct _Drop(Movable, OnceThunk, ThreadTransferable):
    """A worker's job: drop one fork."""

    var fork: Optional[Workspace]
    comptime Out = Int
    comptime Error = Never

    def __init__(out self, var fork: Workspace):
        self.fork = Optional(fork^)

    def call_once(deinit self) -> Int:
        _ = self.fork^
        return 0


@fieldwise_init
struct _SpawnDrop(Movable, Unary):
    comptime Arg = _Drop
    comptime Out = IO[Int, Never]
    comptime Error = Never

    def call(self, var job: _Drop) -> IO[Int, Never]:
        return IO[Int, Never].blocking(job^)


def _fork_rows(seed: Int) raises -> List[UInt32]:
    # A parent makes six forks, each fixing overlapping binding sites; forks 0, 2, 4 commit in that order and the rest
    # are dropped on workers in an order the seed permutes. The parent then commits. Returns the base's resulting
    # counts and the ids of the binding sites.
    var c = _Chain(0)
    var b = _budget()
    var names = List[PoolId]()
    for k in range(4):
        names.append(c.name(String("v", k)))
    var top = c.w.publish()
    _ = c.bank.submit(Verdict(c.bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var parent = c.bank.workspace(c.bank.check_view())
    var kept = List[Workspace]()
    var dropped = List[Optional[Workspace]]()
    for k in range(6):
        var f = parent.child()
        _ = f.writer().fix(c.root, c.nat, names[k % 4], c.none)
        _ = f.writer().fix(c.root, c.bool_, names[(k + 1) % 4], c.none)
        _settle(f)
        if k % 2 == 0:
            kept.append(f^)
        else:
            dropped.append(Optional(f^))
    var order: List[Int] = [0, 1, 2]
    var x = UInt64(seed * 2654435761 + 7)
    for k in range(len(order) - 1, 0, -1):
        x = x * 6364136223846793005 + 1442695040888963407
        order.swap_elements(k, Int((x >> 33) % UInt64(k + 1)))
    var jobs = List[_Drop]()
    for o in order:
        jobs.append(_Drop(dropped[o].take()))
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = 3
    config.blocking_pool = BlockingPool(max_workers=3, idle_timeout=config.blocking_idle_timeout)
    var outcome = run_io(par_traverse_n(3, jobs^, _SpawnDrop()), config)
    assert_true(Bool(outcome), "the drops ran")
    while len(kept) > 0:
        var f = kept.pop(0)
        _ = f^.commit(parent, b)
    _settle(parent)
    _ = parent^.commit(c.w, b)
    _ = c.w.publish()
    var view = c.bank.check_view()
    var out: List[UInt32] = [view.count[T_LOCAL](), view.count[T_CONTEXT]()]
    for n in range(4):
        for ty in [c.nat, c.bool_]:
            var l = view.lookup_local(c.root, ty, names[n])
            out.append(l.value().index if l else UInt32.MAX)
    return out^


def _fork_drops() raises:
    """Forks dropped on workers in several seeded orders leave identical rows and ids (Lemma LC-32(3))."""
    var first = _fork_rows(1)
    for seed in range(2, 5):
        var rows = _fork_rows(seed)
        assert_equal(len(rows), len(first), "one shape")
        for i in range(len(rows)):
            assert_equal(rows[i], first[i], String("seed ", seed, ": row or id ", i))


def run() raises:
    """Run the test's checks."""
    _hash()
    _siblings()
    _split_prefix()
    _atomic_fix()
    _fork_drops()
    _many_children()


def main() raises:
    run()
