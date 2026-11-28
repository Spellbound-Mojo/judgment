"""Import from an ST9 library (ST9.1, Rule L1): `st9_import MODE ...`.

Modes:

- `--list LIBRARY`: the current version's partitions and providers, without loading any rows. One line per
  sub-partition, `PART k declarations providers rows ROWS-ONLY?`, then one per provider,
  `STMT sid kind partition provider-part rows-only-before`, where `rows-only-before` counts the rows-only
  sub-partitions just before the provider's own (a statement whose proof spans them has it above 0). ST9 manifests
  carry no aliases, so statements are named by their identities (`sid`); `--import` prints each provider's
  declaration name.
- `--import LIBRARY PROFILE [--workers N] [--prefix] (--sid HEX | --name ALIAS)...`: imports the
  statements. The declaration index supplies the trusted statement-only import (I2, ST9.8):
  the statements' declaration closure and the whole class layer, read from section 2 of the partitions that hold them,
  each `Proven` as an `Axiom` stand-in, reported as `IMPORTED declarations of total from partitions of total; bytes
  read; declaration bytes; rows verified`. `--prefix` loads the prefix of sub-partitions the
  statements need, proofs and all, rechecked (`LOADED partitions of total; bytes read; rows verified`). Both report
  `LOAD seconds` and `PEAK_RSS MiB`. Each statement resolves to its provider
  (`RESOLVED sid declaration part kind name`). Then, for each, the construction engine proves something new from it,
  and the kernel checks it: the statement cited by Rule L1 (`resolve_axiom`, declaring nothing), instantiated at
  `bool` when it has an unsorted type variable (`inst`), `deductAntisym` of it with itself (`⊢ φ = φ`), declared as a
  new theorem (`thm`). The theory pass and the row check run over the new rows (`NEW ...`, `CHECKED rows refused`).
- `--convert ARGS...`: `convert_dag` itself (`_convert_main`), so a test needs one binary.

`PROFILE` is `none`, `classical` or `isabelle`. Exit 0 when every step passed, 1 when a check failed, 2 on a usage
error.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.sys import argv, exit
from std.time import perf_counter_ns
from termbank import Budget
from termbank.dag import NONE, DagBank, DagView, DagWriter, DeclId, NodeId, ProofId, T_DECL
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_store._check_dag import _check_all
from judgment_store._construction_dag import _DagConstruction
from judgment_store._convert_dag import _convert_main, _status_kib
from judgment_store._identity_types import Identity, Reference
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE, _foundation_engine
from judgment_store._library_dir import _current, _read_version
from judgment_store._st9_import import _st9_import_statements
from judgment_store._manifest import (
    AXIOM, DEFINITIONAL, PROFILE, PROVEN, _Manifest,
)
from judgment_store._st9_bank import _St9Core, _st9_decide_theories
from judgment_store._st9_library import _st9_adopt, _st9_load_into, _st9_partitions_for


def _fail(what: String) raises:
    print("FAILED", what)
    exit(1)


def _current_manifest(path: String) raises -> _Manifest:
    var budget = Budget(UInt64.MAX)
    var selected = _read_version(path, None, budget)
    return selected^.take_manifest()


def _kind(k: UInt8) -> String:
    if k == PROVEN:
        return "proven"
    if k == DEFINITIONAL:
        return "definitional"
    if k == AXIOM:
        return "axiom"
    if k == PROFILE:
        return "profile"
    return String("kind", Int(k))


def _profile(name: String) raises -> Int:
    if name == "none":
        return PROFILE_NONE
    if name == "classical":
        return PROFILE_CLASSICAL
    if name == "isabelle":
        return PROFILE_ISABELLE
    print("unknown profile", name)
    exit(2)
    return -1


# ----------------------------------------------------------------------------- --list


def _list(path: String) raises:
    var m = _current_manifest(path)
    print("CURRENT", _current(path).value(), "partitions", len(m.partitions), "statements", len(m.statements))
    var rows_only_before = List[Int]()
    var run = 0
    for k in range(len(m.partitions)):
        ref p = m.partitions[k]
        rows_only_before.append(run)
        run = run + 1 if p.declarations == 0 else 0
        print("PART", k, p.declarations, p.providers, p.rows, "ROWS-ONLY" if p.declarations == 0 else "")
    for st in m.statements:
        if st.partition:
            var k = st.partition.value()
            print("STMT", st.identity, _kind(st.kind), k, st.provider.part, rows_only_before[k])
        else:
            print("STMT", st.identity, _kind(st.kind), "profile", st.provider.part, 0)


# ----------------------------------------------------------------------------- loading


struct _Loaded(Movable):
    # A bank holding the core, the profile and a prefix of the library, with the construction engine resumed after it
    # and the library's declarations adopted (as `convert_dag --base` sets up its bank).
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var engine: _DagConstruction
    var decls: List[UInt32]
    var identities: List[Identity]
    var rows: UInt64
    var partitions: Int
    var bytes_read: Int
    var decl_bytes: Int

    def __init__(out self, path: String, profile: Int, partitions: Int, workers: Int, resume: Bool = True) raises:
        # The prefix loader: the first `partitions` sub-partitions, proofs and all, rechecked. With
        # `resume`, the construction engine continues after them, for new theorems; a version with a detached chain
        # (ST9.1) is loaded and rechecked whole, but its chains are not one segment the engine can continue.
        var budget = Budget(UInt64.MAX)
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        var core = _St9Core(self.bank, self.w[])
        self.engine = _Loaded._profiled(self.bank, self.w, core, profile, budget)
        var loading = _st9_load_into(path, self.bank, self.w, core, workers, budget, partitions=partitions)
        if resume:
            if loading.segment:
                self.engine.engine.resume(loading.segment.value()[0], UInt32(loading.segment.value()[1]), budget)
            _st9_adopt(self.engine.engine, loading.decls, budget)
        self.decls = loading.decls.copy()
        self.identities = loading.identities.copy()
        self.rows = loading.verified
        self.partitions = partitions
        self.bytes_read = 0
        self.decl_bytes = 0

    def __init__(out self, path: String, profile: Int, wanted: List[Identity]) raises:
        # The statement-only import (I2, ST9.8): the wanted statements' declaration closure and the class layer, from
        # section 2 of the partitions that hold them; a Proven as an Axiom stand-in.
        var budget = Budget(UInt64.MAX)
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        var core = _St9Core(self.bank, self.w[])
        self.engine = _Loaded._profiled(self.bank, self.w, core, profile, budget)
        var imp = _st9_import_statements(path, None, wanted, self.bank, self.w, core, budget)
        # The import's cost, reported before anything after it can fail.
        var total = len(_current_manifest(path).decls)
        print("IMPORTED", len(imp.decls), "declarations of", total, "from", imp.partitions_read, "of",
              len(_current_manifest(path).partitions), "partitions;", imp.bytes_read, "bytes read;", imp.decl_bytes,
              "declaration bytes;", self.bank.committed(), "rows verified")
        print("PEAK_RSS", _status_kib("VmHWM:") // 1024)
        if imp.segment:
            self.engine.engine.resume(imp.segment.value()[0], UInt32(imp.segment.value()[1]), budget)
        _st9_adopt(self.engine.engine, imp.decls, budget)
        self.decls = imp.decls.copy()
        self.identities = imp.identities.copy()
        self.rows = self.bank.committed()
        self.partitions = imp.partitions_read
        self.bytes_read = imp.bytes_read
        self.decl_bytes = imp.decl_bytes

    @staticmethod
    def _profiled(mut bank: DagBank, w: ArcPointer[DagWriter], mut core: _St9Core, profile: Int,
                  mut budget: Budget) raises -> _DagConstruction:
        # The construction engine over the core and the profile, which `core` then records (as convert_dag does).
        if profile == PROFILE_NONE:
            return _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
        var first = Int(w[].view().count[T_DECL]())
        var engine = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), profile, budget)
        _st9_decide_theories(bank)
        var decls = List[UInt32]()
        for d in range(first, Int(w[].view().count[T_DECL]())):
            decls.append(UInt32(d))
        core.add_profile(w[].view(), decls, budget)
        return engine^

    def provider(self, ref_: Reference) -> Int:
        # The loaded declaration with the provider's block identity; -1 when the prefix does not hold it.
        for i in range(len(self.identities)):
            if self.identities[i] == ref_.identity:
                return Int(self.decls[i])
        return -1

    def name(self, d: UInt32, part: UInt32) raises -> String:
        # The declaration's name for a part: a declaration of several parts joins its names with zero bytes.
        var v = self.w[].view()
        var row = v.decl(DeclId(d))
        var bytes = List[UInt8]()
        if row.name.index == NONE:
            return String("-")
        v.append_bytes(row.name, bytes)
        var names = List[String]()
        var cur = List[UInt8]()
        for c in bytes:
            if c == 0:
                names.append(String(unsafe_from_utf8=cur))
                cur = List[UInt8]()
            else:
                cur.append(c)
        names.append(String(unsafe_from_utf8=cur))
        var i = Int(part) - 1 if part > 0 and Int(part) - 1 < len(names) else 0
        return names[i]


def _wanted(m: _Manifest, sids: List[String], aliases: List[String]) raises -> List[Identity]:
    var out = List[Identity]()
    for s in sids:
        out.append(Identity.from_hex(s))
    for a in aliases:
        var found = False
        for n in m.names:
            if n.name == a:
                out.append(m.statements[n.statement].identity)
                found = True
        if not found:
            print("no alias", a, "in the manifest (ST9 manifests carry none: select by --sid)")
            exit(2)
    return out^


# ----------------------------------------------------------------------------- new theorems


def _unsorted_tvar(v: DagView, n: NodeId) raises -> UInt32:
    # The first type variable with an empty sort in a node's DAG; NONE-like UInt32.MAX when there is none.
    var core = v.core()
    var stack: List[UInt32] = [n.index]
    var seen = Dict[UInt32, Bool]()
    while len(stack) > 0:
        var x = stack.pop()
        if x in seen:
            continue
        seen[x] = True
        var row = v.node(NodeId(x))
        if row.head.index == core.tvar:
            if row.arity == 0:
                return x
            continue
        for i in range(Int(row.arity)):
            stack.append(v.child(NodeId(x), i).index)
    return UInt32.MAX


def _derive(mut L: _Loaded, d: UInt32, part: UInt32, sid: Identity) raises:
    # From the provider's statement: cite it (Rule L1), instantiate it, deductAntisym, a new theorem; then check.
    var budget = Budget(UInt64.MAX)
    ref e = L.engine.engine
    var stmt = e.provided_statement(d, budget, part=part)
    var decls_before = Int(L.w[].view().count[T_DECL]())
    var no_hyps = List[UInt64]()
    var cited = e.resolve_axiom(Span(no_hyps), UInt64(stmt.index), budget)
    if cited == UInt64.MAX:
        _fail(String("no provider resolves ", sid))
    if Int(L.w[].view().count[T_DECL]()) != decls_before:
        _fail("citing the statement declared something (Rule L1)")
    var p = UInt32(cited)
    var alpha = _unsorted_tvar(L.w[].view(), stmt)
    if alpha != UInt32.MAX:
        var ops: List[UInt64] = [UInt64(p), 1, UInt64(alpha), UInt64(L.w[].view().core().prop), 0]
        e.subst_operands(ops, budget)
        p = e.nd_row(0x0A, ops, budget)
        print("NEW inst", p, "at bool")
    var ops2: List[UInt64] = [UInt64(p), UInt64(p)]
    var q = e.nd_row(0x08, ops2, budget)
    var conclusion = L.w[].view().proof(ProofId(q)).conclusion
    var hyps = List[UInt64]()
    var thm = e.theorem(UInt64(q), Span(hyps), UInt64(conclusion.index), budget)
    var row = e.nd_row(0x11, [UInt64(thm[1]), UInt64(thm[0].index)], budget)
    print("NEW deductAntisym", q, "theorem", thm[0].index, "thm row", row)
    _ = L.w[].publish()
    var view = L.bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        _fail(String("the theory pass refused the new theorem: ", tv.stop.value()))
    _ = L.bank.submit(tv^.take())
    var report = _check_all(L.bank, 4)
    print("CHECKED", report.watermark, "rows;", len(report.refused), "refused")
    if len(report.refused) > 0 or report.watermark != L.bank.committed():
        _fail("a new row is refused or unverified")


# ----------------------------------------------------------------------------- the citing article


def _open(path: String, profile: Int, workers: Int, wanted: List[Identity], m: _Manifest, prefix: Bool) raises -> _Loaded:
    # The caller chooses statement-only import or a rechecked prefix; both read format 2.2.
    if not prefix:
        return _Loaded(path, profile, wanted)
    var budget = Budget(UInt64.MAX)
    var need = max(_st9_partitions_for(path, wanted, budget), 1)
    var L = _Loaded(path, profile, need, workers)
    var bytes = 0
    for k in range(need):
        bytes += m.partitions[k].length
    print("LOADED", need, "of", len(m.partitions), "partitions;", bytes, "bytes read;", L.rows, "rows verified")
    return L^


def _import(path: String, profile: Int, workers: Int, wanted: List[Identity], prefix: Bool = False) raises:
    var m = _current_manifest(path)
    var t0 = perf_counter_ns()
    var L = _open(path, profile, workers, wanted, m, prefix)
    var t1 = perf_counter_ns()
    print("LOAD", Float64(t1 - t0) / 1e9)
    print("PEAK_RSS", _status_kib("VmHWM:") // 1024)
    for sid in wanted:
        var found = False
        for st in m.statements:
            if st.identity != sid:
                continue
            found = True
            var d = L.provider(st.provider)
            if d < 0:
                if not st.partition:
                    print("RESOLVED", sid, "profile", st.provider.part, _kind(st.kind))
                    continue
                _fail(String("the loaded prefix does not hold the provider of ", sid))
            print("RESOLVED", sid, d, st.provider.part, _kind(st.kind), L.name(UInt32(d), st.provider.part))
            _derive(L, UInt32(d), st.provider.part, sid)
        if not found:
            _fail(String("the library does not provide ", sid))
    print("DONE", Float64(perf_counter_ns() - t0) / 1e9, "s; peak RSS", _status_kib("VmHWM:") // 1024, "MiB")


def main() raises:
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    if len(args) >= 2 and args[1] == "--convert":
        var rest: List[String] = ["convert_dag"]
        for i in range(2, len(args)):
            rest.append(args[i])
        exit(_convert_main(rest))
    if len(args) == 3 and args[1] == "--list":
        _list(args[2])
        return
    if len(args) < 4 or args[1] != "--import":
        print("usage: st9_import --list LIBRARY | --import LIBRARY PROFILE [--workers N]",
              "[--prefix] (--sid HEX | --name ALIAS)...",
              "| --convert ARGS...")
        exit(2)
    var path = args[2]
    var profile = _profile(args[3])
    var workers = 8
    var sids = List[String]()
    var aliases = List[String]()
    var prefix = False
    var i = 4
    while i < len(args):
        if i + 1 >= len(args) and args[i] != "--prefix":
            print("missing a value after", args[i])
            exit(2)
        if args[i] == "--workers":
            workers = Int(args[i + 1])
        elif args[i] == "--sid":
            sids.append(args[i + 1])
        elif args[i] == "--prefix":
            prefix = True
            i += 1
            continue
        elif args[i] == "--name":
            aliases.append(args[i + 1])
        else:
            print("unknown option", args[i])
            exit(2)
        i += 2
    var wanted = _wanted(_current_manifest(path), sids, aliases)
    if len(wanted) == 0:
        print("no statement selected")
        exit(2)
    _import(path, profile, workers, wanted, prefix)
