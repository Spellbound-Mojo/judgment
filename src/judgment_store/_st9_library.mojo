"""A proof-DAG library: one theory's ST9 sub-partitions and its manifest (library format 2.2), written from a bank and loaded back.

**Providers** (theory/library.md, Definition L-1). Each own `Proven` or
`Axiom` provides its statement at part 0, each Definition its equation;
`Constructor.provided_statement` keys and interns the statement and
`_st9_statement_identity` gives its identity (Definition I-6). A `Proven`
or `Axiom` provider is published under its canonical name,
`judgment.stmt.` and the identity's 64 hexadecimal digits; declaration
bytes never cite either, so only its own identity changes. A `Proven`
whose statement an earlier provider states is not published (Rule L1);
an article names no theorems, so it leaves no alias. Two providers of
one statement otherwise are refused; an `Axiom` is written as declared
(Definition I-1), named after its statement's key (`judgment.stmt.<sid>`),
and keyed by `provided_statement` so Rule L1 still deduplicates up to
renaming.

**Sub-partitions** (ST9.1). The declarations are split, in commit order,
into runs whose rows' size estimate stays within 2²⁴ bytes, and each run's
rows are cut by that estimate into sub-partitions, so that each container
stays within ST1.3's 64 MiB; a single large declaration's rows go before its
`DECL` row into rows-only sub-partitions. A sub-partition whose container
exceeds the limits is cut again nearer its start (`_st9_mid_cut`); a run
with no such cut is split in two, by its declarations. When no allowed cut
brings one declaration's rows within the limits, the writer refuses with
`LIMIT`. The cuts depend on the rows alone. The sub-partitions are prefix
chained: sub-partition k imports the core, the profile and the declarations of
sub-partitions 0 to k − 1, depends on k − 1, and a loader continues their
segment. One row numbering continues across the chain (`_St9Chain`): a
row is stored once, in the first sub-partition that reaches it, and later
ones, a later version's included, reference it by number. A load of the
first n sub-partitions is a prefix load (`_st9_partitions_for`).

**Sections.** Section 1 imports the logic core, the profile and the
earlier sub-partitions' declarations. Section 2 holds the own
declarations in commit order. Section 3 names one theory, the
partition's, listing them. Section 4 has one provenance record per own
axiom, by identity: the class `imported statement` and the article
source's key. Section
6 has one empty support record for each declaration and for each
imported block of a support kind (ST1.5). Section 7 lists each provided
statement, the type-variable names of each keyed `Proven` (the article's,
read through the engine's renaming `inst` row), and no aliases. Section 9 has an
entry, with a stored proof as its evidence, for each `Proven` whose proof
concludes an open sequent (ST8.4). Section 10 lists every own `Proven`
provider under its canonical name.

**Profiles.** A bank may hold a profile after the core, such as the
classical profile (`_St9Core.add_profile`). Its declarations
are imported like the core's, through `REF` rows, never own; the
manifest lists its identities and its providers as kind-4 statements, and
the loader builds the same profile first (`_St9ProfileBuilder`) and
refuses a library written over another.

**The manifest** is ST7.3's with library format 2.2: the profile, no
parent, one record per sub-partition (its row count and Merkle root),
every provider as a section-3 statement with its partition and
its reuse count (the library's `PROOF` rows citing it, each once: ST9.1), and
no names, expanders or withdrawals.

**Loading** (`_st9_load_library`) reads `CURRENT`, the manifest (reader
checks 1 and 2) and each partition in order, checks its length, file
hash, row count and Merkle root, loads it into one fresh bank, decides
the theories and checks every row in parallel, then recomputes each
partition's sections 1 to 3, 6, 7, 9 and 10 and the canonical names, and
for a whole library the manifest's statements, from the loaded bank and
requires them equal to what was read.
"""
from std.collections import Dict, Set
from std.memory import ArcPointer, Pointer
from termbank import Budget
from termbank.dag import (
    DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS_RELATION, DECL_CONSTANT, DECL_DEFINITION, DECL_INSTANCE,
    DECL_INSTANCE_DEFINITION, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_SPECIFICATION,
    DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DEP_LOCAL, DSetId, DagBank, DagLimits, DagView, DagWriter, DeclId,
    HSetId, NONE, NodeId, PoolId, ProofId, SegId, T_CONTEXT, T_DECL, T_DSET, T_HSET, T_LOCAL,
    T_NODE, T_POOL, T_PROOF, T_THEORY, proof_layout,
)
from ._construction_types import Constructor
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_shell import DependencyClass
from .errors import StoreError, StoreErrorKind, _context, _charge
from ._check_dag import _check_all
from .container import ContainerLimits
from ._identity_types import Identity, Reference, _identity_less, identity
from ._order import _ByIdentity, _ByBytes, _Precedes, _ordered, _sorted_identities, _stable_order
from ._isabelle_foundation_build import _foundation_engine
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from fp.callables import OnceThunk
from fp.data import Ok, Err
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from ._background import _Background
from ._effects import _SpentResult
from ._library_dir import _Snapshot, _Publication, _current, _open_selected_snapshot, _publish, _read_version
from ._library_files import _file_hash
from ._manifest import AXIOM, DEFINITIONAL, PROFILE, PROVEN
from ._manifest import _Manifest, _ManifestPartition, _ManifestStatement
from ._manifest import _ManifestDecl, _ManifestName, _ManifestSuperseded, _ManifestWithdrawn
from ._manifest import _encode_manifest
from ._theorem_names import _is_library_name
from ._st9_bank import _St9Core, _st9_decide_theories, _st9_statement_identity
from ._st9_cites import _St9Cites, _st9_proof_positions
from ._st9_codec import (
    _Digest, _St9Export, _st9_decode_after, _st9_decode_partition, _st9_decode_exports_after, _st9_encode_after, _st9_encode_exports,
)
from ._st9_decls import _DeclIds, _dag_declaration_bytes, _dag_declaration_names, _key_scratch, _u32
from ._st9_input import _declaration_starts, _get_u32
from ._st9_loader import _St9LoadChain, _join, _st9_load_frames, _st9_put_decls, _st9_put_imports
from ._st9_partition import _St9Sections, _st9_read_partition, _st9_write_partition
from ._st9_rows import (
    _St9Rows, _T_CLASS, _T_CONTEXT, _T_DECL, _T_DSET, _T_HSET, _T_LOCAL, _T_PART, _T_POOL, _T_PROOF, _T_REF, _T_THEORY,
)
from ._st9_writer import (
    _DeclOperands, _LayoutOperands, _St9Chain, _St9Run, _St9Selection, _st9_emit_piece, _st9_finish_run,
    _st9_mark_run, _st9_mid_cut, _st9_piece_ends, _st9_piece_imports, _st9_run_ends, _st9_unemit, _st9_unemit_run,
)

comptime _PERMUTED = 6


def _canonical_name(sid: Identity) -> String:
    return String("judgment.stmt.", sid)


def _digest(id: Identity) -> _Digest:
    var out = _Digest(fill=0)
    for i in range(32):
        out[i] = id.bytes[i]
    return out^


def _same_digest(d: _Digest, id: Identity) -> Bool:
    for i in range(32):
        if d[i] != id.bytes[i]:
            return False
    return True


def _put_string(mut out: List[UInt8], text: String):
    _u32(out, text.byte_length())
    out.extend(text.as_bytes())


def _put_identity(mut out: List[UInt8], id: Identity):
    for i in range(32):
        out.append(id.bytes[i])


struct _St9Meta(Movable):
    """What one partition declares and provides, in section-2 order."""

    var own: List[UInt32]
    var decl_bytes: List[List[UInt8]]
    var identities: List[Identity]
    var stmt_position: List[Int]
    var stmt_part: List[Int]
    var stmt_sid: List[Identity]
    var stmt_kind: List[UInt8]
    var keyed: List[Int]
    """Section-2 positions of the keyed `Proven` providers."""
    var keyed_names: List[List[String]]
    var proven: List[Int]
    """Section-2 positions of the `Proven` providers: the export table's entries."""
    var axioms: Int
    var dropped: Int
    """`Proven` declarations not published: restatements of an earlier provider (Rule L1)."""
    var stated: Dict[Int, Identity]
    """Each `Proven` or `Axiom` candidate's statement identity, by declaration, a restatement left out included: what
    an alias of it names."""
    var stated_names: Dict[Int, List[String]]
    """A keyed one's type-variable names in key order, by declaration."""

    def __init__(out self):
        self.own = List[UInt32]()
        self.decl_bytes = List[List[UInt8]]()
        self.identities = List[Identity]()
        self.stmt_position = List[Int]()
        self.stmt_part = List[Int]()
        self.stmt_sid = List[Identity]()
        self.stmt_kind = List[UInt8]()
        self.keyed = List[Int]()
        self.keyed_names = List[List[String]]()
        self.proven = List[Int]()
        self.axioms = 0
        self.dropped = 0
        self.stated = Dict[Int, Identity]()
        self.stated_names = Dict[Int, List[String]]()

    def provide(mut self, position: Int, sid: Identity, kind: UInt8, part: Int = 0):
        self.stmt_position.append(position)
        self.stmt_part.append(part)
        self.stmt_sid.append(sid)
        self.stmt_kind.append(kind)


def _tvar_name(view: DagView, node: UInt32) raises StoreError -> String:
    var n = List[UInt8]()
    view.append_bytes(PoolId(UInt32(view.node(NodeId(node)).payload)), n)
    return String(unsafe_from_utf8=n)


def _key_names(view: DagView, mut engine: Constructor, d: DeclId, params: Int, mut budget: Budget) raises StoreError -> List[String]:
    """A keyed `Proven`'s type-variable names in key order: the article's (ST8.1, section 7).

    A `Proven` states `K(s)` of its proof's sequent and cites that proof
    itself (§7.8). `K` renames the sequent's type variables in θ*'s order
    (`Constructor.closure_local_order`): the `i`-th becomes `?i`, so the
    parameter `?i` takes the name of that original type variable. A
    parameter not named `?i` keeps its own name, as does every parameter of
    an `Axiom`, an imported theorem's stand-in among them.
    """
    var names = List[String]()
    for i in range(params):
        names.append(_tvar_name(view, view.decl_operand(d, 3 + i)))
    if view.decl_kind(d) != DECL_PROVEN:
        return names^
    var p = view.decl_operand(d, Int(view.decl(d).ops_count) - 1)
    var order = engine.closure_local_order(UInt64(p), budget).type_variables.copy()
    for i in range(params):
        var k = _key_index(names[i])
        if k >= 0 and k < len(order):
            names[i] = _tvar_name(view, order[k])
    return names^


def _key_index(name: String) -> Int:
    """`i` for a key variable's name `?i`, else -1."""
    var b = name.as_bytes()
    if len(b) < 2 or b[0] != 63:
        return -1
    var k = 0
    for i in range(1, len(b)):
        if b[i] < 48 or b[i] > 57:
            return -1
        k = 10 * k + Int(b[i] - 48)
    return k


def _refuse(message: String) -> StoreError:
    return StoreError(StoreErrorKind.LIBRARY, message)


def _st9_meta(w: ArcPointer[DagWriter], mut engine: Constructor, core: _St9Core, candidates: List[UInt32], writing: Bool,
              mut budget: Budget, earlier: List[Identity] = [], superseded: List[Identity] = []) raises StoreError -> _St9Meta:
    """Decide the partition's declarations, their identities and its providers.

    Args:
        w: The bank's writer; keys are interned through it.
        engine: The construction engine over `w`.
        core: The bank's logic core.
        candidates: The declarations after the core, in commit order.
        writing: True to publish providers under their canonical names and leave restatements out; False, for a
            loaded partition, to require the canonical names and refuse restatements.
        budget: Charged.
        earlier: A base library's statement identities, for a later version: providers before these candidates.
        superseded: For a loaded version, the identities of the providers it superseded (section 8): a later
            provider of the same statement is not a second one (Rule L1 as amended).

    Returns:
        The metadata.
    """
    var out = _St9Meta()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var keys = _key_scratch()
    var provided = Dict[Identity, Int]()
    var provided_kind = Dict[Identity, UInt8]()
    # The profile's providers come first: a theorem restating one of them is left out too (Rule L1).
    for s in _profile_statements(w, engine, core, Dict[Int, Int](), budget):
        provided[s.identity] = -1
    # A base library's statements, for a later version: its providers come first too.
    for sid in earlier:
        provided[sid] = -1
    for c in candidates:
        var d = DeclId(c)
        var kind: UInt8
        var params = 0
        try:
            var view = w[].view()
            kind = view.decl_kind(d)
            if kind == DECL_PROVEN or kind == DECL_AXIOM:
                params = Int(view.decl_operand(d, 2))
        except e:
            raise _context(e, String("a declaration row: "))
        var position = len(out.own)
        if kind == DECL_PROVEN or kind == DECL_AXIOM:
            var key: NodeId
            try:
                key = engine.provided_statement(c, budget)
            except e:
                raise _context(e, String("a provider's statement key: "))
            var sid = _st9_statement_identity(w[].view(), key, ids, budget)
            out.stated[Int(c)] = sid
            if kind == DECL_PROVEN and params >= 1 and params <= _PERMUTED:
                try:
                    out.stated_names[Int(c)] = _key_names(w[].view(), engine, d, params, budget)
                except e:
                    raise _context(e, String("a keyed theorem's type variables: "))
            elif writing and params >= 1:
                try:
                    var view = w[].view()
                    var names = List[String]()
                    for t in engine.statement_type_variables(c, budget):
                        names.append(_tvar_name(view, t))
                    out.stated_names[Int(c)] = names^
                except e:
                    raise _context(e, String("a provider's type variables: "))
            # A replacement mirrors the writer's rule: a superseded `Axiom` by a `Proven`, or a `Proven` declared again
            # with a new proof (I4b), whose identity is checked below.
            var replaces = False
            var again = Optional[Identity](None)
            if not writing and sid in provided and kind == DECL_PROVEN:
                var at = provided.get(sid, -1)
                if at >= 0 and out.identities[at] in superseded:
                    var was = provided_kind.get(sid, 0)
                    replaces = was == DECL_AXIOM or was == DECL_PROVEN
                    if was == DECL_PROVEN:
                        again = Optional(out.identities[at])
            if sid in provided and not replaces:
                if writing and kind == DECL_PROVEN:
                    # A restatement is left out (Rule L1); nothing may cite it (a witness reuses its provider,
                    # `Constructor.named_witness`), and a citation names it (`_cited`).
                    out.dropped += 1
                    ids.note(c, String("a restatement of the provider at position ", provided.get(sid, -1),
                                       ", left out (Rule L1)"))
                    continue
                raise StoreError(StoreErrorKind.FORMAT if not writing else StoreErrorKind.LIBRARY,
                                 String("two providers state one statement (Rule L1): ", sid))
            var bytes: List[UInt8]
            if kind == DECL_AXIOM:
                out.axioms += 1
            var canonical = _canonical_name(sid)
            if writing:
                bytes = _cited(w, d, ids, keys, budget, Optional(canonical))
            else:
                bytes = _cited(w, d, ids, keys, budget, None)
                var name = List[UInt8]()
                try:
                    var view = w[].view()
                    view.append_bytes(view.decl(d).name, name)
                except e:
                    raise _context(e, "")
                if String(unsafe_from_utf8=name) != canonical:
                    raise StoreError(StoreErrorKind.FORMAT, String("a provider is not named after its statement: ", canonical))
            var id = identity(bytes)
            if again and again.value() != id:
                raise StoreError(StoreErrorKind.FORMAT, String("a theorem declared again is not the replaced one: ", sid))
            ids.set(c, id)
            provided[sid] = position
            provided_kind[sid] = kind
            out.provide(position, sid, PROVEN if kind == DECL_PROVEN else AXIOM)
            if kind == DECL_PROVEN:
                out.proven.append(position)
                if params >= 1 and params <= _PERMUTED:
                    out.keyed.append(position)
                    out.keyed_names.append(out.stated_names.get(Int(c), List[String]()).copy())
            out.own.append(c)
            out.decl_bytes.append(bytes^)
            out.identities.append(id)
            continue
        var bytes = _cited(w, d, ids, keys, budget, None)
        var id = identity(bytes)
        ids.set(c, id)
        # A definitional declaration's statements cite the declaration itself, so its identity is known first: a
        # definition's and an instance definition's equation (part 0), a type definition's two facts (parts 3 and
        # 4), a specification's fact (part k + 1).
        var parts = _definitional_parts(w[].view(), d, kind)
        for part in parts:
            var key: NodeId
            try:
                key = engine.provided_statement(c, budget, part=UInt32(part))
            except e:
                raise _context(e, String("a definitional statement (part ", part, "): "))
            var sid = _st9_statement_identity(w[].view(), key, ids, budget)
            if sid in provided:
                raise StoreError(StoreErrorKind.FORMAT if not writing else StoreErrorKind.LIBRARY,
                                 String("two providers state one statement (Rule L1): ", sid))
            provided[sid] = position
            out.provide(position, sid, DEFINITIONAL, part)
        out.own.append(c)
        out.decl_bytes.append(bytes^)
        out.identities.append(id)
    return out^


def _cited(w: ArcPointer[DagWriter], d: DeclId, ids: _DeclIds, mut keys: Scratch, mut budget: Budget,
           name: Optional[String]) raises StoreError -> List[UInt8]:
    # A declaration's bytes (`_dag_declaration_bytes`); a missing citation names the citing declaration and its kind.
    try:
        return _dag_declaration_bytes(w[].view(), d, ids, keys, budget, name=name)
    except e:
        if e.kind != StoreErrorKind.MISSING_DEPENDENCY:
            raise e^
        var kind = UInt8(255)
        try:
            kind = w[].view().decl_kind(d)
        except:
            pass
        raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String(e.message, ", cited by declaration ", d.index,
                                                                   " (kind ", kind, ")"))


def _definitional_parts(view: DagView, d: DeclId, kind: UInt8) raises StoreError -> List[Int]:
    """The parts at which a definitional declaration provides a statement (ST7.3's kind 3), in increasing order.

    A definition and an instance definition provide their equation at part
    0; a type definition its two facts at parts 3 and 4; a specification of
    k constants its fact at part k + 1. Other forms provide none.
    """
    if kind == DECL_DEFINITION or kind == DECL_INSTANCE_DEFINITION:
        return [0]
    if kind == DECL_TYPE_DEFINITION:
        return [3, 4]
    if kind == DECL_SPECIFICATION:
        try:
            return [Int(view.decl_operand(d, 0)) + 1]
        except e:
            raise _context(e, String("a specification's constants: "))
    return List[Int]()


def _section3(name: String, meta: _St9MetaView[_]) -> List[UInt8]:
    """One named theory, the partition's, listing its own declarations in section-2 order."""
    var out = List[UInt8]()
    _u32(out, 1)
    _put_string(out, name)
    _u32(out, len(meta.identities()))
    for id in meta.identities():
        _put_identity(out, id)
    return out^


def _support_kind(kind: UInt8) -> Bool:
    return (kind == DECL_ACU_OPERATOR or kind == DECL_LITERAL_KIND or kind == DECL_INSTANCE_DEFINITION
            or kind == DECL_INSTANCE or kind == DECL_CLASS_RELATION)


def _section4(meta: _St9MetaView[_], provenance: Dict[UInt32, Tuple[String, String]], mut budget: Budget) raises StoreError -> List[UInt8]:
    """One provenance record per own axiom, by identity: the identity, its class name and its source."""
    var at = List[Int]()
    for i in range(len(meta.stmt_kind())):
        if meta.stmt_kind()[i] == AXIOM:
            at.append(meta.position(i))
    var keys = List[Identity](capacity=len(at))
    for p in at:
        keys.append(meta.identities()[p])
    at = _ordered(at, _stable_order(_ByIdentity(keys), len(keys), budget))
    var out = List[UInt8]()
    _u32(out, len(at))
    for p in at:
        var found = provenance.get(meta.own()[p])
        if not found:
            raise _refuse("an own axiom has no provenance: give the article's source")
        _put_identity(out, meta.identities()[p])
        _put_string(out, found.value()[0])
        _put_string(out, found.value()[1])
    return out^


def _read_u32(content: List[UInt8], at: Int) raises StoreError -> Int:
    if at + 4 > len(content):
        raise StoreError(StoreErrorKind.FORMAT, "section 4 is truncated", at)
    return Int(content[at]) | (Int(content[at + 1]) << 8) | (Int(content[at + 2]) << 16) | (Int(content[at + 3]) << 24)


def _check_section4(meta: _St9MetaView[_], content: List[UInt8]) raises StoreError:
    """Section 4 lists exactly the own axioms by identity, each with a known class name."""
    var expected = Dict[Identity, Bool]()
    var count = 0
    for i in range(len(meta.stmt_kind())):
        if meta.stmt_kind()[i] == AXIOM:
            expected[meta.identities()[meta.position(i)]] = True
            count += 1
    var at = 0
    var n = _read_u32(content, at)
    at += 4
    if n != count:
        raise StoreError(StoreErrorKind.FORMAT, "section 4 does not list each own axiom once")
    var previous = Optional[Identity](None)
    for _ in range(n):
        if at + 32 > len(content):
            raise StoreError(StoreErrorKind.FORMAT, "section 4 is truncated", at)
        var id = Identity(_Digest(fill=0))
        for j in range(32):
            id.bytes[j] = content[at + j]
        at += 32
        if previous and not _identity_less(previous.value(), id):
            raise StoreError(StoreErrorKind.FORMAT, "section 4 is not strictly increasing by identity", at - 32)
        previous = id
        if id not in expected:
            raise StoreError(StoreErrorKind.FORMAT, "section 4 names no own axiom", at - 32)
        var length = _read_u32(content, at)
        at += 4
        if at + length > len(content):
            raise StoreError(StoreErrorKind.FORMAT, "section 4 is truncated", at)
        var name = String(unsafe_from_utf8=Span(content)[at:at + length])
        at += length
        var known = False
        for code in range(11):
            var cls: DependencyClass
            try:
                cls = DependencyClass(UInt8(code))
            except error:
                raise StoreError(StoreErrorKind.FORMAT, String(error), at - length)
            if name == String(cls):
                known = True
        if not known:
            raise StoreError(StoreErrorKind.FORMAT, "section 4 names an unknown dependency class", at - length)
        length = _read_u32(content, at)
        at += 4
        if at + length > len(content):
            raise StoreError(StoreErrorKind.FORMAT, "section 4 is truncated", at)
        at += length
    if at != len(content):
        raise StoreError(StoreErrorKind.FORMAT, "trailing bytes after section 4", at)


def _section6(kinds: Dict[Identity, UInt8], sorted: List[Identity], meta: _St9MetaView[_]) raises StoreError -> List[UInt8]:
    """An empty support record for each declaration, then for each imported block of a support kind, in section-1 order.

    Article theories declare no block of a support kind, so every basis is
    empty. `kinds` gives each import's declaration kind.
    """
    var out = List[UInt8]()
    var imported = List[Identity]()
    for id in sorted:
        if _support_kind(kinds.get(id, 0)):
            imported.append(id)
    _u32(out, len(meta.identities()) + len(imported))
    for id in meta.identities():
        _put_identity(out, id)
        _u32(out, 0)
    for id in imported:
        _put_identity(out, id)
        _u32(out, 0)
    return out^


def _section7(meta: _St9MetaView[_]) -> List[UInt8]:
    """The provided statements by (position, part), the keyed theorems' type-variable names, and no aliases."""
    var out = List[UInt8]()
    _u32(out, len(meta.stmt_sid()))
    for i in range(len(meta.stmt_sid())):
        _u32(out, meta.position(i))
        _u32(out, meta.stmt_part()[i])
        _put_identity(out, meta.stmt_sid()[i])
    _u32(out, len(meta.keyed()))
    for i in range(len(meta.keyed())):
        _u32(out, meta.keyed()[i] - meta.start)
        _u32(out, len(meta.keyed_names()[i]))
        for n in meta.keyed_names()[i]:
            _put_string(out, n)
    _u32(out, 0)
    return out^


def _proof_of(view: DagView, d: UInt32) raises StoreError -> UInt32:
    try:
        return view.decl_operand(DeclId(d), Int(view.decl(DeclId(d)).ops_count) - 1)
    except e:
        raise _context(e, "")


def _section9(view: DagView, meta: _St9MetaView[_]) raises StoreError -> List[UInt8]:
    """An entry for each `Proven` whose stored proof concludes an open sequent: its shape, no claims, a stored proof."""
    var entries = List[UInt8]()
    var count = 0
    for global_position in meta.proven():
        var p = global_position - meta.start
        var n = 0
        var m: Int
        var proof = _proof_of(view, meta.own()[p])
        try:
            var row = view.proof(ProofId(proof))
            m = view.hset_count(row.hyps)
            for i in range(view.dset_count(row.deps)):
                if (view.dset_item(row.deps, i) >> 32) == DEP_LOCAL:
                    n += 1
        except e:
            raise _context(e, String("a theorem's proof: "))
        if n == 0 and m == 0:
            continue
        count += 1
        _u32(entries, p)
        _u32(entries, n)
        _u32(entries, m)
        _u32(entries, 0)
        _u32(entries, 0)
        entries.append(0)
    var out = List[UInt8]()
    _u32(out, count)
    out.extend(entries^)
    return out^


def _export_order(meta: _St9MetaView[_], mut budget: Budget) raises StoreError -> List[Int]:
    """The `Proven` providers' positions by canonical name, which is by statement identity."""
    _charge(budget, len(meta.stmt_sid()) + len(meta.proven()))
    var sid_at = Dict[Int, Identity]()
    for i in range(len(meta.stmt_sid())):
        sid_at[meta.position(i)] = meta.stmt_sid()[i]
    var keys = List[Identity](capacity=len(meta.proven()))
    var positions = List[Int](capacity=len(meta.proven()))
    for global_position in meta.proven():
        var p = global_position - meta.start
        keys.append(sid_at.get(p).value())
        positions.append(p)
    return _ordered(positions, _stable_order(_ByIdentity(keys), len(keys), budget))


def _position_lower_bound(positions: Span[mut=False, Int, _], position: Int) -> Int:
    # Section-2 order is nondecreasing: a definition may provide several parts.
    # Halving the interval terminates even with repeated positions.
    var lo = 0
    var hi = len(positions)
    while lo < hi:
        var mid = lo + (hi - lo) // 2
        if positions[mid] < position:
            lo = mid + 1
        else:
            hi = mid
    return lo


def _sid_of(meta: _St9MetaView[_], position: Int) -> Identity:
    var i = _position_lower_bound(meta.stmt_position(), position + meta.start)
    if i < len(meta.stmt_position()) and meta.stmt_position()[i] == position + meta.start:
        return meta.stmt_sid()[i]
    return Identity(_Digest(fill=0))


def _reuse(rows: _St9Rows) -> Dict[Int, Int]:
    """Reuse counts (ST9.1): the `PROOF` rows whose `D` operand cites a declaration, each row once.

    An own declaration is keyed by its section-2 position, through its `DECL`
    row; an imported one at part 0 by minus one minus its section-1
    position, through its `REF` row.
    """
    var out = Dict[Int, Int]()
    var cited = List[Int]()
    for r in range(rows.base, rows.end()):
        var tag = rows.tag(r)
        if tag < _T_PROOF:
            continue
        cited.clear()
        var layout = proof_layout(tag - _T_PROOF).as_bytes()
        var at = 0
        var i = 0
        while i < len(layout):
            var c = layout[i]
            if c == 42 or c == 63:  # `*` and `?`: a count, then the group's letters that many times
                var count = Int(rows.op(r, at))
                at += 1
                var end = i + 1
                while layout[end] != 59:
                    end += 1
                for _ in range(count):
                    for j in range(i + 1, end):
                        if layout[j] == 68:
                            cited.append(Int(rows.op(r, at)))
                        at += 1
                i = end + 1
            else:
                if c == 68:  # `D`
                    cited.append(Int(rows.op(r, at)))
                at += 1
                i += 1
        for k in range(len(cited)):
            var q = cited[k]
            var first = True
            for j in range(k):
                if cited[j] == q:
                    first = False
            if first and q >= rows.base and q < rows.end() and rows.tag(q) == _T_DECL:
                var position = Int(rows.op(q, 0))
                out[position] = out.get(position, 0) + 1
            elif first and q >= rows.base and q < rows.end() and rows.tag(q) == _T_REF and rows.op(q, 1) == 0:
                # An imported declaration at part 0, keyed by -(its section-1 position + 1).
                var key = -(Int(rows.op(q, 0)) + 1)
                out[key] = out.get(key, 0) + 1
    return out^


def _profile_statements(w: ArcPointer[DagWriter], mut engine: Constructor, core: _St9Core, reuse: Dict[Int, Int],
                        mut budget: Budget) raises StoreError -> List[_ManifestStatement]:
    """The profile's providers as kind-4 statements (ST7.3): no partition, each with its reuse through its `REF` row."""
    var out = List[_ManifestStatement]()
    if core.profile_start == core.library_start:
        return out^
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var sorted = _sorted_identities(core.identities, budget)
    var position = Dict[Identity, Int]()
    for i in range(len(sorted)):
        _charge(budget, 1)
        position[sorted[i]] = i
    var seen = Dict[Identity, Bool]()
    for i in range(core.profile_start, core.library_start):
        var kind: UInt8
        try:
            kind = w[].view().decl_kind(DeclId(core.decls[i]))
        except e:
            raise _context(e, "")
        var parts: List[Int]
        if kind == DECL_PROVEN or kind == DECL_AXIOM:
            parts = [0]
        else:
            parts = _definitional_parts(w[].view(), DeclId(core.decls[i]), kind)
        _charge(budget, 1)
        var at = position.get(core.identities[i]).value()
        for part in parts:
            var key: NodeId
            try:
                key = engine.provided_statement(core.decls[i], budget, part=UInt32(part))
            except e:
                raise _context(e, String("a profile provider's statement key: "))
            var sid = _st9_statement_identity(w[].view(), key, ids, budget)
            # The profile restates some statements (a definition, then its equation as a theorem): the first provider
            # in commit order provides it (Rule L1).
            if sid in seen:
                continue
            seen[sid] = True
            out.append(_ManifestStatement(sid, PROFILE, None, Reference(core.identities[i], UInt32(part)),
                                          reuse.get(-(at + 1), 0)))
    return out^


def _statements(meta: _St9Meta, reuse: Dict[Int, Int], part_of: List[Int],
                var profile: List[_ManifestStatement], mut budget: Budget) raises StoreError -> List[_ManifestStatement]:
    """Section 3 of the manifest: every provider of the library and of the profile, by statement identity.

    `part_of` gives the partition of each library position.
    """
    var out = profile^
    for i in range(len(meta.stmt_sid)):
        out.append(_ManifestStatement(meta.stmt_sid[i], meta.stmt_kind[i], Optional(part_of[meta.stmt_position[i]]),
                                      Reference(meta.identities[meta.stmt_position[i]], UInt32(meta.stmt_part[i])),
                                      reuse.get(meta.stmt_position[i], 0)))
    var keys = List[Identity](capacity=len(out))
    for st in out:
        keys.append(st.identity)
    return _ordered(out, _stable_order(_ByIdentity(keys), len(keys), budget))


comptime _SUB_BYTES = 1 << 24
"""A sub-partition's size limit (ST9.1): a run ends before the declaration whose rows would take it past this.

The estimate does not bound the encoded bytes (a container of 1.47 times it was seen), so the limit leaves a factor of
four below ST1.3's 64 MiB container limit, and `_st9_partition` refuses a partition whose container still exceeds
it: one declaration's rows alone can."""


struct _St9Written(Movable):
    """A written library: its partitions in order, its manifest and what they hold."""

    var partitions: List[List[UInt8]]
    var manifest: List[UInt8]
    var declarations: Int
    var providers: Int
    var exports: Int
    var dropped: Int
    var rows: Int
    """Rows over every partition."""
    var bytes: Int
    """Partition bytes over every partition."""
    var count: Int
    """The partitions written: `len(partitions)` when they are kept, also when they were published as they came."""
    var parent: Optional[Identity]
    """The version the manifest extends: the base `CURRENT` its publication requires."""

    def __init__(out self, var partitions: List[List[UInt8]], var manifest: List[UInt8], declarations: Int,
                 providers: Int, exports: Int, dropped: Int, rows: Int, bytes: Int, parent: Optional[Identity],
                 count: Int = -1):
        self.parent = parent
        self.count = count if count >= 0 else len(partitions)
        self.partitions = partitions^
        self.manifest = manifest^
        self.declarations = declarations
        self.providers = providers
        self.exports = exports
        self.dropped = dropped
        self.rows = rows
        self.bytes = bytes


struct _St9MetaView[o: Origin[mut=False]](Movable):
    """Borrow a partition's metadata; position ranges retain global indices, localized only at use."""

    var meta: Pointer[_St9Meta, Self.o]
    var start: Int
    var end: Int
    var stmt_lo: Int
    var stmt_hi: Int
    var key_lo: Int
    var key_hi: Int
    var proof_lo: Int
    var proof_hi: Int

    def __init__(out self, ref[Self.o] meta: _St9Meta, start: Int, end: Int):
        self.meta = Pointer(to=meta)
        self.start = start
        self.end = end
        self.stmt_lo = _position_lower_bound(meta.stmt_position, start)
        self.stmt_hi = _position_lower_bound(meta.stmt_position, end)
        self.key_lo = _position_lower_bound(meta.keyed, start)
        self.key_hi = _position_lower_bound(meta.keyed, end)
        self.proof_lo = _position_lower_bound(meta.proven, start)
        self.proof_hi = _position_lower_bound(meta.proven, end)

    def own(self) -> Span[UInt32, origin_of(self.meta[].own)]:
        return Span(self.meta[].own)[self.start:self.end]

    def decl_bytes(self) -> Span[List[UInt8], origin_of(self.meta[].decl_bytes)]:
        return Span(self.meta[].decl_bytes)[self.start:self.end]

    def identities(self) -> Span[Identity, origin_of(self.meta[].identities)]:
        return Span(self.meta[].identities)[self.start:self.end]

    def stmt_position(self) -> Span[Int, origin_of(self.meta[].stmt_position)]:
        return Span(self.meta[].stmt_position)[self.stmt_lo:self.stmt_hi]

    def stmt_part(self) -> Span[Int, origin_of(self.meta[].stmt_part)]:
        return Span(self.meta[].stmt_part)[self.stmt_lo:self.stmt_hi]

    def stmt_sid(self) -> Span[Identity, origin_of(self.meta[].stmt_sid)]:
        return Span(self.meta[].stmt_sid)[self.stmt_lo:self.stmt_hi]

    def stmt_kind(self) -> Span[UInt8, origin_of(self.meta[].stmt_kind)]:
        return Span(self.meta[].stmt_kind)[self.stmt_lo:self.stmt_hi]

    def keyed(self) -> Span[Int, origin_of(self.meta[].keyed)]:
        return Span(self.meta[].keyed)[self.key_lo:self.key_hi]

    def keyed_names(self) -> Span[List[String], origin_of(self.meta[].keyed_names)]:
        return Span(self.meta[].keyed_names)[self.key_lo:self.key_hi]

    def proven(self) -> Span[Int, origin_of(self.meta[].proven)]:
        return Span(self.meta[].proven)[self.proof_lo:self.proof_hi]

    def position(self, i: Int) -> Int:
        return self.stmt_position()[i] - self.start


def _same_declarations(part: _St9MetaView[_], content: Span[mut=False, UInt8, _]) raises StoreError -> Bool:
    # SG2: compare exact canonical bytes, without allocating a second encoded section.
    var starts = _declaration_starts(content)
    if len(starts) != len(part.decl_bytes()):
        return False
    for i in range(len(starts)):
        var at = starts[i]
        var length = _get_u32(content, at + 32)
        if length != len(part.decl_bytes()[i]):
            return False
        for j in range(32):
            if content[at + j] != part.identities()[i].bytes[j]:
                return False
        for j in range(length):
            if content[at + 36 + j] != part.decl_bytes()[i][j]:
                return False
    return True


struct _St9Part(Movable):
    """One written sub-partition: its file, its record and its reuse counts in library keys."""

    var file: List[UInt8]
    var record: _ManifestPartition
    var rows: Int
    var reuse: Dict[Int, Int]

    def __init__(out self, var file: List[UInt8], var record: _ManifestPartition, rows: Int,
                 var reuse: Dict[Int, Int]):
        self.file = file^
        self.record = record^
        self.rows = rows
        self.reuse = reuse^


struct _St9Imports(Movable):
    """Incremental declaration prefix shared by a publication or validation pass.

    Only declarations before `through` are present. Retrying a run leaves this
    prefix unchanged; rows-only pieces do not advance it. SG6 ordering remains
    explicit: dictionary iteration only fills declaration-indexed selection slots.
    """

    var through: Int
    var identity_of: Dict[UInt32, Identity]
    var kinds: Dict[Identity, UInt8]
    var sorted: List[Identity]
    var position: Dict[Identity, Int]

    def __init__(out self, view: DagView, core: _St9Core, mut budget: Budget,
                 ordered: Bool) raises StoreError:
        self.through = 0
        self.identity_of = Dict[UInt32, Identity]()
        self.kinds = Dict[Identity, UInt8]()
        self.sorted = List[Identity]()
        self.position = Dict[Identity, Int]()
        for i in range(len(core.decls)):
            self.add(view, core, core.decls[i], core.identities[i])
        if ordered:
            self.sorted = _sorted_identities(core.identities, budget)
            self.number()

    def add(mut self, view: DagView, core: _St9Core, decl: UInt32, id: Identity) raises StoreError:
        self.identity_of[decl] = id
        var library = core.library_kinds.get(id)
        try:
            self.kinds[id] = library.value() if library else view.decl_kind(DeclId(decl))
        except e:
            raise _context(e, "")

    def number(mut self):
        for i in range(len(self.sorted)):
            self.position[self.sorted[i]] = i

    def advance(mut self, view: DagView, core: _St9Core, meta: _St9Meta, start: Int,
                mut budget: Budget, ordered: Bool) raises StoreError:
        """Add each new declaration once; ordered prefixes merge sorted new identities.

        Loops are bounded by the declaration prefix. Sorting and merging are
        charged before the ordered list changes (G3); a refused pass is discarded.
        """
        if start == self.through:
            return
        if start < self.through or start > len(meta.own):
            raise StoreError(StoreErrorKind.LIBRARY, "declaration import prefix moved backwards or past its end")
        var added = List[Identity]()
        for i in range(self.through, start):
            self.add(view, core, meta.own[i], meta.identities[i])
            if ordered:
                added.append(meta.identities[i])
        if ordered:
            var next_ids = _sorted_identities(added, budget)
            _charge(budget, len(self.sorted) + len(next_ids))
            var merged = List[Identity](capacity=len(self.sorted) + len(next_ids))
            var a = 0
            var b = 0
            while a < len(self.sorted) and b < len(next_ids):
                if _identity_less(next_ids[b], self.sorted[a]):
                    merged.append(next_ids[b])
                    b += 1
                else:
                    merged.append(self.sorted[a])
                    a += 1
            merged.extend(self.sorted[a:])
            merged.extend(next_ids[b:])
            self.sorted = merged^
            self.number()
        self.through = start


def _library_reuse(local: Dict[Int, Int], sorted: List[Identity], start: Int, own_at: Dict[Identity, Int],
                   core_key: Dict[Identity, Int]) raises StoreError -> Dict[Int, Int]:
    """A partition's reuse counts (`_reuse`) in library keys: an own declaration by its position in the library's
    declarations, an imported one of an earlier sub-partition likewise, a core or profile one by `-(its position in
    the core's sorted identities + 1)`."""
    var out = Dict[Int, Int]()
    for item in local.items():
        var key: Int
        if item.key >= 0:
            key = start + item.key
        else:
            var id = sorted[-item.key - 1]
            var at = own_at.get(id)
            key = at.value() if at else core_key.get(id).value()
        out[key] = out.get(key, 0) + item.value
    return out^


def _st9_partitions(view: DagView, core: _St9Core, meta: _St9Meta, imports: _St9Imports, start: Int, end: Int, name: String, first_sub: Int,
                    provenance: Dict[UInt32, Tuple[String, String]], own_at: Dict[Identity, Int],
                    core_key: Dict[Identity, Int], mut chain: _St9Chain, sub_bytes: Int, limits: ContainerLimits,
                    mut budget: Budget, used_imports: Bool = False) raises StoreError -> List[_St9Part]:
    """Write the run of declarations at positions [start, end) as sub-partitions `first_sub`, … of the theory `name`
    (ST9.1, ST9.9).

    Each imports the core, the profile and every earlier declaration,
    depends on the sub-partition before it and continues its segment. Its
    rows are numbered after `chain`'s, the rows the earlier sub-partitions
    stored, which it references by number; it adds its own to `chain`.

    With `used_imports`, a later version's over an imported base (ST9.1,
    detached additions), each sub-partition's section 1 lists only the
    declarations its `REF` rows name (`_st9_piece_imports`), numbered before
    the piece is emitted.

    The run's rows are cut by their size estimate (`_st9_piece_ends`): a run
    within `sub_bytes` is one sub-partition, holding its declarations; a
    larger one, a single declaration, puts its rows before its `DECL` row in
    rows-only sub-partitions first. A sub-partition whose container exceeds
    ST1.3's limits is taken back and cut again nearer its start
    (`_st9_mid_cut`), so the bytes depend on the content alone.

    Returns:
        The sub-partitions in order, the declarations in the last; empty when the run has several declarations,
        none of whose rows can be cut off and whose container exceeds the limits: the caller splits the run.

    Raises:
        StoreError: `LIMIT` when one declaration's `DECL` row and the rows after it alone exceed the limits; what
            the writer and the encoders raise.
    """
    var part = _St9MetaView(meta, start, end)
    var empty = _St9MetaView(meta, start, start)
    var used_sorted = List[Identity]()
    var sel = _St9Selection(Int(view.count[T_DECL]()), core.segment)
    try:
        for item in imports.identity_of.items():
            sel.import_declaration(DeclId(item.key), 0 if used_imports else imports.position[item.value])
    except e:
        raise _context(e, "")
    for i in range(len(part.own())):
        sel.own_declaration(DeclId(part.own()[i]), i)
    var order = _export_order(part, budget)
    for p in order:
        sel.export(ProofId(_proof_of(view, part.own()[p])))
    var run = _st9_mark_run(view, sel, _LayoutOperands(), chain, budget, require_verified=True)
    var out = List[_St9Part]()
    try:
        var ends = _st9_piece_ends(view, sel, run, sub_bytes, budget)
        var lo = 0
        var i = 0
        while i < len(ends):
            var hi = ends[i]
            var last = hi == len(run.seqs)
            if used_imports:
                used_sorted = _number_used_imports(view, sel, run, lo, hi, imports.identity_of, budget)
            ref sorted = used_sorted if used_imports else imports.sorted
            var rows = _st9_emit_piece(view, sel, run, lo, hi, chain, budget)
            var sub = first_sub + len(out)
            var written: List[_St9Part]
            if last:
                written = _st9_piece_file(view, rows, part, sorted, imports.kinds, name, sub, provenance, own_at, core_key,
                                          order, sel.proof_rows, start, chain, limits, budget)
            else:
                written = _st9_piece_file(view, rows, empty, sorted, imports.kinds, name, sub, provenance, own_at, core_key,
                                          List[Int](), List[Int](), start, chain, limits, budget)
            if len(written) == 1:
                # Its rows' citation sets, and its exports' proof citations (ST9.1).
                var exports = List[Tuple[Int, Int]]()
                if last:
                    for x in range(len(order)):
                        exports.append((order[x], sel.proof_rows[x]))
                if last:
                    chain.cites.add(rows, part.identities(), sorted, exports)
                else:
                    chain.cites.add(rows, List[Identity](), sorted, exports)
                out.append(written.pop())
                lo = hi
                i += 1
                continue
            # Too large for ST1.3's container: cut nearer its start, or split the run's declarations.
            _st9_unemit(run, chain)
            var mid = _st9_mid_cut(view, run, lo, hi)
            if mid > 0:
                ends.insert(i, mid)
                continue
            if end - start > 1:
                _st9_unemit_run(run, chain)
                _st9_finish_run(run, chain)
                return List[_St9Part]()
            if last:
                raise StoreError(StoreErrorKind.LIMIT, String("sub-partition ", sub, ": declaration ", start,
                                 "'s DECL row and the rows after it (", rows.count(), " rows) exceed ST1.3's container ",
                                 "limits alone"))
            raise StoreError(StoreErrorKind.LIMIT, String("sub-partition ", sub, ": rows-only, ", rows.count(),
                             " rows of declaration ", start, " with no allowed cut (one row, or a local with its fix ",
                             "frame) exceed ST1.3's container limits alone"))
    except e:
        _st9_finish_run(run, chain)
        raise e^
    _st9_finish_run(run, chain)
    return out^


def _number_used_imports[D: _DeclOperands](view: DagView, mut sel: _St9Selection, mut run: _St9Run[D], lo: Int, hi: Int,
                                           identity_of: Dict[UInt32, Identity], mut budget: Budget) raises StoreError -> List[Identity]:
    """Section 1 of a piece that lists only the declarations it names: their identities, increasing, each one's
    position set in `sel` for its `REF` rows."""
    var decls = _st9_piece_imports(view, sel, run, lo, hi, budget)
    var ids = List[Identity]()
    try:
        for d in decls:
            ids.append(identity_of[d])
    except e:
        raise _context(e, String("an imported declaration with no identity: "))
    var sorted = _sorted_identities(ids, budget)
    var position = Dict[Identity, Int]()
    for i in range(len(sorted)):
        position[sorted[i]] = i
    for i in range(len(decls)):
        var at: Int
        try:
            at = position[ids[i]]
        except e:
            raise _context(e, "")
        sel.import_declaration(DeclId(decls[i]), at)
    return sorted^


def _st9_piece_file(view: DagView, rows: _St9Rows, part: _St9MetaView[_], sorted: List[Identity], kinds: Dict[Identity, UInt8],
                    name: String, sub: Int, provenance: Dict[UInt32, Tuple[String, String]], own_at: Dict[Identity, Int],
                    core_key: Dict[Identity, Int], order: List[Int], proof_rows: List[Int], start: Int,
                    chain: _St9Chain, limits: ContainerLimits, mut budget: Budget) raises StoreError -> List[_St9Part]:
    """One sub-partition's file from its rows (ST9.9, steps 3 and 4): `part`'s declarations, none for a rows-only
    one, and their exports. Empty when its container exceeds ST1.3's limits."""
    var exports = List[_St9Export]()
    for i in range(len(order)):
        var sid = _sid_of(part, order[i])
        exports.append(_St9Export(_canonical_name(sid), _digest(sid), order[i], proof_rows[i]))
    var reuse: Dict[Int, Int]
    try:
        reuse = _library_reuse(_reuse(rows), sorted, start, own_at, core_key)
    except e:
        raise _context(e, String("reuse counts: "))
    var dag = _st9_encode_after(rows, Span(chain.tags)[:rows.base], len(sorted), len(part.own()), budget)
    var sections = _St9Sections()
    try:
        sections.set(1, _st9_put_imports(sorted))
    except e:
        raise StoreError(e.kind, String("sub-partition ", sub, ": ", e.message))
    sections.set(2, _st9_put_decls(part.decl_bytes()))
    sections.set(3, _section3(name, part))
    sections.set(4, _section4(part, provenance, budget))
    sections.set(6, _section6(kinds, sorted, part))
    sections.set(7, _section7(part))
    sections.set(9, _section9(view, part))
    var file: List[UInt8]
    try:
        file = _st9_write_partition(sections^, dag, _st9_encode_exports(exports, budget), budget, limits)
    except e:
        # ST1.3's container and section limits, by their exact refusals (`container`, `_sections`), not the budget.
        if e.kind == StoreErrorKind.LIMIT and (e.message == "container exceeds byte limit"
                                                or e.message == "section payload exceeds byte limit"
                                                or e.message == "section content exceeds the section limit"):
            # ST9.1: a sub-partition exceeding ST1.3's container limits is cut again by the caller.
            return List[_St9Part]()
        raise e^
    var dependencies = List[Int]()
    if sub > 0:
        dependencies.append(sub - 1)
    var record = _ManifestPartition(name, sub, _file_hash(file), len(file), dag.rows, Identity(dag.root.copy()),
                                    dependencies^, len(part.own()), len(part.stmt_sid()), len(exports), 0)
    var out = List[_St9Part]()
    out.append(_St9Part(file^, record^, dag.rows, reuse^))
    return out^


struct _St9Base(Copyable, Movable):
    """A base version that a later version extends (ST7.2): its manifest's hash, partitions, statements and
    declaration index, and, when its rows were loaded, each row's bank id and tag by library number (ST9.1).

    `imported` marks a base whose statements alone were imported (`_st9_import_all`): the later version's
    sub-partitions are then detached (ST9.1), a new row chain from 0 that names only the declarations it uses.
    """

    var current: Identity
    var manifest: ArcPointer[_Manifest]
    """Shared immutable metadata from the imported version."""
    var ids: List[UInt32]
    var tags: List[UInt8]
    var imported: Bool
    var cites: _St9Cites
    """For a loaded base, its rows' citation sets (the load's, ST9.1)."""

    def __init__(out self, current: Identity, var manifest: ArcPointer[_Manifest],
                 var ids: List[UInt32], var tags: List[UInt8], imported: Bool = False,
                 var cites: _St9Cites = _St9Cites()):
        self.current = current
        self.manifest = manifest^
        self.ids = ids^
        self.tags = tags^
        self.imported = imported
        self.cites = cites^


def _bank_table(tag: UInt8) -> Int:
    """The writer's bank table of a row of `tag` that a chain keeps (ST9.1); -1 for `DECL`, `PART` and `REF`."""
    if tag <= _T_CLASS:
        return T_NODE
    if tag == _T_POOL:
        return T_POOL
    if tag == _T_LOCAL:
        return T_LOCAL
    if tag == _T_CONTEXT:
        return T_CONTEXT
    if tag == _T_HSET:
        return T_HSET
    if tag == _T_DSET:
        return T_DSET
    if tag == _T_THEORY:
        return T_THEORY
    if tag >= _T_PROOF:
        return T_PROOF
    return -1


def _st9_seed_chain(view: DagView, base: Optional[_St9Base]) raises StoreError -> _St9Chain:
    """The chain a library's next sub-partition continues: empty for a first version; for a later one, every row
    the base's partitions stored, mapped to the writer's bank by its load (ST9.1)."""
    var chain = _St9Chain(view)
    if base:
        ref b = base.value()
        var rows = 0
        for r in b.manifest[].partitions:
            rows += r.rows
        if len(b.ids) != len(b.tags) or len(b.tags) != rows:
            raise StoreError(StoreErrorKind.LIBRARY, "the base's loaded rows are not its partitions' rows")
        for x in range(len(b.tags)):
            chain.keep(_bank_table(b.tags[x]), b.ids[x], x, b.tags[x])
        if rows > 0:
            # Its proofs' rows may be shared by the next sub-partition's: their citation sets continue (ST9.1).
            if len(b.cites.row_set) != rows:
                raise StoreError(StoreErrorKind.LIBRARY, "the base's loaded rows come without their citation sets")
            chain.cites = b.cites.copy()
    return chain^


trait _PartitionSink:
    """Where `_st9_write_into` puts each sub-partition's file as soon as it is encoded."""

    def put(mut self, var file: List[UInt8], mut budget: Budget) raises StoreError:
        ...


struct _KeptPartitions(_PartitionSink):
    """Keep every partition's bytes, in order (`_st9_write_library`)."""

    var files: List[List[UInt8]]

    def __init__(out self):
        self.files = List[List[UInt8]]()

    def put(mut self, var file: List[UInt8], mut budget: Budget) raises StoreError:
        self.files.append(file^)

    def take(deinit self) -> List[List[UInt8]]:
        return self.files^


def _file_worker_config() raises StoreError -> IORuntimeConfig:
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = 1
    config.report_unhandled_fiber_errors = False
    try:
        config.blocking_pool = BlockingPool(max_workers=1, idle_timeout=config.blocking_idle_timeout)
    except e:
        raise StoreError(StoreErrorKind.IO, String("file worker: ", e))
    return config^


@fieldwise_init
struct _InstallPartitionJob(OnceThunk, Movable, ThreadTransferable):
    # There is exactly one pending install. The owner joins before touching
    # the publication again, including on failure and destruction.
    var publication: ArcPointer[_Publication]
    var file: List[UInt8]
    var steps: UInt64
    comptime Out = _SpentResult[Int]
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> Self.Out:
        var budget = Budget(self.steps)
        try:
            _ = self.publication[].install(Span(self.file), budget)
            return Self.Out(Ok(0), self.steps - budget.remaining)
        except e:
            return Self.Out(Err(e^), self.steps - budget.remaining)


struct _PublishedPartitions(_PartitionSink):
    """Overlap one owned file install with encoding the next partition."""

    var publication: ArcPointer[_Publication]
    var pending: Optional[_Background[_SpentResult[Int]]]
    var config: IORuntimeConfig

    def __init__(out self, var publication: _Publication) raises StoreError:
        self.publication = ArcPointer(publication^)
        self.pending = None
        try:
            self.config = _file_worker_config()
        except e:
            self.publication[].abort()
            raise e^

    def join(mut self, mut budget: Budget) raises StoreError:
        if self.pending:
            var result = self.pending.take().join()
            if not result:
                raise StoreError(StoreErrorKind.IO, "partition install ended without a result")
            _ = result.take().take(budget)

    def put(mut self, var file: List[UInt8], mut budget: Budget) raises StoreError:
        self.join(budget)
        self.pending = Optional(_Background(IO[_SpentResult[Int], Never].blocking(
            _InstallPartitionJob(self.publication.copy(), file^, budget.remaining)), self.config))

    def finish(mut self, manifest: List[UInt8], mut budget: Budget) raises StoreError -> Identity:
        self.join(budget)
        return self.publication[].finish(manifest, budget).manifest

    def abort(mut self):
        if self.pending:
            _ = self.pending.take().join()
        self.publication[].abort()

    def __deinit__(deinit self):
        if self.pending:
            _ = self.pending.take().join()
        self.publication[].abort()


@fieldwise_init
struct _ReadPartitionJob(OnceThunk, Movable, ThreadTransferable):
    var snapshot: ArcPointer[_Snapshot]
    var position: Int
    var steps: UInt64
    comptime Out = _SpentResult[List[UInt8]]
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> Self.Out:
        var budget = Budget(self.steps)
        try:
            var bytes = self.snapshot[].read_partition(self.position, budget)
            return Self.Out(Ok(bytes^), self.steps - budget.remaining)
        except e:
            return Self.Out(Err(e^), self.steps - budget.remaining)


struct _PartitionPrefetch(Movable):
    var snapshot: ArcPointer[_Snapshot]
    var position: Int
    var end: Int
    var pending: Optional[_Background[_SpentResult[List[UInt8]]]]
    var config: IORuntimeConfig

    def __init__(out self, snapshot: ArcPointer[_Snapshot], first: Int, end: Int) raises StoreError:
        self.snapshot = snapshot.copy()
        self.position = first
        self.end = end
        self.pending = None
        self.config = _file_worker_config()

    def read(mut self, mut budget: Budget) raises StoreError -> List[UInt8]:
        if not self.pending:
            self.start(budget.remaining)
        var outcome = self.pending.take().join()
        if not outcome:
            raise StoreError(StoreErrorKind.IO, "partition read ended without a result")
        var bytes = outcome.take().take(budget)
        self.position += 1
        if self.position < self.end:
            self.start(budget.remaining)
        return bytes^

    def start(mut self, steps: UInt64):
        self.pending = Optional(_Background(IO[_SpentResult[List[UInt8]], Never].blocking(
            _ReadPartitionJob(self.snapshot.copy(), self.position, steps)), self.config))


struct _St9Alias(Copyable, Movable):
    """An alias a version writes (section 4, Definition L-3): a base version's, by statement identity, or a new one
    naming the statement a bank declaration provides at a part: a `Proven` this version declares, or a statement a
    version-6 source names (ST6.5), whatever provides it."""

    var name: String
    var declaration: UInt32
    """The bank declaration whose statement it names; `NONE` for a base alias, which names `statement`."""
    var statement: Identity
    var type_variables: List[String]
    var part: UInt32
    """The part of `declaration` that provides the statement."""
    var source: List[String]
    """The five names of the source that gave it (ST6.5 version 6), or none: for refusals only, since section 4 does
    not record it."""

    def __init__(out self, name: String, declaration: UInt32, statement: Identity, var type_variables: List[String],
                 part: UInt32 = 0, var source: List[String] = List[String]()):
        self.name = name
        self.declaration = declaration
        self.statement = statement
        self.type_variables = type_variables^
        self.part = part
        self.source = source^


def _provider_names(view: DagView, mut engine: Constructor, d: UInt32, part: UInt32,
                    mut budget: Budget) raises StoreError -> List[String]:
    """The type-variable names, in key order, of the statement a declaration provides at a part (Definition L-3): a
    keyed theorem's the article gave (`_key_names`), any other provider's as it states them in key order."""
    var kind: UInt8
    var params = 0
    try:
        kind = view.decl_kind(DeclId(d))
        if kind == DECL_PROVEN:
            params = Int(view.decl_operand(DeclId(d), 2))
    except e:
        raise _context(e, String("a provider's type-variable names: "))
    var out = List[String]()
    try:
        if part == 0 and kind == DECL_PROVEN and params >= 1 and params <= _PERMUTED:
            return _key_names(view, engine, DeclId(d), params, budget)
        for t in engine.statement_type_variables(d, budget, part=part):
            out.append(_tvar_name(view, t))
    except e:
        raise _context(e, String("a provider's type-variable names: "))
    return out^


def _st9_base_aliases(m: _Manifest) -> List[_St9Alias]:
    """A version's aliases, by statement identity: what its next version carries forward."""
    var out = List[_St9Alias]()
    for a in m.names:
        if a.statement >= 0 and a.statement < len(m.statements):
            out.append(_St9Alias(a.name, NONE, m.statements[a.statement].identity, a.type_variables.copy()))
    return out^


def _source_text(source: List[String]) -> String:
    return String(" (", " ".join(source), ")") if len(source) == 5 else String()


def _resolve_aliases(aliases: List[_St9Alias], meta: _St9Meta, mut budget: Budget,
                     imported: Dict[Int, Tuple[Identity, List[String]]] = Dict[Int, Tuple[Identity, List[String]]]()
                     ) raises StoreError -> List[_St9Alias]:
    """Each alias by statement: a new one takes its declaration's statement, an own provider's from `meta`, an
    imported or profile provider's from `imported` (by `declaration << 32 | part`: the statement and its
    type-variable names). A name the version binds to another statement is refused (`CONFLICT`, naming both
    sources); the same name for the same statement is kept once, with the earlier source. A source's statement no
    provider of the version states names nothing (ST9.9)."""
    var out = List[_St9Alias]()
    var by_name = Dict[String, Int]()
    for a in aliases:
        _charge(budget, 1 + a.name.byte_length())
        var x = a.copy()
        if a.declaration != NONE:
            var sid = meta.stated.get(Int(a.declaration)) if a.part == 0 else None
            if sid:
                x.statement = sid.value()
                x.type_variables = meta.stated_names.get(Int(a.declaration), List[String]()).copy()
            else:
                var other = imported.get((Int(a.declaration) << 32) | Int(a.part))
                if not other:
                    if len(a.source) == 5:
                        continue
                    raise _refuse(String("alias ", a.name, ": declaration ", a.declaration, " provides no statement"))
                x.statement = other.value()[0]
                x.type_variables = other.value()[1].copy()
        if a.name.startswith("judgment.stmt."):
            raise _refuse(String("alias ", a.name, ": a canonical name is not an alias"))
        if a.declaration != NONE and not _is_library_name(a.name):
            # A new alias is a library name (Definition L-3a); a base version's is kept as it was written.
            raise _refuse(String("alias ", a.name, ": not a library name"))
        var known = by_name.get(x.name)
        if known:
            ref y = out[known.value()]
            if y.statement != x.statement:
                raise StoreError(StoreErrorKind.CONFLICT, String("the name ", x.name, " already names statement ",
                                                                y.statement, _source_text(y.source),
                                                                " in this version, not ", x.statement,
                                                                _source_text(x.source)))
        else:
            by_name[x.name] = len(out)
            out.append(x^)
    return out^


def _manifest_names(aliases: List[_St9Alias], statements: List[_ManifestStatement],
                    mut budget: Budget) raises StoreError -> List[_ManifestName]:
    """Section 4: each alias whose statement the version provides, by name in byte order."""
    _charge(budget, len(statements) + len(aliases))
    var positions = Dict[Identity, Int]()
    for i in range(len(statements)):
        positions[statements[i].identity] = i
    var out = List[_ManifestName]()
    var keys = List[String]()
    for a in aliases:
        var at = positions.get(a.statement)
        if at:
            _charge(budget, a.name.byte_length())
            out.append(_ManifestName(a.name, at.value(), a.type_variables.copy()))
            keys.append(a.name)
    return _ordered(out, _stable_order(_ByBytes(keys), len(keys), budget))


def _st9_write_library(bank: DagBank, w: ArcPointer[DagWriter], mut engine: Constructor, core: _St9Core, name: String,
                       provenance: Dict[UInt32, Tuple[String, String]], mut budget: Budget,
                       sub_bytes: Int = _SUB_BYTES, parent: Optional[Identity] = None,
                       base: Optional[_St9Base] = None, container: Int = 0,
                       supersede: List[Identity] = List[Identity](),
                       withdraw: List[Identity] = List[Identity](),
                       aliases: List[_St9Alias] = List[_St9Alias]()) raises StoreError -> _St9Written:
    """Write every declaration after the core and the profile as the theory `name`, in sub-partitions, and the manifest,
    holding every partition's bytes (`_st9_write_into`); `_st9_publish_library` publishes the result.

    Returns:
        The partitions' and the manifest's bytes.
    """
    var sink = _KeptPartitions()
    var written = _st9_write_into(bank, w, engine, core, name, provenance, sink, budget, sub_bytes=sub_bytes,
                                  parent=parent, base=base, container=container, supersede=supersede, withdraw=withdraw,
                                  aliases=aliases)
    written.partitions = sink^.take()
    return written^


def _st9_write_publish_library(path: String, bank: DagBank, w: ArcPointer[DagWriter], mut engine: Constructor,
                               core: _St9Core, name: String, provenance: Dict[UInt32, Tuple[String, String]],
                               mut budget: Budget, sub_bytes: Int = _SUB_BYTES, parent: Optional[Identity] = None,
                               base: Optional[_St9Base] = None, container: Int = 0,
                               supersede: List[Identity] = List[Identity](),
                               withdraw: List[Identity] = List[Identity](),
                               aliases: List[_St9Alias] = List[_St9Alias]()) raises StoreError -> Tuple[_St9Written, Identity]:
    """Write the library and publish it at `path` as `_st9_write_library` and `_st9_publish_library` do, with the same
    bytes, but each sub-partition is installed as soon as it is encoded and then freed (`_Publication`): publication
    holds one partition's bytes at a time, not the library's.

    `LOCK` is held from the start; `CURRENT` changes only once the manifest is installed, so a failure leaves the
    base current and the partitions already installed unreferenced (the collector removes them).

    Returns:
        What was written (its partitions empty) and the new `CURRENT`.

    Raises:
        StoreError: As `_st9_write_library` and `_st9_publish_library`.
    """
    var version = parent
    if base:
        version = Optional(base.value().current)
    var sink = _PublishedPartitions(_Publication(path, version))
    try:
        var written = _st9_write_into(bank, w, engine, core, name, provenance, sink, budget, sub_bytes=sub_bytes,
                                      parent=parent, base=base, container=container, supersede=supersede,
                                      withdraw=withdraw, aliases=aliases)
        var published = sink.finish(written.manifest, budget)
        return (written^, published)
    except error:
        sink.abort()
        raise error^


def _decl_label(view: DagView, d: UInt32) -> String:
    """A declaration for a refusal: its `DeclId`, kind, name and (segment, position)."""
    try:
        var row = view.decl(DeclId(d))
        var name = List[UInt8]()
        if row.name.index != NONE:
            view.append_bytes(row.name, name)
        return String("DeclId ", d, " kind ", row.kind, " \"", String(unsafe_from_utf8=name), "\" at (", row.segment.index,
                      ", ", row.position, ")")
    except:
        return String("DeclId ", d)


def _st9_distinct_identities(view: DagView, core: _St9Core, meta: _St9Meta,
                             replaced: List[Identity] = List[Identity]()) raises StoreError:
    """Refuse a library two of whose declarations, the core's and the profile's included, have one identity.

    Section 1 lists every earlier declaration's identity, strictly
    increasing (ST8.1), so a later sub-partition could not be written; the
    library is refused here, before any partition is, naming both. A base
    theorem whose proof the version replaces (`replaced`, I4b) is declared
    again with its identity, over its imported stand-in.
    """
    var at = Dict[Identity, Int]()
    for i in range(len(core.identities)):
        at[core.identities[i]] = -(i + 1)
    for i in range(len(meta.identities)):
        var earlier = at.get(meta.identities[i])
        if earlier and earlier.value() < 0 and meta.identities[i] in replaced:
            earlier = None
        if earlier:
            var e = earlier.value()
            var first = core.decls[-e - 1] if e < 0 else meta.own[e]
            var where = String("the core or profile's") if e < 0 else String("own declaration ", e, "'s")
            raise StoreError(StoreErrorKind.LIBRARY, String("own declaration ", i, ", ", _decl_label(view, meta.own[i]),
                             ", has ", where, " identity ", meta.identities[i], ": ", _decl_label(view, first)))
        at[meta.identities[i]] = i


def _st9_write_into[K: _PartitionSink](bank: DagBank, w: ArcPointer[DagWriter], mut engine: Constructor, core: _St9Core,
                                       name: String, provenance: Dict[UInt32, Tuple[String, String]], mut sink: K,
                                       mut budget: Budget, sub_bytes: Int = _SUB_BYTES, parent: Optional[Identity] = None,
                                       base: Optional[_St9Base] = None, container: Int = 0,
                                       supersede: List[Identity] = List[Identity](),
                                       withdraw: List[Identity] = List[Identity](),
                                       aliases: List[_St9Alias] = List[_St9Alias]()) raises StoreError -> _St9Written:
    """Write every declaration after the core and the profile as the theory `name`, in sub-partitions, and the manifest
    (ST7.3, ST9.1, ST9.9).

    The declarations are taken in commit order and split by their rows'
    size estimate (`_st9_run_ends`): a run ends before the declaration whose
    newly reachable rows would take the run past `sub_bytes`, unless the run
    is empty. Each run is a sub-partition that continues the previous one's
    segment. Every row a partition publishes
    must be verified.

    Args:
        bank: The bank.
        w: Its writer, shared with `engine`.
        engine: The construction engine that produced the declarations.
        core: The bank's logic core.
        name: The theory's name, every sub-partition's.
        provenance: Each own axiom's class name and source, by declaration.
        sink: Takes each sub-partition's file, in order.
        budget: Charged.
        sub_bytes: The sub-partition limit; ST9.1 fixes 2²⁴. Tests lower it to make several sub-partitions.
        parent: The version this one extends, recorded as the manifest's parent; none for a first version.
        base: For a later version of a loaded library (`_st9_load_into`, `_St9Core.add_library`): its partitions
            are kept by hash, the new declarations continue its theory's sub-partitions, and its statements stay
            with their reuse counts raised by the new partitions' citations. Its `CURRENT` is the parent. Of an
            imported library (`_st9_import_all`), the new declarations are detached additions (ST9.1).
        container: A container limit below ST1.3's, for tests that cut sub-partitions again; 0 for ST1.3's.
        supersede: The base axioms this version proves, by statement identity (Rule L1 as amended).
        withdraw: The base statements this version withdraws, by statement identity (Rule L1 as amended).
        aliases: Section 4: the base's aliases to keep and new ones naming `Proven`s this version declares (a
            restatement left out names the base's statement). An alias of a statement the version no longer
            provides is dropped.

    Each sub-partition's file goes to `sink` as soon as it is encoded, so
    that a publishing sink holds one partition's bytes at a time.

    Returns:
        The manifest's bytes and what the library holds; its partitions are empty (they went to `sink`).

    Raises:
        StoreError: `LIBRARY` for a refused provider or form; `CONFLICT` for a name `aliases` binds to two
            statements; what the writer and the encoders raise.
    """
    var candidates = List[UInt32]()
    if len(core.decls) > 0 and Int(core.decls[len(core.decls) - 1]) != len(core.decls) - 1:
        raise _refuse("the core and the profile are not the bank's first declarations")
    for d in range(len(core.decls), Int(w[].view().count[T_DECL]())):
        candidates.append(UInt32(d))
    var earlier = List[Identity]()
    var offset = 0
    var theory = name
    var version = parent
    var detached = False
    if base:
        # Rule L1 against the base, but for the statements this version supersedes: a new proof provides them.
        for st in base.value().manifest[].statements:
            if st.identity not in supersede:
                earlier.append(st.identity)
        offset = len(base.value().manifest[].partitions)
        theory = base.value().manifest[].partitions[0].name if len(base.value().manifest[].partitions) > 0 else String()
        version = Optional(base.value().current)
        detached = base.value().imported
    elif len(supersede) > 0 or len(withdraw) > 0:
        raise _refuse("only a later version supersedes or withdraws a statement")
    var meta = _st9_meta(w, engine, core, candidates, True, budget, earlier=earlier)
    var view = bank.check_view()
    # The statements providers other than own theorems and axioms state (own definitional ones, the base's and the
    # profile's), with their type-variable names in key order, for names a source gives them.
    var imported = Dict[Int, Tuple[Identity, List[String]]]()
    if len(aliases) > 0:
        for k in range(len(meta.stmt_sid)):
            if meta.stmt_kind[k] != PROVEN and meta.stmt_kind[k] != AXIOM:
                var d = meta.own[meta.stmt_position[k]]
                imported[(Int(d) << 32) | meta.stmt_part[k]] = (meta.stmt_sid[k], _provider_names(view, engine, d, UInt32(meta.stmt_part[k]), budget))
        var by_identity = Dict[Identity, UInt32]()
        for i in range(len(core.decls)):
            by_identity[core.identities[i]] = core.decls[i]
        var stated = _profile_statements(w, engine, core, Dict[Int, Int](), budget)
        if base:
            for st in base.value().manifest[].statements:
                stated.append(st.copy())
        for st in stated:
            var d = by_identity.get(st.provider.identity)
            if not d:
                continue
            imported[(Int(d.value()) << 32) | Int(st.provider.part)] = (st.identity, _provider_names(view, engine, d.value(), st.provider.part, budget))
    # Before any partition is written: a name bound to two statements is refused.
    var named = _resolve_aliases(aliases, meta, budget, imported)
    # A base theorem whose proof this version replaces (I4b) is declared again, with its identity.
    var replaced = List[Identity]()
    if base:
        for st in base.value().manifest[].statements:
            if st.identity in supersede and st.kind == PROVEN:
                replaced.append(st.provider.identity)
    _st9_distinct_identities(view, core, meta, replaced)
    var core_sorted = _sorted_identities(core.identities, budget)
    var core_key = Dict[Identity, Int]()
    for j in range(len(core_sorted)):
        core_key[core_sorted[j]] = -(j + 1)
    var own_at = Dict[Identity, Int]()
    for i in range(len(meta.identities)):
        own_at[meta.identities[i]] = i
    var n = len(meta.own)
    var count = 0
    var records = List[_ManifestPartition]()
    var reuse = Dict[Int, Int]()
    var part_of = List[Int]()
    var position_of = List[Int]()
    var rows = 0
    var bytes = 0
    # Each declaration's export proof: the runs' size estimate follows what each run publishes.
    var proofs = List[UInt32](length=n, fill=NONE)
    for p in meta.proven:
        proofs[p] = _proof_of(view, meta.own[p])
    # A later version over an imported base starts a new row chain (ST9.1, detached additions).
    var chain = _St9Chain(view) if detached else _st9_seed_chain(view, base)
    # ST1.3's limits, or a smaller container for tests (`container`), which makes more sub-partitions.
    var limits = ContainerLimits() if container <= 0 else ContainerLimits(container, container)
    var ends = _st9_run_ends(view, _LayoutOperands(), core.segment, core.decls, meta.own, proofs, sub_bytes, chain,
                             budget)
    # The runs as (start, end); a run whose rows cannot be cut small enough is split in two (`_st9_partitions`).
    var runs = List[Tuple[Int, Int]]()
    var start = 0
    for end in ends:
        runs.append((start, end))
        start = end
    var imports = _St9Imports(view, core, budget, ordered=not detached)
    var r = 0
    while r < len(runs):
        var s0 = runs[r][0]
        var e0 = runs[r][1]
        imports.advance(view, core, meta, s0, budget, ordered=not detached)
        var parts = _st9_partitions(view, core, meta, imports, s0, e0, theory, offset + count, provenance, own_at, core_key,
                                    chain, sub_bytes, limits, budget, used_imports=detached)
        if len(parts) == 0:
            var mid = (s0 + e0) // 2
            runs[r] = (s0, mid)
            runs.insert(r + 1, (mid, e0))
            continue
        for k in range(len(parts)):
            for item in parts[k].reuse.items():
                reuse[item.key] = reuse.get(item.key, 0) + item.value
            rows += parts[k].rows
            bytes += len(parts[k].file)
            records.append(parts[k].record.copy())
            var file = List[UInt8]()
            swap(file, parts[k].file)
            sink.put(file^, budget)
            count += 1
        # The run's declarations are in its last sub-partition, at their positions in its section 2.
        for i in range(s0, e0):
            part_of.append(offset + count - 1)
            position_of.append(i - s0)
        r += 1
    if detached and len(records) > 0:
        # The new chain's first sub-partition: its rows are numbered from 0, and it depends on no partition.
        records[0].detached = True
        records[0].dependencies.clear()
    var statements: List[_ManifestStatement]
    var all_records = List[_ManifestPartition]()
    var superseded = List[_ManifestSuperseded]()
    var withdrawn = List[_ManifestWithdrawn]()
    if base:
        # The base's records, declaration index, superseded providers and withdrawals stay; its providers gain the new
        # partitions' citations.
        ref b = base.value()
        for r in b.manifest[].partitions:
            all_records.append(r.copy())
        for x in b.manifest[].superseded:
            superseded.append(x.copy())
        for x in b.manifest[].withdrawn:
            withdrawn.append(x.copy())
        var kept = List[_ManifestStatement]()
        for st in b.manifest[].statements:
            if st.identity in supersede:
                # Rule L1 as amended: the new provider replaces it; the old one stays, immutable, for its dependents.
                if st.partition:
                    superseded.append(_ManifestSuperseded(st.identity, st.provider, st.partition.value()))
                continue
            if st.identity in withdraw:
                withdrawn.append(_ManifestWithdrawn(st.provider, Optional(st.identity), String("withdrawn"), None))
                continue
            var key = core_key.get(st.provider.identity)
            var cited = reuse.get(key.value(), 0) if key else 0
            kept.append(_ManifestStatement(st.identity, st.kind, st.partition, st.provider, st.reuse + cited))
        statements = _statements(meta, reuse, part_of, kept^, budget)
    else:
        statements = _statements(meta, reuse, part_of, _profile_statements(w, engine, core, reuse, budget), budget)
    for r in records:
        all_records.append(r.copy())
    var empty_decls = List[_ManifestDecl]()

    # Each own theorem's proof citations, computed as its sub-partition was written (ST9.1).
    var proof = Dict[Identity, List[Identity]]()
    for p in meta.proven:
        var id = meta.identities[p]
        if id in chain.cites.exports:
            proof[id] = chain.cites.cites(id)
    var index: List[_ManifestDecl]
    if base:
        index = _decl_index(view, meta, part_of, position_of, base.value().manifest[].decls, core.profile(), budget, proof)
    else:
        index = _decl_index(view, meta, part_of, position_of, empty_decls, core.profile(), budget, proof)
    if base:
        _check_edits(statements, supersede, withdraw, base.value().manifest[].statements, index, reuse, core_key, budget)
    # Superseded providers in section 8 order: by statement, provider identity, part; withdrawals in section 6's.
    superseded = _ordered(superseded, _stable_order(_BySuperseded(superseded), len(superseded), budget))
    withdrawn = _ordered(withdrawn, _stable_order(_ByWithdrawn(withdrawn), len(withdrawn), budget))
    var names = _manifest_names(named, statements, budget)
    var m = _Manifest(core.profile(), version, all_records^, statements^,
                      names^, withdrawn^)
    m.decls = index^
    m.superseded = superseded^
    var manifest = _encode_manifest(m, budget)
    return _St9Written(List[List[UInt8]](), manifest^, len(meta.own), len(meta.stmt_sid), len(meta.proven), meta.dropped, rows,
                       bytes, version, count=count)


struct _EditGraph(Movable):
    # One batch's L-4 reverse graph. The earliest incoming edge retains manifest
    # order, with a record citation before a proof citation of the same row.
    var positions: Dict[Identity, Int]
    var citing: List[List[Int]]
    var first: List[Int]
    var proof: List[Bool]

    def __init__(out self, index: List[_ManifestDecl], mut budget: Budget) raises StoreError:
        _charge(budget, len(index))
        self.positions = Dict[Identity, Int]()
        self.citing = List[List[Int]](length=len(index), fill=List[Int]())
        self.first = List[Int](length=len(index), fill=-1)
        self.proof = List[Bool](length=len(index), fill=False)
        for i in range(len(index)):
            self.positions[index[i].identity] = i
            _charge(budget, len(index[i].cites) + len(index[i].proof_cites))
            for c in index[i].cites:
                self.citing[c].append(i)
                if self.first[c] < 0:
                    self.first[c] = i
            for c in index[i].proof_cites:
                # Entries beyond the library index name the profile.
                if c < len(index):
                    self.citing[c].append(i)
                    if self.first[c] < 0:
                        self.first[c] = i
                        self.proof[c] = True


def _check_edits(statements: List[_ManifestStatement], supersede: List[Identity], withdraw: List[Identity],
                 base: List[_ManifestStatement], index: List[_ManifestDecl], reuse: Dict[Int, Int],
                 core_key: Dict[Identity, Int], mut budget: Budget) raises StoreError:
    """Rule L1 as amended (theory/library.md): each superseded statement is a base axiom (kind 2) or theorem (kind 1)
    and has a theorem provider in this version, of another declaration for an axiom, the same declaration with a
    new proof for a theorem; that new proof cites neither the theorem nor one of its dependents (Definition L-4,
    read from `index`); each withdrawn one is a base theorem or
    axiom, is not provided again, and no declaration of the version cites its provider, by its record or by its
    proof (Definition L-4): `index` is the version's section 7, its own declarations' entries included."""
    if len(supersede) == 0 and len(withdraw) == 0:
        return
    _charge(budget, len(base) + len(statements))
    var base_first = Dict[Identity, Int]()
    var base_last = Dict[Identity, Int]()
    var base_next = List[Int](length=len(base), fill=-1)
    for i in range(len(base) - 1, -1, -1):
        var sid = base[i].identity
        base_next[i] = base_first.get(sid, -1)
        if sid not in base_last:
            base_last[sid] = i
        base_first[sid] = i
    var provided = Dict[Identity, Bool]()
    for st in statements:
        provided[st.identity] = provided.get(st.identity, False) or st.kind == PROVEN
    var graph = _EditGraph(index, budget)
    for sid in supersede:
        _charge(budget, 1)
        var at = base_first.get(sid, -1)
        if at < 0:
            raise _refuse(String("supersede ", sid, ": not a statement of the base"))
        while at >= 0:
            _charge(budget, 1)
            ref st = base[at]
            if st.kind != AXIOM and st.kind != PROVEN:
                raise _refuse(String("supersede ", sid, ": only an axiom or a theorem is superseded"))
            if st.kind == PROVEN:
                _check_replacement(sid, st.provider.identity, index, graph, budget)
            at = base_next[at]
        if not provided.get(sid, False):
            raise _refuse(String("supersede ", sid, ": this version proves no new provider of it"))
    for sid in withdraw:
        _charge(budget, 1)
        var at = base_last.get(sid, -1)
        if at < 0:
            raise _refuse(String("withdraw ", sid, ": not a statement of the base"))
        if base[at].kind != PROVEN and base[at].kind != AXIOM:
            raise _refuse(String("withdraw ", sid, ": only a theorem or an axiom is withdrawn"))
        var i = graph.positions.get(base[at].provider.identity, -1)
        if i >= 0 and graph.first[i] >= 0:
            var who = index[graph.first[i]].identity
            if graph.proof[i]:
                raise _refuse(String("withdraw ", sid, ": declaration ", who, "'s proof cites its provider"))
            raise _refuse(String("withdraw ", sid, ": declaration ", who, "'s record cites its provider"))
        if sid in provided:
            raise _refuse(String("withdraw ", sid, ": this version provides it again"))


struct _CitingGraph[go: Origin[mut=False]](GraphView):
    comptime Node = Int
    comptime Error = Never

    var graph: Pointer[_EditGraph, Self.go]

    def __init__(out self, graph: Pointer[_EditGraph, Self.go]):
        self.graph = graph

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        return len(self.graph[].citing[node])

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        return self.graph[].citing[node][index]


struct _DependentVisitor[go: Origin[mut=False], do: Origin[mut=True], bo: Origin[mut=True]](GraphVisitor):
    comptime Node = Int
    comptime Error = StoreError

    var root: Int
    var graph: Pointer[_EditGraph, Self.go]
    var dependent: Pointer[Dict[Int, Bool], Self.do]
    var budget: Pointer[Budget, Self.bo]

    def __init__(out self, root: Int, graph: Pointer[_EditGraph, Self.go],
                 dependent: Pointer[Dict[Int, Bool], Self.do], budget: Pointer[Budget, Self.bo]):
        self.root = root
        self.graph = graph
        self.dependent = dependent
        self.budget = budget

    def visit(mut self, node: Int) raises StoreError -> Bool:
        _charge(self.budget[], 1 + len(self.graph[].citing[node]))
        if node != self.root:
            self.dependent[][node] = True
        return True


def _check_replacement(sid: Identity, theorem: Identity, index: List[_ManifestDecl], graph: _EditGraph,
                       mut budget: Budget) raises StoreError:
    """A replaced proof does not rest on the statement it proves (Rule L1 as amended): its proof citations, in the
    version's section 7, name neither the theorem nor one of its dependents (Definition L-4), the declarations that
    cite it, by record or by proof, directly or through one another."""
    var x = graph.positions.get(theorem, -1)
    if x < 0 or index[x].kind != DECL_PROVEN:
        raise _refuse(String("supersede ", sid, ": this version declares its theorem with no new proof"))
    # Reach only this theorem's dependents; do not clear a full-size bitmap for
    # every replacement. Each reachable vertex is visited once, even in a cycle.
    var dependent = Dict[Int, Bool]()
    var cg = _CitingGraph(Pointer(to=graph))
    var visitor = _DependentVisitor(x, Pointer(to=graph), Pointer(to=dependent), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(cg, x, visitor, scratch)
    for c in index[x].proof_cites:
        _charge(budget, 1)
        if c == x:
            raise _refuse(String("supersede ", sid, ": the new proof cites the theorem it proves"))
        if c < len(index) and c in dependent:
            raise _refuse(String("supersede ", sid, ": the new proof cites declaration ", index[c].identity,
                                 ", which depends on the theorem"))


def _cited_identities(bytes: List[UInt8]) -> List[Identity]:
    """The identities in an ST1.4 declaration's reference table: what its record cites."""
    var n = Int(bytes[1]) | (Int(bytes[2]) << 8) | (Int(bytes[3]) << 16) | (Int(bytes[4]) << 24)
    var out = List[Identity](capacity=n)
    for r in range(n):
        var id = Identity(_Digest(fill=0))
        for j in range(32):
            id.bytes[j] = bytes[5 + 36 * r + j]
        out.append(id)
    return out^


struct _DeclIndexOrder[o: Origin[mut=False], p: Origin[mut=False]](_Precedes):
    var identities: Span[Identity, Self.o]
    var kept: Span[Int, Self.p]

    def __init__(out self, identities: Span[Identity, Self.o], kept: Span[Int, Self.p]):
        self.identities = identities
        self.kept = kept

    def precedes(self, a: Int, b: Int) -> Bool:
        return _identity_less(self.identities[self.kept[a]], self.identities[self.kept[b]])


def _decl_index(view: DagView, meta: _St9Meta, part_of: List[Int], position_of: List[Int],
                base: List[_ManifestDecl], profile: List[Identity],
                mut budget: Budget, proof: Dict[Identity, List[Identity]] = Dict[Identity, List[Identity]]()) raises StoreError -> List[_ManifestDecl]:
    """Build section 7 once in identity order from the latest record of each identity (I4b).

    Filter and sort source positions before allocating final names or citation
    vectors. Base citations use the original base's positions; output citations
    use the final unique declaration count, followed by the profile. The finite
    source and citation lists bound the walks; ordering charges G3's budget.
    """
    var ids = List[Identity](capacity=len(base) + len(meta.identities))
    for x in base:
        # Validate even superseded records: filtering must not hide malformed input.
        for p in x.cites:
            if p < 0 or p >= len(base):
                raise StoreError(StoreErrorKind.FORMAT, "a base declaration's citation is out of range")
        for p in x.proof_cites:
            if p < 0 or p >= len(base) + len(profile):
                raise StoreError(StoreErrorKind.FORMAT, "a base declaration's proof citation is out of range")
        ids.append(x.identity)
    ids.extend(meta.identities[:])
    var latest = Dict[Identity, Int]()
    for i in range(len(ids)):
        latest[ids[i]] = i
    var kept = List[Int]()
    for i in range(len(ids)):
        if latest.get(ids[i], -1) == i:
            kept.append(i)
    var order = _stable_order(_DeclIndexOrder(Span(ids), Span(kept)), len(kept), budget)
    var at = Dict[Identity, Int]()
    for k in range(len(order)):
        at[ids[kept[order[k]]]] = k
    var profile_at = Dict[Identity, Int]()
    for i in range(len(profile)):
        profile_at[profile[i]] = i
    var canonical = Dict[Int, String]()
    for k in range(len(meta.stmt_position)):
        if meta.stmt_kind[k] == PROVEN or meta.stmt_kind[k] == AXIOM:
            canonical[meta.stmt_position[k]] = _canonical_name(meta.stmt_sid[k])
    var out = List[_ManifestDecl](capacity=len(order))
    for k in range(len(order)):
        var source = kept[order[k]]
        var e: _ManifestDecl
        var cited = List[Identity]()
        if source < len(base):
            ref x = base[source]
            e = _ManifestDecl(x.identity, x.partition, x.position, x.kind, x.name.copy(), [])
            for p in x.cites:
                cited.append(base[p].identity)
            var proof_cited = List[Identity](capacity=len(x.proof_cites))
            for p in x.proof_cites:
                proof_cited.append(base[p].identity if p < len(base) else profile[p - len(base)])
            e.proof_cites = _st9_proof_positions(proof_cited, at, profile_at, len(order))
        else:
            var i = source - len(base)
            var d = DeclId(meta.own[i])
            try:
                var name = _dag_declaration_names(view, d, canonical.get(i))
                e = _ManifestDecl(meta.identities[i], part_of[i], position_of[i], view.decl_kind(d), name^, [])
            except error:
                raise _context(error, "")
            cited = _cited_identities(meta.decl_bytes[i])
            if meta.identities[i] in proof:
                try:
                    e.proof_cites = _st9_proof_positions(proof[meta.identities[i]], at, profile_at, len(order))
                except error:
                    raise _context(error, "")
        var positions = List[Int]()
        for c in cited:
            var p = at.get(c)
            if p and p.value() != k and p.value() not in positions:
                positions.append(p.value())
        sort(positions)
        e.cites = positions^
        out.append(e^)
    return out^


struct _BySuperseded[o: Origin[mut=False]](_Precedes):
    var entries: Span[_ManifestSuperseded, Self.o]

    def __init__(out self, ref[Self.o] entries: List[_ManifestSuperseded]):
        self.entries = Span(entries)

    def precedes(self, a: Int, b: Int) -> Bool:
        return _superseded_less(self.entries[a], self.entries[b])


struct _ByWithdrawn[o: Origin[mut=False]](_Precedes):
    var entries: Span[_ManifestWithdrawn, Self.o]

    def __init__(out self, ref[Self.o] entries: List[_ManifestWithdrawn]):
        self.entries = Span(entries)

    def precedes(self, a: Int, b: Int) -> Bool:
        var x = self.entries[a].declaration
        var y = self.entries[b].declaration
        return _identity_less(x.identity, y.identity) or (x.identity == y.identity and x.part < y.part)


def _superseded_less(a: _ManifestSuperseded, b: _ManifestSuperseded) -> Bool:
    if a.statement != b.statement:
        return _identity_less(a.statement, b.statement)
    if a.provider.identity != b.provider.identity:
        return _identity_less(a.provider.identity, b.provider.identity)
    if a.provider.part != b.provider.part:
        return a.provider.part < b.provider.part
    return a.partition < b.partition


def _st9_publish_library(path: String, written: _St9Written, mut budget: Budget) raises StoreError -> Identity:
    """Publish a written library as the version after its parent, which must be `CURRENT` (ST7.2); returns the new
    `CURRENT`. A first version has no parent; `CONFLICT` when `CURRENT` is not the parent."""
    return _publish(path, written.partitions, written.manifest, written.parent, budget).manifest


def _read_file(path: String) raises StoreError -> List[UInt8]:
    try:
        var data: List[UInt8]
        with open(path, "r") as f:
            data = f.read_bytes()
        return data^
    except e:
        raise StoreError(StoreErrorKind.IO, String("reading ", path, ": ", e))


struct _St9Library(Movable):
    """A loaded, rechecked library: the fresh bank, its writer, its core and the partition's declarations."""

    var bank: DagBank
    var writer: ArcPointer[DagWriter]
    """The bank's one writer, for work over the loaded library."""
    var core: _St9Core
    var decls: List[UInt32]
    var identities: List[Identity]
    """Each loaded declaration's identity, as `decls`."""
    var rows: UInt64
    """Rows the bank committed and verified."""
    var providers: Int
    var exports: Int

    def __init__(out self, var bank: DagBank, writer: ArcPointer[DagWriter], var core: _St9Core, var decls: List[UInt32],
                 var identities: List[Identity], rows: UInt64, providers: Int, exports: Int):
        self.bank = bank^
        self.writer = writer
        self.core = core^
        self.decls = decls^
        self.identities = identities^
        self.rows = rows
        self.providers = providers
        self.exports = exports

    def take_bank(deinit self) -> DagBank:
        """The loaded bank, the library consumed; its writer stays shared through `writer`."""
        return self.bank^

    def take_identities(deinit self) -> List[Identity]:
        """Consume a completed recheck's library, retaining its owned declaration identities."""
        return self.identities^


def _same(a: List[UInt8], b: List[UInt8]) -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if a[i] != b[i]:
            return False
    return True


trait _St9ProfileBuilder:
    """Builds a library's profile into a bank whose core prefix is committed, as the writer's bank was built."""

    def build(self, mut bank: DagBank, w: ArcPointer[DagWriter], mut budget: Budget) raises StoreError -> List[UInt32]:
        """Declare and publish the profile; return its declarations in commit order (none for no profile)."""
        ...


struct _NoProfile(_St9ProfileBuilder):
    """No profile: the core alone."""

    def __init__(out self):
        pass

    def build(self, mut bank: DagBank, w: ArcPointer[DagWriter], mut budget: Budget) raises StoreError -> List[UInt32]:
        return List[UInt32]()


struct _FoundationProfile(_St9ProfileBuilder):
    """A foundation profile (`_foundation_engine`): `PROFILE_CLASSICAL` or `PROFILE_ISABELLE`."""

    var profile: Int

    def __init__(out self, profile: Int):
        self.profile = profile

    def build(self, mut bank: DagBank, w: ArcPointer[DagWriter], mut budget: Budget) raises StoreError -> List[UInt32]:
        var first = Int(w[].view().count[T_DECL]())
        _ = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), self.profile, budget)
        var out = List[UInt32]()
        for d in range(first, Int(w[].view().count[T_DECL]())):
            out.append(UInt32(d))
        return out^


struct _LoadedEdits(Movable):
    # L1 uses different projections for provider filtering and proof-replacement coverage.
    var superseded: Set[Tuple[Identity, Reference, Int]]
    var withdrawn: Set[Identity]
    var replaced_proofs: Set[Tuple[Identity, Int]]

    def __init__(out self, m: _Manifest, mut budget: Budget) raises StoreError:
        self.superseded = Set[Tuple[Identity, Reference, Int]]()
        self.withdrawn = Set[Identity]()
        self.replaced_proofs = Set[Tuple[Identity, Int]]()
        for e in m.superseded:
            _charge(budget, 1)
            self.superseded.add((e.statement, e.provider, e.partition))
            self.replaced_proofs.add((e.provider.identity, e.partition))
        for e in m.withdrawn:
            _charge(budget, 1)
            self.withdrawn.add(e.declaration.identity)

    def drops(self, st: _ManifestStatement) -> Bool:
        return (st.provider.identity in self.withdrawn
                or (Bool(st.partition) and (st.identity, st.provider, st.partition.value()) in self.superseded))


def _st9_load_library(path: String, workers: Int, mut budget: Budget) raises StoreError -> _St9Library:
    """Load a library without a profile; see the profile builder's form."""
    return _st9_load_library(path, workers, _NoProfile(), budget)


def _section1_identities(content: List[UInt8]) raises StoreError -> List[Identity]:
    """Section 1's identities, in order."""
    var n = _read_u32(content, 0)
    if 4 + 32 * n != len(content):
        raise StoreError(StoreErrorKind.FORMAT, "section 1's count does not match its bytes", 0)
    var out = List[Identity](capacity=n)
    for i in range(n):
        var id = Identity(_Digest(fill=0))
        for j in range(32):
            id.bytes[j] = content[4 + 32 * i + j]
        out.append(id)
    return out^


def _stated_identities(content: List[UInt8]) raises StoreError -> List[Identity]:
    """Section 2's stated identities, in section-2 order."""
    var out = List[Identity]()
    var n = _read_u32(content, 0)
    var at = 4
    for _ in range(n):
        if at + 36 > len(content):
            raise StoreError(StoreErrorKind.FORMAT, "truncated section 2", at)
        var id = Identity(_Digest(fill=0))
        for j in range(32):
            id.bytes[j] = content[at + j]
        out.append(id)
        at += 36 + _read_u32(content, at + 32)
    return out^


def _st9_partitions_for(path: String, statements: List[Identity], mut budget: Budget,
                        version: Optional[Identity] = None) raises StoreError -> Int:
    """How many leading partitions a load needs for `statements`: one past the last partition that provides one.

    Partitions are prefix-chained (ST9.1), so the prefix up to that partition
    holds every declaration the statements' providers depend on.

    `version` names the version, as for `_st9_load_library`.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for a statement the library does not provide.
    """
    var found_version = _read_version(path, version, budget)
    ref m = found_version.manifest
    var need = 0
    for want in statements:
        var found = False
        for st in m.statements:
            if st.identity == want:
                found = True
                if st.partition:
                    need = max(need, st.partition.value() + 1)
        if not found:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library does not provide ", want))
    return need


def _st9_load_library[B: _St9ProfileBuilder](path: String, workers: Int, builder: B, mut budget: Budget,
                                             partitions: Int = -1, version: Optional[Identity] = None,
                                             spill: String = String(), hot_rows: UInt64 = 0,
                                             cache_mib: UInt64 = 64) raises StoreError -> _St9Library:
    """Load a proof-DAG library, or its first `partitions` partitions, into a fresh bank and recheck it (Algorithm L-5
    for format 2.2).

    The fresh bank gets the core prefix and `builder`'s profile first, as the
    writer's bank did, then `_st9_load_into` loads and rechecks the version.

    Args:
        path: The library directory.
        workers: Parallel check workers.
        builder: The profile the library was written over.
        budget: Charged.
        partitions: How many leading partitions to load; -1 for all (`_st9_partitions_for`).
        version: The version to load, by manifest hash: `CURRENT` or an ancestor of it; none for `CURRENT`.
        spill: A directory for the bank's private spill file, as `convert_dag --spill`; empty to keep every row in
            memory. With it, each partition is checked once loaded, and its verified rows are spilled.
        hot_rows: The rows of the last this many sequence numbers that stay resident when spilling.
        cache_mib: The spill file's read cache, in MiB.

    Returns:
        The loaded library.

    Raises:
        Error: As `_st9_load_into`.
    """
    var limits = DagLimits()
    limits.cache_bytes = cache_mib << 20
    var bank = DagBank(limits, String(spill, "/st9_load.spill") if spill else String())
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var profile_decls = builder.build(bank, w, budget)
    _st9_decide_theories(bank)
    core.add_profile(w[].view(), profile_decls, budget)
    var loading = _st9_load_into(path, bank, w, core, workers, budget, partitions=partitions, version=version,
                                 spill_hot=Optional(hot_rows) if spill else None)
    return loading^.into_library(bank^, w, core^)


struct _St9Loading(Movable):
    """What `_st9_load_into` loaded: the declarations and their identities, the rows verified, the providers and
    exports, the theory's segment and count, and the version's hash, name, partitions and statements."""

    var decls: List[UInt32]
    var identities: List[Identity]
    var verified: UInt64
    var providers: Int
    var exports: Int
    var segment: Optional[Tuple[UInt32, Int]]
    """The segment the declarations were loaded into and how many it holds; none when there are none."""
    var current: Identity
    var name: String
    var records: List[_ManifestPartition]
    var statements: List[_ManifestStatement]
    var row_ids: List[UInt32]
    """Each loaded row's bank id, by library number."""
    var row_tags: List[UInt8]
    """Each loaded row's tag, by library number."""

    def __init__(out self, var decls: List[UInt32], var identities: List[Identity], verified: UInt64, providers: Int,
                 exports: Int, segment: Optional[Tuple[UInt32, Int]], current: Identity, name: String,
                 var records: List[_ManifestPartition], var statements: List[_ManifestStatement],
                 var row_ids: List[UInt32], var row_tags: List[UInt8]):
        self.decls = decls^
        self.identities = identities^
        self.verified = verified
        self.providers = providers
        self.exports = exports
        self.segment = segment
        self.current = current
        self.name = name
        self.records = records^
        self.statements = statements^
        self.row_ids = row_ids^
        self.row_tags = row_tags^

    def into_library(deinit self, var bank: DagBank, writer: ArcPointer[DagWriter], var core: _St9Core) -> _St9Library:
        """Transfer the declaration arrays into the checked library; discard load-only metadata."""
        return _St9Library(bank^, writer, core^, self.decls^, self.identities^, self.verified,
                           self.providers, self.exports)


def _st9_load_into(path: String, mut bank: DagBank, w: ArcPointer[DagWriter], core: _St9Core, workers: Int,
                   mut budget: Budget, partitions: Int = -1, version: Optional[Identity] = None,
                   spill_hot: Optional[UInt64] = None, additions: Bool = False) raises StoreError -> _St9Loading:
    """Load a proof-DAG library's version, or its first `partitions` partitions, into `bank`, whose core prefix and
    profile `core` records, and recheck it (Algorithm L-5 for format 2.2).

    A manifest naming another profile is refused. The partitions are loaded
    in order: sub-partition k continues sub-partition k − 1's segment,
    imports the declarations before it, and its rows, numbered after the
    rows sub-partitions 0 to k − 1 stored, may reference those (ST9.1). Every row is then checked in
    parallel, and each partition's sections are recomputed from the loaded
    bank and compared. A whole library's manifest statements are compared
    too; a prefix's are not, since reuse counts cover the whole library.

    Args:
        path: The library directory.
        bank: The bank, holding the core prefix and the profile only.
        w: Its writer.
        core: Its core and profile.
        workers: Parallel check workers.
        budget: Charged.
        partitions: How many leading partitions to load; -1 for all (`_st9_partitions_for`).
        version: The version to load, by manifest hash: `CURRENT` or an ancestor of it; none for `CURRENT`.
        spill_hot: Out of core, when the bank spills: each partition is checked once loaded and its verified rows
            are spilled, the last this many sequence numbers staying resident; none to check every row at the end.
        additions: Load only the version's last detached chain (ST9.1, detached additions), over its parent version's
            statement layer, which `core` has imported (`_st9_import_all`) instead of the earlier partitions. The
            manifest statements and the declaration index are then not compared: they cover the whole library.

    Returns:
        What was loaded.

    Raises:
        Error: Store's `FORMAT` for a manifest, partition or recomputed section that differs, `DIGEST` for a file
            whose hash differs, `LIBRARY` for a refused or unverified row or another profile, `LIMIT` when spilling
            a loaded partition fails, `IO`; what the bank raises.
    """
    var imported = core.import_start >= 0
    def select(m: _Manifest, mut allowance: Budget) raises StoreError {imm partitions, imm additions, imm imported} -> Optional[List[Int]]:
        var count = len(m.partitions) if partitions < 0 else partitions
        if count > len(m.partitions) or count < 1:
            raise StoreError(StoreErrorKind.LIBRARY, "the library has fewer partitions than the load asks for")
        # With `additions`, the partitions before the last detached one are the imported base's.
        var first = 0
        if additions:
            first = -1
            for k in range(count):
                if m.partitions[k].detached:
                    first = k
            if first < 0:
                raise StoreError(StoreErrorKind.LIBRARY, "the version has no detached additions to load over an import")
            if not imported:
                raise StoreError(StoreErrorKind.LIBRARY, "detached additions load over an imported base: none is imported")
        var chosen = List[Int]()
        for k in range(first, count):
            chosen.append(k)
        return Optional(chosen^)
    var snapshot = ArcPointer(_open_selected_snapshot(path, budget, select, version, StoreErrorKind.FORMAT))
    ref m = snapshot[].manifest
    var first = snapshot[].positions.value()[0]
    var count = first + len(snapshot[].positions.value())
    var prefetch = _PartitionPrefetch(snapshot, first, count)
    var whole = count == len(m.partitions) and not additions
    var profile = core.profile()
    var same_profile = len(profile) == len(m.profile)
    for i in range(min(len(profile), len(m.profile))):
        same_profile = same_profile and profile[i] == m.profile[i]
    if not same_profile:
        raise StoreError(StoreErrorKind.LIBRARY, "the library was written over another profile")
    # Load each partition in order: its imports resolve among the core, the profile and the earlier partitions.
    var refs = core.refs.copy()
    var decls = List[UInt32]()
    var starts = List[Int]()
    var all_exports = List[List[_St9Export]]()
    var reuse_local = List[Dict[Int, Int]]()
    var segment = Optional[Tuple[SegId, Int]](None)
    var chain = _St9LoadChain()
    var cites = _St9Cites()
    var all_identities = List[Identity]()
    # From a detached sub-partition on (ST9.1, detached additions), rows form a new chain from 0 and section 1 lists
    # the declarations the rows name.
    var used = List[Bool]()
    var cited = List[Bool]()
    var prefix = core.prefix.copy()
    for _ in range(first):
        used.append(False)
        cited.append(True)
        starts.append(0)
        all_exports.append(List[_St9Export]())
        reuse_local.append(Dict[Int, Int]())
    for k in range(first, count):
        ref p = m.partitions[k]
        if p.name != m.partitions[0].name or p.sub != k:
            raise StoreError(StoreErrorKind.FORMAT, "a library's partitions are one theory's sub-partitions in order")
        if p.detached and k == 0:
            raise StoreError(StoreErrorKind.FORMAT, "a library's first sub-partition is not detached")
        if ((k == 0 or p.detached) and len(p.dependencies) != 0) or (
                k > 0 and not p.detached and (len(p.dependencies) != 1 or p.dependencies[0] != k - 1)):
            raise StoreError(StoreErrorKind.FORMAT, "a sub-partition depends on exactly the one before it, unless detached")
        if p.detached:
            # The additions' declarations open a new segment over the base's theory (`close_segment`).
            if segment:
                prefix = _join(prefix, segment.value()[0].index, UInt32(segment.value()[1]))
            chain = _St9LoadChain()
            cites.new_chain()
            segment = None
        used.append(p.detached or (k > 0 and used[k - 1]))
        var file = prefetch.read(budget)
        var sections = _st9_read_partition(file, budget)
        var imports = _read_u32(sections.contents[0], 0) if used[k] else len(core.decls) + len(decls)
        # Its rows are numbered after the earlier sub-partitions' and may reference them (ST9.1).
        var rows = _st9_decode_partition(sections.directory, sections.blocks, Optional(_digest(p.root)),
                                         chain.tags, imports, p.declarations, budget, workers=workers)
        if rows.count() != p.rows:
            raise StoreError(StoreErrorKind.FORMAT, "a partition's row count differs from the manifest's")
        var exports = _st9_decode_exports_after(sections.contents[9], rows, Span(chain.tags), p.declarations, budget)
        reuse_local.append(_reuse(rows))
        # The proof citations of its exports (ST9.1), compared with section 7's below.
        var export_rows = List[Tuple[Int, Int]]()
        for e in exports:
            export_rows.append((e.declaration, e.proof))
        cites.add(rows, _stated_identities(sections.contents[1]), _section1_identities(sections.contents[0]), export_rows)
        if used[k]:
            var named = List[Bool](length=imports, fill=False)
            for r in range(rows.base, rows.end()):
                if rows.tag(r) == _T_REF and Int(rows.op(r, 0)) < imports:
                    named[Int(rows.op(r, 0))] = True
            var all_named = True
            for present in named:
                all_named = all_named and present
            cited.append(all_named)
        else:
            cited.append(True)
        var loaded = _st9_load_frames(rows, sections.contents[0], sections.contents[1], exports, refs, core.base.copy(),
                                      bank, w[], chain, budget, prefix=Optional(prefix.copy()), continuing=segment)
        _ = w[].publish()
        var stated = _stated_identities(sections.contents[1])
        starts.append(len(decls))
        for i in range(len(loaded.decls)):
            refs[stated[i]] = loaded.decls[i]
            decls.append(loaded.decls[i])
            all_identities.append(stated[i])
        if len(decls) > 0:
            var row = w[].view().decl(DeclId(decls[len(decls) - 1]))
            segment = Optional((row.segment, Int(row.position)))
        all_exports.append(exports^)
        if spill_hot:
            # Out of core: check the partition's rows now, so that the verified ones can be spilled (TD1.11).
            _ = _st9_check_loaded(bank, workers)
            try:
                _ = w[].spill(spill_hot.value())
            except e:
                raise StoreError(StoreErrorKind.LIMIT, String("spilling a loaded partition: ", e))
    starts.append(len(decls))
    _check_proof_cites(m, cites, all_identities)
    # Decide the theories and check every row (those not checked partition by partition).
    var verified = _st9_check_loaded(bank, workers)
    # Recompute what each partition and the manifest state about the declarations.
    var engine = Constructor(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var replaced = List[Identity]()
    for e in m.superseded:
        replaced.append(e.provider.identity)
    var meta = _st9_meta(w, engine, core, decls, False, budget, superseded=replaced)
    var view = bank.check_view()
    _check_alias_variables(m, view, engine, core, meta, budget)
    var core_sorted = _sorted_identities(core.identities, budget)
    var core_key = Dict[Identity, Int]()
    for j in range(len(core_sorted)):
        core_key[core_sorted[j]] = -(j + 1)
    var own_at = Dict[Identity, Int]()
    for i in range(len(meta.identities)):
        own_at[meta.identities[i]] = i
    var reuse = Dict[Int, Int]()
    var part_of = List[Int]()
    prefetch = _PartitionPrefetch(snapshot, first, count)
    var imports = _St9Imports(view, core, budget, ordered=not used[first])
    for k in range(first, count):
        ref p = m.partitions[k]
        var file = prefetch.read(budget)
        var sections = _st9_read_partition(file, budget, metadata_only=True)
        ref contents = sections.contents
        var part = _St9MetaView(meta, starts[k], starts[k + 1])
        if len(part.own()) != p.declarations or len(part.stmt_sid()) != p.providers or len(part.proven()) != p.proofs or p.records != 0:
            raise StoreError(StoreErrorKind.FORMAT, "the manifest's counts differ from the partition's")
        imports.advance(view, core, meta, starts[k], budget, ordered=not used[k])
        var used_sorted = List[Identity]()
        if used[k]:
            # Exactly the declarations its `REF` rows name; that they are earlier ones, strictly increasing, the
            # rows' load checked.
            used_sorted = _section1_identities(contents[0])
            if not cited[k]:
                raise StoreError(StoreErrorKind.FORMAT, "section 1 lists a declaration no REF row names")
        else:
            if not _same(_st9_put_imports(imports.sorted), contents[0]):
                raise StoreError(StoreErrorKind.FORMAT, "section 1 is not the declarations before the partition")
        ref sorted = used_sorted if used[k] else imports.sorted
        if not _same_declarations(part, contents[1]):
            raise StoreError(StoreErrorKind.FORMAT, "section 2 is not the loaded declarations' bytes")
        if not _same(_section3(p.name, part), contents[2]):
            raise StoreError(StoreErrorKind.FORMAT, "section 3 is not the partition's theory")
        _check_section4(part, contents[3])
        if not _same(_section6(imports.kinds, sorted, part), contents[5]):
            raise StoreError(StoreErrorKind.FORMAT, "section 6 is not the declarations' support")
        if not _same(_section7(part), contents[6]):
            raise StoreError(StoreErrorKind.FORMAT, "section 7 lists other statements than the declarations provide")
        if not _same(_section9(view, part), contents[8]):
            raise StoreError(StoreErrorKind.FORMAT, "section 9 is not the theorems' closed-form entries")
        var order = _export_order(part, budget)
        ref exports = all_exports[k]
        if len(order) != len(exports):
            raise StoreError(StoreErrorKind.FORMAT, "the export table does not list each theorem once")
        for i in range(len(order)):
            var sid = _sid_of(part, order[i])
            if exports[i].name != _canonical_name(sid) or exports[i].declaration != order[i] or not _same_digest(exports[i].statement, sid):
                raise StoreError(StoreErrorKind.FORMAT, "an export's name, declaration or statement is not its theorem's")
        var local: Dict[Int, Int]
        try:
            local = _library_reuse(reuse_local[k], sorted, starts[k], own_at, core_key)
        except e:
            raise StoreError(StoreErrorKind.FORMAT, String("a partition's reuse counts: ", e))
        for item in local.items():
            reuse[item.key] = reuse.get(item.key, 0) + item.value
        for _ in range(starts[k], starts[k + 1]):
            part_of.append(k)
    if whole:
        var computed = _statements(meta, reuse, part_of, _profile_statements(w, engine, core, reuse, budget), budget)
        # A later version's edits (Rule L1): a superseded statement's earlier provider and a withdrawn one are not
        # listed.
        var edits = _LoadedEdits(m, budget)
        var statements = List[_ManifestStatement]()
        for st in computed:
            _charge(budget, 1)
            if not edits.drops(st):
                statements.append(st.copy())
        if len(statements) != len(m.statements):
            raise StoreError(StoreErrorKind.FORMAT, "the manifest lists other providers than the partitions declare")
        for i in range(len(statements)):
            ref a = statements[i]
            ref b = m.statements[i]
            var same_partition = (Bool(a.partition) == Bool(b.partition)
                                  and (not a.partition or a.partition.value() == b.partition.value()))
            if (a.identity != b.identity or a.kind != b.kind or not same_partition or a.provider != b.provider
                    or a.reuse != b.reuse):
                raise StoreError(StoreErrorKind.FORMAT, "a manifest statement is not the partition's provider")
        # Section 7 is the loaded declarations' index: their partitions, positions, kinds, names and citations.
        var position_of = List[Int]()
        for i in range(len(part_of)):
            position_of.append(i - starts[part_of[i]])
        var index = _decl_index(view, meta, part_of, position_of, List[_ManifestDecl](), m.profile, budget)
        if len(index) != len(m.decls):
            raise StoreError(StoreErrorKind.FORMAT, "section 7 lists other declarations than the partitions declare")
        for i in range(len(index)):
            ref a = index[i]
            ref b = m.decls[i]
            if (a.identity != b.identity or a.partition != b.partition or a.position != b.position
                    or a.kind != b.kind or not _same(a.name, b.name) or len(a.cites) != len(b.cites)):
                raise StoreError(StoreErrorKind.FORMAT, "a section-7 entry is not its declaration's")
            for j in range(len(a.cites)):
                if a.cites[j] != b.cites[j]:
                    raise StoreError(StoreErrorKind.FORMAT, "a section-7 entry's citations are not its record's")
        # A theorem declared again (I4b): section 8 records each earlier declaration's partition as a replaced proof.
        var last = Dict[Identity, Int]()
        for i in range(len(meta.identities)):
            last[meta.identities[i]] = i
        for i in range(len(meta.identities)):
            if last.get(meta.identities[i], i) != i:
                _charge(budget, 1)
                var recorded = (meta.identities[i], part_of[i]) in edits.replaced_proofs
                if not recorded:
                    raise StoreError(StoreErrorKind.FORMAT, String("declaration ", meta.identities[i],
                                     " is declared again, but section 8 records no replaced proof at partition ",
                                     part_of[i]))
    var segment_out = Optional[Tuple[UInt32, Int]](None)
    if segment:
        segment_out = Optional((segment.value()[0].index, segment.value()[1]))
    var identities = List[Identity]()
    for i in range(len(decls)):
        identities.append(meta.identities[i])
    var row_ids = List[UInt32]()
    var row_tags = List[UInt8]()
    swap(row_ids, chain.ids)
    swap(row_tags, chain.tags)
    return _St9Loading(decls^, identities^, verified, len(meta.stmt_sid), len(meta.proven), segment_out,
                       snapshot[].manifest_hash, m.partitions[0].name, m.partitions.copy(), m.statements.copy(),
                       row_ids^, row_tags^)


def _same_sort(view: DagView, a: UInt32, b: UInt32) raises StoreError -> Bool:
    # Two type variables' sorts: their class atoms (a type variable node's children, structurally normalized).
    var x = view.node(NodeId(a))
    var y = view.node(NodeId(b))
    if x.arity != y.arity:
        return False
    for i in range(Int(x.arity)):
        if view.child(NodeId(a), i) != view.child(NodeId(b), i):
            return False
    return True


def _check_alias_variables(m: _Manifest, view: DagView, mut engine: Constructor, core: _St9Core, meta: _St9Meta,
                           mut budget: Budget) raises StoreError:
    """Each alias whose statement's provider the load declares (the library's or the profile's) names the statement's
    type variables as Definition L-3 requires: one nonempty name each, in key order, and no name for two variables
    of one sort; refused (`FORMAT`) otherwise, naming the alias."""
    var decl_of = Dict[Identity, UInt32]()
    for i in range(len(core.decls)):
        decl_of[core.identities[i]] = core.decls[i]
    for i in range(len(meta.own)):
        decl_of[meta.identities[i]] = meta.own[i]
    for a in m.names:
        ref st = m.statements[a.statement]
        var d = decl_of.get(st.provider.identity)
        if not d:
            continue
        var nodes = List[UInt32]()
        var keyed = False
        try:
            var kind = view.decl_kind(DeclId(d.value()))
            if st.provider.part == 0 and kind == DECL_PROVEN:
                var count = Int(view.decl_operand(DeclId(d.value()), 2))
                if count <= _PERMUTED:
                    keyed = True
                    for j in range(count):
                        nodes.append(view.decl_operand(DeclId(d.value()), 3 + j))
        except e:
            raise StoreError(StoreErrorKind.FORMAT, String("alias ", a.name, ": its statement's type variables: ", e))
        if not keyed:
            try:
                nodes = engine.statement_type_variables(d.value(), budget, part=st.provider.part)
            except e:
                raise StoreError(StoreErrorKind.FORMAT, String("alias ", a.name, ": its statement's type variables: ", e))
        var fits = len(nodes) == len(a.type_variables)
        for j in range(len(a.type_variables)):
            fits = fits and a.type_variables[j].byte_length() > 0
        if fits:
            try:
                for j in range(len(nodes)):
                    for k in range(j + 1, len(nodes)):
                        if a.type_variables[j] == a.type_variables[k] and _same_sort(view, nodes[j], nodes[k]):
                            fits = False
            except e:
                raise StoreError(StoreErrorKind.FORMAT, String("alias ", a.name, ": ", e))
        if not fits:
            raise StoreError(StoreErrorKind.FORMAT, String("alias ", a.name, "'s type-variable names do not fit its ",
                             "statement (Definition L-3): ", len(a.type_variables), " for ", len(nodes)))


def _check_proof_cites(m: _Manifest, cites: _St9Cites, loaded: List[Identity]) raises StoreError:
    """Section 7's proof citations of the loaded declarations are what their proofs' rows cite (ST9.1): refused
    (`FORMAT`) at the first entry, in section 7 order, that differs. A declaration with no export lists none."""
    var mine = Dict[Identity, Bool]()
    for id in loaded:
        mine[id] = True
    var at = Dict[Identity, Int]()
    for i in range(len(m.decls)):
        at[m.decls[i].identity] = i
    var profile_at = Dict[Identity, Int]()
    for i in range(len(m.profile)):
        profile_at[m.profile[i]] = i
    for i in range(len(m.decls)):
        ref d = m.decls[i]
        if d.identity not in mine:
            continue
        var computed = _st9_proof_positions(cites.cites(d.identity), at, profile_at, len(m.decls))
        var same = len(computed) == len(d.proof_cites)
        if same:
            for j in range(len(computed)):
                same = same and computed[j] == d.proof_cites[j]
        if not same:
            raise StoreError(StoreErrorKind.FORMAT, String("section 7's proof citations of declaration ", d.identity,
                             " are not what its proof cites"))


def _st9_check_loaded(mut bank: DagBank, workers: Int) raises StoreError -> UInt64:
    """Decide the theories of the bank's committed rows the theory pass has not, check every row above the watermark
    in parallel, and require all verified; returns the watermark.

    Raises:
        Error: Store's `LIBRARY` for a row the theory pass or a check refuses, or one left unverified.
    """
    var view = bank.check_view()
    if view.theory_mark() < view.top():
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
        if tv.stop:
            raise _refuse(String("the theory pass refused a loaded row: ", tv.stop.value()))
        _ = bank.submit(tv^.take())
    var report = _check_all(bank, workers)
    if len(report.refused) > 0 or report.watermark != bank.committed():
        raise _refuse(String("a loaded row is refused or unverified: ", len(report.refused), " refused"))
    return report.watermark


def _st9_load_statements[B: _St9ProfileBuilder](path: String, statements: List[Identity], workers: Int, builder: B,
                                                mut budget: Budget, version: Optional[Identity] = None,
                                                spill: String = String(), hot_rows: UInt64 = 0,
                                                cache_mib: UInt64 = 64) raises StoreError -> _St9Library:
    """Load what a set of statements needs from a library: the prefix of partitions up to the last one that provides
    one of them (ST9.1), rechecked as `_st9_load_library` rechecks it.

    Args:
        path: The library directory.
        statements: Statement identities the library provides.
        workers: Parallel check workers.
        builder: The profile the library was written over.
        budget: Charged.
        version: The version, as for `_st9_load_library`.
        spill: A spill directory, out of core, as for `_st9_load_library`; empty to keep every row in memory.
        hot_rows: The resident hot window when spilling.
        cache_mib: The spill file's read cache, in MiB.

    Returns:
        The loaded prefix; every statement's provider is among its declarations.

    Raises:
        Error: `MISSING_DEPENDENCY` for a statement the library does not provide; what `_st9_load_library` raises.
    """
    var need = _st9_partitions_for(path, statements, budget, version=version)
    return _st9_load_library(path, workers, builder, budget, partitions=max(need, 1), version=version, spill=spill,
                             hot_rows=hot_rows, cache_mib=cache_mib)


def _st9_library_dependents(path: String, statements: List[Identity], mut budget: Budget,
                            version: Optional[Identity] = None) raises StoreError -> List[List[Int]]:
    """Which sub-partitions' proofs cite each statement's provider (Rule L1, as amended: a statement may be withdrawn
    only while nothing depends on it).

    Reads the manifest and decodes each partition's rows in order without
    loading them into a bank: a `PROOF` row whose `D` operand names the
    provider, by its `DECL` row or through a `REF` row, cites it (`_reuse`).

    Args:
        path: The library directory.
        statements: Statement identities the library provides.
        budget: Charged.
        version: The version, as for `_st9_load_library`.

    Returns:
        For each statement, the citing sub-partitions in order; empty when none cites it.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for a statement the library does not provide; `FORMAT`, `DIGEST`, `IO` as
            the loader.
    """
    var found_version = _read_version(path, version, budget)
    ref m = found_version.manifest
    var wanted = Dict[Identity, List[Int]]()  # provider identity → the statements it provides
    for i in range(len(statements)):
        var provider = Optional[Identity](None)
        for st in m.statements:
            if st.identity == statements[i]:
                provider = Optional(st.provider.identity)
        if not provider:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library does not provide ", statements[i]))
        var at = wanted.get(provider.value())
        var list = at.value().copy() if at else List[Int]()
        list.append(i)
        wanted[provider.value()] = list^
    var out = List[List[Int]](length=len(statements), fill=List[Int]())
    var tags = List[UInt8]()
    for k in range(len(m.partitions)):
        ref p = m.partitions[k]
        if p.detached:
            tags.clear()
        var file = _read_file(String(path, "/parts/", p.file, ".jlp"))
        if _file_hash(file) != p.file:
            raise StoreError(StoreErrorKind.DIGEST, "a partition's file hash differs from the manifest's")
        var sections = _st9_read_partition(file, budget)
        var section1 = _section1_identities(sections.contents[0])
        var imports = len(section1)
        var rows = _st9_decode_after(sections.directory, sections.blocks, Optional(_digest(p.root)),
                                     Span(tags), imports, p.declarations, budget)
        var stated = _stated_identities(sections.contents[1])
        for item in _reuse(rows).items():
            var id = stated[item.key] if item.key >= 0 else section1[-item.key - 1]
            var hit = wanted.get(id)
            if hit:
                for i in hit.value():
                    if len(out[i]) == 0 or out[i][len(out[i]) - 1] != k:
                        out[i].append(k)
        for r in range(rows.base, rows.end()):
            tags.append(rows.tag(r))
    return out^


def _st9_adopt(mut engine: Constructor, decls: List[UInt32], mut budget: Budget,
               superseded: List[UInt32] = List[UInt32]()) raises StoreError:
    """Make a loaded library's declarations the engine's own, for a later version's articles.

    Each declaration is adopted as `Constructor.adopt_declaration` adopts
    it: its names resolve to its heads, it provides for Rule L1 what it
    provides when the engine declares it, and a canonical one enters its
    signature theory.

    Args:
        engine: The construction engine, resumed after the declarations (`Constructor.resume`).
        decls: The loaded declarations, in commit order.
        budget: Charged.
        superseded: Declarations whose statements the new version supersedes (Rule L1, as amended): named, but not
            providers, so the version's own proof of the statement is declared rather than left out.
    """
    var skip = Set[UInt32]()
    for d in superseded:
        skip.add(d)
    for d in decls:
        engine.adopt_declaration(d, budget, provider=d not in skip)
