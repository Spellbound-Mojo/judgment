"""Disk/snapshot reconstruction parity and preservation of late declaration refusals."""
from std.memory import Pointer
from std.testing import TestSuite, assert_equal, assert_true
from termbank import Budget
from termbank.dag import CtxId, DECL_CONSTANT, DECL_PROVEN, DagBank, DeclId, NONE, NodeId, TheoryId
from judgment_store import Identity, StoreErrorKind
from judgment_store._check_dag import _check_all
from judgment_store._st9_codec import _St9Export, _st9_decode, _st9_decode_exports
from judgment_store._st9_input import _St9Declaration, _St9SectionInput, _St9SnapshotInput, _declaration_starts, _section_declaration
from judgment_store._st9_loader import _St9LoadChain, _st9_load, _st9_load_input, _st9_put_decls, _st9_put_imports
from judgment_store._st9_partition import _st9_read_partition
from judgment_store._st9_rows import _St9Rows, _T_DECL
from store.support.st9_bank import Core, Library, name, node, publish, sorted_identities, theory_pass


def _fixture() raises -> Library:
    # Own c : Prop, followed by a theorem c = c: its statement and proof both cite the earlier own declaration.
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var b = Budget(UInt64.MAX)
    var root = TheoryId(core.root)
    var segment = w.new_segment(root)
    var c = w.declare(DECL_CONSTANT, segment, root, Span([name(w, "parity.c"), core.prop.index, UInt32(0)]))
    var head = w.register_head(String("const:parity.c").as_bytes(), 0, True, 0, 0, False, 0, c, b, kind=6)
    var term = node(w, head, List[NodeId]())
    var vector = core.base()
    vector.append(segment.index)
    vector.append(1)
    var after = w.intern_theory(Span(vector), 0, TheoryId(NONE), b)
    var sorts = w.intern_dset(Span(List[UInt64]()), b)
    var frame = w.intern_context(CtxId(core.frame), after, sorts)
    var hyps = w.intern_hset(Span(List[NodeId]()), b)
    var eq = node(w, core.eq_h, [core.prop, term, term])
    var proof = w.intern_proof(0, Span([term.index]), eq, hyps, sorts, frame, after, after, b)
    var theorem = w.declare(DECL_PROVEN, segment, after,
                            Span([name(w, "parity.refl"), eq.index, UInt32(0), proof.index]))
    _ = w.publish()
    theory_pass(bank, core.root)
    assert_equal(_check_all(bank, 2).watermark, bank.committed(), "the source proof checks")
    return publish(bank, core, [c.index, theorem.index], [proof.index], ["parity.refl"])


def test_disk_and_snapshot_parity() raises:
    var library = _fixture()
    var b = Budget(UInt64.MAX)
    var sections = _st9_read_partition(library.file, b)
    var disk_bank = DagBank()
    var disk_writer = disk_bank.writer()
    var disk_core = Core(disk_bank, disk_writer)
    var rows = _st9_decode(sections.directory, sections.blocks, library.root.copy(), len(disk_core.decls), 2, b)
    var exports = _st9_decode_exports(sections.contents[9], rows, 2, b)
    var disk_budget = Budget(UInt64.MAX)
    var disk = _st9_load(rows, sections.contents[0], sections.contents[1], exports, disk_core.refs,
                         disk_core.base(), disk_bank, disk_writer, disk_budget)

    var memory_bank = DagBank()
    var memory_writer = memory_bank.writer()
    var memory_core = Core(memory_bank, memory_writer)
    var records = List[_St9Declaration]()
    for bytes in library.decl_bytes:
        records.append(_St9Declaration(bytes.copy()))
    var input = _St9SnapshotInput(sorted_identities(memory_core.identities), records)
    var encoded = _St9SectionInput(sections.contents[0], sections.contents[1])
    assert_equal(input.imports, encoded.imports)
    for i in range(len(records)):
        assert_true(input.declaration_identity(i) == encoded.declaration_identity(i), "canonical identities agree")
        assert_equal(Int(Pointer(to=input.records[i].bytes[0])), Int(Pointer(to=records[i].bytes[0])),
                     "the snapshot adapter borrows each record's original allocation")
    var chain = _St9LoadChain()
    var memory_budget = Budget(UInt64.MAX)
    var memory = _st9_load_input(rows, input, exports, memory_core.refs, memory_core.base(),
                                 memory_bank, memory_writer, chain, memory_budget)
    assert_equal(memory.ids, disk.ids)
    assert_equal(memory.seqs, disk.seqs)
    assert_equal(memory.decls, disk.decls)
    assert_equal(memory.proofs, disk.proofs)
    assert_equal(memory.names, disk.names)
    assert_equal(memory_budget.remaining, disk_budget.remaining, "same reconstruction work")
    theory_pass(disk_bank, disk_core.root)
    theory_pass(memory_bank, memory_core.root)
    assert_equal(_check_all(disk_bank, 2).watermark, disk_bank.committed(), "disk rows check")
    assert_equal(_check_all(memory_bank, 2).watermark, memory_bank.committed(), "snapshot rows check")
    var disk_again = publish(disk_bank, disk_core, disk.decls, disk.proofs, disk.names)
    var memory_again = publish(memory_bank, memory_core, memory.decls, memory.proofs, memory.names)
    assert_equal(memory_again.decl_bytes, library.decl_bytes, "reconstruction preserves canonical declaration bytes")
    assert_equal(disk_again.decl_bytes, memory_again.decl_bytes)
    assert_equal(disk_again.file, memory_again.file, "the entire partition is byte-identical")


def test_partition_overlay_and_late_failure() raises:
    var library = _fixture()
    var b = Budget(UInt64.MAX)
    var sections = _st9_read_partition(library.file, b)
    for fail in [False, True]:
        var bank = DagBank()
        var w = bank.writer()
        var core = Core(bank, w)
        var rows = _st9_decode(sections.directory, sections.blocks, library.root.copy(), len(core.decls), 2, b)
        var exports = _st9_decode_exports(sections.contents[9], rows, 2, b)
        var records = List[_St9Declaration]()
        records.append(_St9Declaration(library.decl_bytes[0].copy()))
        var second = library.decl_bytes[1].copy()
        if fail:
            second.append(0)  # Hash-valid record, refused after the first declaration was rebuilt.
        records.append(_St9Declaration(second^))
        var first = records[0].id
        core.refs[first] = NONE  # A same-identity base entry must be shadowed by the rebuilt constant.
        var size = len(core.refs)
        var input = _St9SnapshotInput(sorted_identities(core.identities), records)
        var chain = _St9LoadChain()
        var failed = False
        try:
            _ = _st9_load_input(rows, input, exports, core.refs, core.base(), bank, w, chain, b)
        except e:
            if not fail:
                raise e
            assert_equal(e.kind, StoreErrorKind.FORMAT)
            failed = True
        assert_equal(failed, fail)
        if not fail:
            theory_pass(bank, core.root)
            assert_equal(_check_all(bank, 2).watermark, bank.committed())
        assert_equal(len(core.refs), size, "success and late failure both leave borrowed refs unchanged")
        assert_equal(core.refs[first], NONE, "partition-local replacement never mutates the prior mapping")


def _type() -> List[UInt8]:
    # Independent ST1.4 vector: nullary type K, with no references or nodes.
    return [32, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 75, 0, 0, 0, 0]


def _load_one(bytes: List[UInt8], memory: Bool, allowance: UInt64,
              expected: Optional[StoreErrorKind] = None) raises -> UInt64:
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var rows = _St9Rows()
    rows.add(_T_DECL, Span([UInt64(0)]))
    var chain = _St9LoadChain()
    var budget = Budget(allowance)
    var records = List[_St9Declaration]()
    records.append(_St9Declaration(bytes.copy()))
    var memory_input = _St9SnapshotInput(List[Identity](), records)
    var imports = _st9_put_imports(List[Identity]())
    var declarations = _st9_put_decls([bytes.copy()])
    var disk_input = _St9SectionInput(imports, declarations)
    var failure = Optional[StoreErrorKind]()
    try:
        if memory:
            _ = _st9_load_input(rows, memory_input, List[_St9Export](), core.refs, core.base(), bank, w, chain, budget)
        else:
            _ = _st9_load_input(rows, disk_input, List[_St9Export](), core.refs, core.base(), bank, w, chain, budget)
    except error:
        failure = error.kind
    assert_equal(Bool(failure), Bool(expected), "both adapters agree on acceptance")
    if expected:
        assert_true(failure.value() == expected.value(), String("expected ", expected.value(), ", got ", failure.value()))
        assert_equal(len(chain.tags), 0, "a failed declaration publishes no successful chain metadata")
    else:
        assert_equal(len(chain.tags), 1)
    return allowance - budget.remaining


def test_late_refusals() raises:
    var bytes = _type()
    var work = _load_one(bytes, False, UInt64.MAX)
    assert_equal(_load_one(bytes, True, UInt64.MAX), work)
    for memory in [False, True]:
        _ = _load_one(bytes, memory, work - 1, StoreErrorKind.LIMIT)
        var bad = bytes.copy()
        bad.append(0)
        _ = _load_one(bad, memory, UInt64.MAX, StoreErrorKind.FORMAT)
        # A valid reference envelope names an unknown all-zero identity; canonical hashing succeeds.
        var missing: List[UInt8] = [32, 1, 0, 0, 0]
        missing.resize(41, 0)  # identity and part zero
        missing.extend(bytes[5:])
        _ = _load_one(missing, memory, UInt64.MAX, StoreErrorKind.MISSING_DEPENDENCY)


def test_empty_inputs() raises:
    var records = List[_St9Declaration]()
    var memory = _St9SnapshotInput(List[Identity](), records)
    assert_equal(len(memory.imports), 0)
    assert_equal(memory.declaration_count(), 0)
    var imports = _st9_put_imports(List[Identity]())
    var declarations = _st9_put_decls(List[List[UInt8]]())
    var disk = _St9SectionInput(imports, declarations)
    for in_memory in [False, True]:
        var bank = DagBank()
        var w = bank.writer()
        var core = Core(bank, w)
        var chain = _St9LoadChain()
        var b = Budget(UInt64.MAX)
        if in_memory:
            _ = _st9_load_input(_St9Rows(), memory, List[_St9Export](), core.refs, core.base(), bank, w, chain, b)
        else:
            _ = _st9_load_input(_St9Rows(), disk, List[_St9Export](), core.refs, core.base(), bank, w, chain, b)
        assert_equal(chain.base(), 0)


def test_section_envelope_and_selective_hashing() raises:
    var section = _st9_put_decls([_type(), _type()])
    # Corrupt only the second record's stated identity. The envelope and first record remain usable.
    var starts = _declaration_starts(section)
    section[starts[1]] ^= 1
    assert_equal(len(_declaration_starts(section)), 2)
    var selected = _section_declaration(section, starts, 0)
    assert_equal(len(selected.bytes), len(_type()))
    assert_equal(Int(Pointer(to=selected.bytes[0])), Int(Pointer(to=section[starts[0] + 36])))
    for position in [-1, 1, 2]:
        var refused = False
        try:
            _ = _section_declaration(section, starts, position)
        except e:
            assert_equal(e.kind, StoreErrorKind.IDENTITY if position == 1 else StoreErrorKind.FORMAT)
            refused = True
        assert_true(refused)
    for variant in range(4):
        var malformed = _st9_put_decls([_type()])
        if variant == 0:
            malformed.resize(3, 0)
        elif variant == 1:
            malformed.resize(39, 0)
        elif variant == 2:
            malformed[36] = 255  # length exceeds the remaining content
        else:
            malformed.append(0)
        var refused = False
        try:
            _ = _declaration_starts(malformed)
        except e:
            assert_equal(e.kind, StoreErrorKind.FORMAT)
            refused = True
        assert_true(refused)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
