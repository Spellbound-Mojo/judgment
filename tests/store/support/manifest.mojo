"""Independent checks of a current library's manifest against its partition records."""
from std.collections import Dict
from termbank import Budget
from judgment_store.errors import StoreError, StoreErrorKind
from judgment_store._identity_types import Identity, _identity_less, identity
from judgment_store._library_files import _file_hash
from judgment_store._manifest import _Manifest, _ManifestDecl
from judgment_store._order import _ByIdentity, _stable_order
from judgment_store._st9_import import _st1_4_outline, _u32
from judgment_store._st9_library import _read_file as _read_bytes
from judgment_store._st9_partition import _st9_read_partition


def declaration_index(path: String, m: _Manifest, mut budget: Budget) raises StoreError -> List[_ManifestDecl]:
    """A version's declaration index (ST7.3 section 7), computed independently from its partitions' section 2; tests use it to check the stored section 7.

    It reads every partition, checks its hash against the manifest and each
    declaration's bytes against its stated identity, and outlines each
    record (`_st1_4_outline`). A citation of an identity outside the
    library (the core or the profile) is not listed, and a declaration in
    several partitions, a theorem whose proof a version replaced, is listed
    at the last. The result is what a writer must put in section 7, so it
    checks one independently.

    Raises:
        StoreError: `DIGEST`, `IDENTITY` or `FORMAT` for bytes that break the hash chain or the grammar; `IO`.
    """
    var out = List[_ManifestDecl]()
    var cited = List[List[Identity]]()
    for k in range(len(m.partitions)):
        ref record = m.partitions[k]
        var file = _read_bytes(String(path, "/parts/", record.file, ".jlp"))
        if _file_hash(file) != record.file:
            raise StoreError(StoreErrorKind.DIGEST, "a partition's file hash differs from the manifest's")
        var read = _st9_read_partition(file, budget)
        ref s2 = read.contents[1]
        var count = _u32(s2, 0)
        if count != record.declarations:
            raise StoreError(StoreErrorKind.FORMAT, "a partition's section 2 differs from its declaration count")
        var at = 4
        for position in range(count):
            var length = _u32(s2, at + 32)
            if length > len(s2) - at - 36:
                raise StoreError(StoreErrorKind.FORMAT, "a declaration's length exceeds section 2", at + 32)
            var bytes = s2[at + 36:at + 36 + length]
            var id = identity(bytes)
            for j in range(32):
                if s2[at + j] != id.bytes[j]:
                    raise StoreError(StoreErrorKind.IDENTITY, "a declaration's stated identity differs from its bytes")
            var refs = List[Identity]()
            var name = List[UInt8]()
            var kind = _st1_4_outline(bytes, refs, name)
            out.append(_ManifestDecl(id, k, position, kind, name^, List[Int]()))
            cited.append(refs^)
            at += 36 + length
    # A theorem declared again with a new proof (I4b) is listed once, at its latest declaration (section 8 records
    # the earlier ones). Sort by identity, then turn citations into positions.
    var latest = Dict[Identity, Int]()
    for i in range(len(out)):
        latest[out[i].identity] = i
    var order = List[Int]()
    for i in range(len(out)):
        if latest.get(out[i].identity, -1) == i:
            order.append(i)
    var kept = List[Identity](capacity=len(order))
    for i in order:
        kept.append(out[i].identity)
    var by_identity = List[Int](capacity=len(order))
    for k in _stable_order(_ByIdentity(kept), len(kept), budget):
        by_identity.append(order[k])
    order = by_identity^
    var sorted = List[_ManifestDecl]()
    for i in order:
        sorted.append(out[i].copy())
    for i in range(len(order)):
        var cites = List[Int]()
        for id in cited[order[i]]:
            var lo = 0
            var hi = len(sorted)
            while lo < hi:
                var mid = (lo + hi) // 2
                if _identity_less(sorted[mid].identity, id):
                    lo = mid + 1
                else:
                    hi = mid
            if lo < len(sorted) and sorted[lo].identity == id and lo != i and lo not in cites:
                cites.append(lo)
        sort(cites)
        sorted[i].cites = cites^
    return sorted^
