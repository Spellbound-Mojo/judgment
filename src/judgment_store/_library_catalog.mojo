"""Immutable metadata and name-resolution policy for one opened library version.

Library handles and pending changes share this catalog. It is constructed once
and has no mutation operations; rebase installs a new catalog only after checks.
"""
from std.collections import Dict
from ._identity_types import Identity
from ._manifest import _Manifest


def _part_names(name: List[UInt8]) -> List[String]:
    """Split one declaration's joined names once, including empty parts."""
    var out = List[String]()
    var start = 0
    for i in range(len(name)):
        if name[i] == 0:
            out.append(String(unsafe_from_utf8=Span(name)[start:i]))
            start = i + 1
    out.append(String(unsafe_from_utf8=Span(name)[start:]))
    return out^


def _parse_sid(key: String) -> Optional[Identity]:
    if key.byte_length() != 64:
        return None
    try:
        return Identity.from_hex(key)
    except:
        return None


struct _LibraryCatalog(Movable):
    var manifest: _Manifest
    var _cited_by: List[List[Int]]
    var _decl_statements: List[List[Int]]
    var _alias: List[Int]
    var _provider_names: Dict[String, Int]
    var providers: List[Int]
    var labels: List[String]
    var label_indices: List[Int]
    var snapshot_labels: List[Int]

    def __init__(out self, var manifest: _Manifest):
        self.manifest = manifest^
        self._provider_names = Dict[String, Int]()
        self.providers = List[Int]()
        self.labels = List[String]()
        self.label_indices = List[Int](length=len(self.manifest.statements), fill=-1)
        self.snapshot_labels = List[Int]()
        var n_decls = len(self.manifest.decls)
        self._cited_by = List[List[Int]](capacity=n_decls)
        self._decl_statements = List[List[Int]](capacity=n_decls)
        self._alias = List[Int](length=len(self.manifest.statements), fill=-1)
        for k in range(len(self.manifest.names)):
            var at = self.manifest.names[k].statement
            if at >= 0 and at < len(self._alias) and self._alias[at] < 0:
                self._alias[at] = k
        for _ in range(n_decls):
            self._cited_by.append(List[Int]())
            self._decl_statements.append(List[Int]())
        for i in range(n_decls):
            for c in self.manifest.decls[i].cites:
                if c < n_decls and (len(self._cited_by[c]) == 0 or self._cited_by[c][len(self._cited_by[c]) - 1] != i):
                    self._cited_by[c].append(i)
            for c in self.manifest.decls[i].proof_cites:
                if c < n_decls and (len(self._cited_by[c]) == 0 or self._cited_by[c][len(self._cited_by[c]) - 1] != i):
                    self._cited_by[c].append(i)
        for j in range(len(self.manifest.statements)):
            var p = self.manifest.find_decl(self.manifest.statements[j].provider.identity)
            self.providers.append(p.value() if p else -1)
            if p:
                self._decl_statements[p.value()].append(j)
        for d in range(n_decls):
            if len(self._decl_statements[d]) == 0:
                continue
            var names = _part_names(self.manifest.decls[d].name)
            var start = len(self.labels)
            var count = len(names)
            self.labels.extend(names^)
            var first_part = List[Int](length=count, fill=-1)
            for j in self._decl_statements[d]:
                var part = Int(self.manifest.statements[j].provider.part)
                var at = part - 1 if part > 0 and part <= count else 0
                self.label_indices[j] = start + at
                if first_part[at] < 0:
                    first_part[at] = j
            # Hash each referenced part's name once, even if many statements share that part.
            for at in range(count):
                var j = first_part[at]
                if j >= 0:
                    var first = self._provider_names.get(self.labels[start + at])
                    if not first or j < first.value():
                        self._provider_names[self.labels[start + at]] = j
        var seen = List[Bool](length=len(self.labels), fill=False)
        for j in range(len(self.providers)):
            var p = self.providers[j]
            if p >= 0 and len(self.manifest.decls[p].name) > 0:
                var at = self.label_indices[j]
                if not seen[at]:
                    self.snapshot_labels.append(at)
                    seen[at] = True

    def name(self, i: Int) -> String:
        # A statement's name: its first alias, else its provider's declaration name, else its canonical name.
        ref st = self.manifest.statements[i]
        if self._alias[i] >= 0:
            return self.manifest.names[self._alias[i]].name
        var at = self.providers[i]
        if at >= 0 and len(self.manifest.decls[at].name) > 0:
            return self.labels[self.label_indices[i]]
        return String("judgment.stmt.", st.identity)

    def position(self, key: String) -> Int:
        # The statement a name or a statement identity names: a sid or a canonical name, then an alias, then a
        # declaration's name.
        var sid = _parse_sid(key)
        if not sid and key.startswith("judgment.stmt."):
            sid = _parse_sid(String(key[byte=14:]))
        if sid:
            var found = self.manifest.find_statement(sid.value())
            return found.value() if found else -1
        var alias_pos = self.manifest.find_name(key)
        if alias_pos:
            return self.manifest.names[alias_pos.value()].statement
        return self._provider_names.get(key, -1)
