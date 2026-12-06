"""Shared logical session-state and stale-handle oracles, independent of runnable test modules."""
from std.collections import Dict
from std.testing import assert_equal, assert_true

from judgment_shell import LibErrorKind
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session


struct _EliminationState(Movable):
    """Logical rollback, preserving old authored rows without requiring arena-tail reclamation."""

    var top: UInt64
    var counts: List[Int]
    var bindings: Dict[String, String]
    var syntax_prefix: List[String]
    var type_prefix: List[String]

    def __init__(out self, d: Session) raises:
        self.top = d._state[].ws[][].view().top()
        self.counts = Self._counts(d)
        self.bindings = Self._bindings(d)
        self.syntax_prefix = Self._syntax(d, len(d._state[].syntax))
        self.type_prefix = Self._types(d, len(d._state[].types))

    @staticmethod
    def _counts(d: Session) -> List[Int]:
        ref state = d._state[]
        return [len(state.scopes), len(state.tables.claims), len(state.tables.imported), len(state.tables.import_version),
                len(state.tables.import_identity), len(state.tables.provenance), len(state.tables.trusted_layers), state.tables.imports]

    @staticmethod
    def _bindings(d: Session) -> Dict[String, String]:
        # Distinct prefixes preserve each map's identity; values include the exact authored-row bindings.
        ref state = d._state[]
        var out = Dict[String, String]()
        for item in state.tables.names.items():
            out[String("name:", item.key)] = String(item.value)
        for item in state.tables.bound_names.items():
            out[String("bound:", item.key)] = String(item.value)
        for item in state.tables.fact_rows.items():
            out[String("fact:", item.key)] = String(item.value)
        for item in state.tables.frame_rows.items():
            out[String("frame:", item.key)] = String(item.value)
        for item in state.tables.rebound.items():
            out[String("rebound:", item.key)] = String(item.value)
        for item in state.tables.rebound_origin.items():
            out[String("rebound-origin:", item.key)] = String(item.value)
        for item in state.tables.recorded.items():
            out[String("recorded:", item.key)] = String(item.value)
        for item in state.tables.claims.items():
            for k in range(len(item.value)):
                ref c = item.value[k]
                out[String("claims:", item.key, ":", k)] = String(c.query, ";", c.decider, ";", c.version)
        for item in state.tables.origin.items():
            out[String("origin:", item.key)] = String(item.value.published, ";", item.value.captured)
        for item in state.tables.header_params._rows.items():
            out[String("parameters:", item.key)] = String(item.value)
        return out^

    @staticmethod
    def _syntax(d: Session, count: Int) -> List[String]:
        var out = List[String]()
        for i in range(count):
            ref row = d._state[].syntax[i]
            out.append(String(row.node, ";", row.label.byte_length(), ":", row.label, ";", row.function, ";",
                              row.args, ";", row.form, ";", row.binder, ";", row.type_id, ";", row.local))
        return out^

    @staticmethod
    def _types(d: Session, count: Int) -> List[String]:
        var out = List[String]()
        for i in range(count):
            ref row = d._state[].types[i]
            out.append(String(row.node, ";", row.label.byte_length(), ":", row.label, ";", row.domain, ";",
                              row.codomain, ";", row.args))
        return out^

    def unchanged(self, d: Session) raises:
        # Discard invalidates child handles by generation. Syntax/type arenas retain tombstones, while their old
        # prefixes and all live bindings remain intact; spent budget and closed-generation records may advance.
        assert_equal(d._state[].ws[][].view().top(), self.top, "refusal leaves no bank rows")
        assert_equal(Self._counts(d), self.counts, "scope and evidence registries restored")
        var bindings = Self._bindings(d)
        assert_equal(len(bindings), len(self.bindings), "no additional live binding")
        for item in self.bindings.items():
            assert_true(item.key in bindings, String("retained binding ", item.key))
            assert_equal(bindings[item.key], item.value, "exact binding restored")
        assert_true(len(d._state[].syntax) >= len(self.syntax_prefix))
        assert_true(len(d._state[].types) >= len(self.type_prefix))
        assert_equal(Self._syntax(d, len(self.syntax_prefix)), self.syntax_prefix, "old authored syntax preserved")
        assert_equal(Self._types(d, len(self.type_prefix)), self.type_prefix, "old authored types preserved")


struct _LiveState(Movable):
    # Reuse the existing logical-map and retained-arena-prefix oracle; include import metadata and ownership here.
    var logical: _EliminationState
    var registries: Dict[String, String]
    var ownership: List[UInt64]

    def __init__(out self, d: Session) raises:
        self.logical = _EliminationState(d)
        self.registries = Self._registries(d)
        self.ownership = Self._ownership(d)

    @staticmethod
    def _registries(d: Session) -> Dict[String, String]:
        ref st = d._state[]
        var out = Dict[String, String]()
        for item in st.tables.imported.items():
            out[String("imported:", item.key)] = String(item.value)
        for item in st.tables.import_version.items():
            out[String("version:", item.key)] = String(item.value)
        for item in st.tables.import_identity.items():
            out[String("identity:", item.key)] = String(item.value)
        for item in st.tables.provenance.items():
            out[String("provenance:", item.key)] = String(item.value.cls.code(), ";",
                item.value.source.byte_length(), ":", item.value.source, ";", item.value.trusted_layer)
        for item in st.tables.rigid_scopes.items():
            out[String("rigid:", item.key)] = String(item.value.scope, ";", item.value.type_row)
        for item in st.tables.claims.items():
            for k in range(len(item.value)):
                ref c = item.value[k]
                out[String("claim:", item.key, ":", k)] = String(c.query.byte_length(), ":", c.query, ";",
                    c.decider.byte_length(), ":", c.decider, ";", c.version)
        for i in range(len(st.tables.trusted_layers)):
            out[String("trusted:", i)] = st.tables.trusted_layers[i].copy()
        return out^

    @staticmethod
    def _ownership(d: Session) -> List[UInt64]:
        ref st = d._state[]
        return [UInt64(st.engine.theory), UInt64(st.engine.top), UInt64(st.forks),
                UInt64(st.merged), st.tables.header_params.size()]

    def unchanged(self, d: Session) raises:
        self.logical.unchanged(d)
        assert_equal(Self._ownership(d), self.ownership, "ownership and nested header cost are preserved")
        var current = Self._registries(d)
        assert_equal(len(current), len(self.registries), "no additional registry entry")
        for item in self.registries.items():
            assert_true(item.key in current, String("retained registry entry ", item.key))
            assert_equal(current.get(item.key).value(), item.value, "exact registry value is preserved")


def _stale(fact: Fact) -> Bool:
    try:
        _ = fact.declaration()
    except e:
        return e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in e.message
    return False
