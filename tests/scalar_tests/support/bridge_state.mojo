"""Read-only fixture observations of session rollback, including rows invisible to declaration counting."""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import Session


struct BridgeState(Movable):
    var top: UInt64
    var lengths: List[Int]
    var names: Dict[String, UInt32]
    var bound_names: Dict[String, Int]
    var syntax_prefix: List[String]
    var type_prefix: List[String]

    def __init__(out self, d: Session) raises:
        self.top = d._state[].ws[][].view().top()
        self.lengths = Self._lengths(d)
        self.names = d._state[].tables.names.copy()
        self.bound_names = d._state[].tables.bound_names.copy()
        self.syntax_prefix = Self._syntax(d, len(d._state[].syntax))
        self.type_prefix = Self._types(d, len(d._state[].types))

    @staticmethod
    def _syntax(d: Session, count: Int) -> List[String]:
        var out = List[String]()
        for i in range(count):
            ref row = d._state[].syntax[i]
            var actuals = String("none")
            if row.definition_args:
                ref arguments = row.definition_args.value()[]
                actuals = String("some:", len(arguments))
                for argument in arguments:
                    actuals += String(";", argument.row, ":", argument.generation)
            out.append(String(row.node, ";", row.label.byte_length(), ":", row.label, ";", row.function, ";",
                              row.args, ";", row.form, ";", row.binder, ";", row.type_id, ";", row.local, ";",
                              row.signature, ";", actuals, ";", row.definition_dependencies))
        return out^

    @staticmethod
    def _types(d: Session, count: Int) -> List[String]:
        var out = List[String]()
        for i in range(count):
            ref row = d._state[].types[i]
            out.append(String(row.node, ";", row.label.byte_length(), ":", row.label, ";", row.domain, ";",
                              row.codomain, ";", row.args))
        return out^

    @staticmethod
    def _lengths(d: Session) -> List[Int]:
        ref state = d._state[]
        return [len(state.tables.fact_rows), len(state.tables.frame_rows),
                len(state.tables.claims), len(state.tables.rebound), len(state.tables.rebound_origin), len(state.scopes),
                len(state.tables.origin), len(state.tables.imported)]

    def unchanged(self, d: Session) raises:
        # Generations/truncation records may advance, and spent work is not refunded. Authored arenas are
        # append-only tombstones across discard; require their old prefix, not physical reclamation of their tail.
        assert_equal(d._state[].ws[][].view().top(), self.top, "workspace rows restored")
        assert_true(len(d._state[].syntax) >= len(self.syntax_prefix))
        assert_true(len(d._state[].types) >= len(self.type_prefix))
        assert_equal(Self._syntax(d, len(self.syntax_prefix)), self.syntax_prefix, "authored syntax prefix preserved")
        assert_equal(Self._types(d, len(self.type_prefix)), self.type_prefix, "authored type prefix preserved")
        assert_equal(Self._lengths(d), self.lengths, "live tables and open scopes restored")
        assert_equal(len(d._state[].tables.names), len(self.names))
        for item in self.names.items():
            assert_equal(d._state[].tables.names[item.key], item.value, "fact name binding restored")
        assert_equal(len(d._state[].tables.bound_names), len(self.bound_names))
        for item in self.bound_names.items():
            assert_equal(d._state[].tables.bound_names[item.key], item.value, "bound variable name restored")
