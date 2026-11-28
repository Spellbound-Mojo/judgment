"""The entities read by the conservative model from an imported HOL library, looked up by session name.

The caller records each entity by its kind (`type`, `constant` or `class`) and theory-qualified name, such as
`constant` and `Groups.zero_class.zero`, with the name the session knows it by (judgment_mathlib's import names it
`Isabelle.Isabelle2025-2.<session>.<kind>.<qualified>`). The model, bridge, class and analysis builders read only the
entities recorded here, and reach them through the session's imports.
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Class as DagClass, Expr as DagExpr, TypeExpr as DagType, Session as _DagSession


struct NativeNames(Copyable, Movable, Sized):
    """The library's entities the model reads: kind and theory-qualified name to the session's name."""

    var _full: Dict[String, String]

    def __init__(out self):
        """Create an empty name map for native library entities."""
        self._full = Dict[String, String]()

    def add(mut self, kind: String, name: String, full: String):
        """Record an entity: its kind, its theory-qualified name and its name in the session."""
        self._full[String(kind, " ", name)] = full

    def __len__(self) -> Int:
        return len(self._full)

    def full(self, kind: String, name: String) raises LibError -> String:
        """The session's name of a recorded entity.

        Raises:
            LibError: `NO_MATCH` when it is not recorded.
        """
        var found = self._full.get(String(kind, " ", name))
        if not found:
            raise LibError(LibErrorKind.NO_MATCH, String("the model's library records no ", kind, " ", name))
        return found.value()

    def type(self, d: _DagSession, name: String, args: List[DagType] = List[DagType]()) raises LibError -> DagType:
        """A recorded type, applied to its arguments (none for a type of no arguments)."""
        var full = self.full("type", name)
        if len(args) == 0:
            return d.import_type(full)
        return d.import_type_constructor(full).apply(args)

    def constant(self, d: _DagSession, name: String, type_args: List[DagType] = List[DagType](),
                 args: List[DagExpr] = List[DagExpr]()) raises LibError -> DagExpr:
        """A recorded constant at its type arguments, applied to its arguments (none: the constant itself)."""
        var c = d.import_symbol(self.full("constant", name), type_args)
        if len(args) == 0:
            return c
        return c.apply(args)

    def class_(self, d: _DagSession, name: String) raises LibError -> DagClass:
        """A recorded class."""
        return d.import_class(self.full("class", name))


comptime _DagNatives = NativeNames
