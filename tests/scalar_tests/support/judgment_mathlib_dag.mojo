"""The statements of judgment_mathlib in a session over the bank (P5.2): X8's tests read the library without its proofs.

The library is a format-2.2 proof-DAG library of judgment_mathlib's
version-6 article, converted over the Isabelle profile
(docs/content/judgment_mathlib/proof-article.md). It is too large for the
repository, so a test finds it in its default directory or through
`JUDGMENT_MATHLIB` and skips without it (`judgment_mathlib_v6_path`). `open_judgment_mathlib_dag` opens a session over
the core and the Isabelle profile and imports the wanted roots'
statements, trusted (ST9.8): each root's declaration and signature
closure and the whole class layer, never a proof. The 35 roots Scalar's
model reads are those named `scalar_x82_*`, its native proof schemas
(`scalar.model.native.*` in the old flow).

The library names each root by its source, the root theory's
`Judgment_Mathlib.<alias>` (ST9.9): `scalar_x82_G1` is
`judgment_mathlib.judgment_mathlib.scalar_x82_g1`. Its types, constants
and classes keep the bridge's names,
`Isabelle.Isabelle2025-2.<session>.<type|constant|class>.<qualified>`; of the
profile's own entities, only the class `HOL.type` is one of Scalar's names. `JudgmentMathlibDag.full_name` maps Scalar's `NativeNames` key, a kind
and a theory-qualified name such as `constant Groups.zero_class.zero`, to
the session's name, for `import_type`, `import_symbol` and `import_class`.
Only the imported closure and the profile resolve.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.os import getenv

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core.checker import core_prefix
from judgment_core.checker_scratch import ScratchLimits
from judgment_shell import Class, Expr, Fact, LibError, LibErrorKind, ProfileMarker, Session, TypeExpr
from judgment_shell.ws_session import Session
from judgment_store import Library
from scalar_tests.support.judgment_mathlib import judgment_mathlib_path
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_ISABELLE, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from judgment_store._theorem_names import _normalized_name

comptime ROOT_SESSION = "Judgment_Mathlib"
"""The session of the root theory, `Judgment_Mathlib.Judgment_Mathlib`."""
comptime SCALAR_PREFIX = "scalar_x82_"
"""The aliases of the roots Scalar's model reads."""
comptime _PREFIX = "Isabelle.Isabelle2025-2."
comptime _PROFILE_CLASS = "HOL.type"
"""The class the Isabelle profile declares, by its own name."""


def judgment_mathlib_v6_path() -> Optional[String]:
    """The library's directory, as `judgment_mathlib_path` finds it, or None."""
    return judgment_mathlib_path()


def _sessions() -> List[String]:
    # The Isabelle sessions whose entities the library holds, in lookup order (judgment_mathlib's own list).
    return ["HOL", "HOL-Library", "HOL-Analysis", "HOL-Computational_Algebra", "Pure", "Scalar_X8_Imports",
            "Scalar_X8_Model", "Scalar_X8_Bridge_Inputs", "Scalar_X8_Bridges", "Scalar_X8_Classes",
            "Scalar_X8_Analysis", "Judgment_Mathlib"]


def root_name(alias: String) raises -> String:
    """A root's library name: its source's long name, `Judgment_Mathlib.Judgment_Mathlib.<alias>`, normalized.

    Raises:
        Error: For an alias without a normalized name.
    """
    var long = String(ROOT_SESSION, ".", ROOT_SESSION, ".", alias)
    var name = _normalized_name(long)
    if not name:
        raise Error(String("no library name for ", long))
    return name.value()


def scalar_aliases(library: Library) raises -> List[String]:
    """The library names of the roots Scalar's model reads: the root theory's theorems named `scalar_x82_*`."""
    var probe = root_name("x")
    var under = String(probe[byte=: probe.byte_length() - 2])
    var prefix = String(under, ".", SCALAR_PREFIX)
    var out = List[String]()
    for t in library.theorems(under):
        if t.name.startswith(prefix):
            out.append(t.name)
    return out^


struct JudgmentMathlibDag(Movable):
    """A session over the core and the Isabelle profile with judgment_mathlib's wanted roots imported, by alias."""

    var bank: DagBank
    var writer: ArcPointer[DagWriter]
    var session: Session
    var library: Library
    var roots: Dict[String, Fact]
    """Each imported root's fact, by its library name."""

    def __init__(out self, var bank: DagBank, var writer: ArcPointer[DagWriter], var session: Session,
                 var library: Library, var roots: Dict[String, Fact]):
        self.bank = bank^
        self.writer = writer^
        self.session = session^
        self.library = library^
        self.roots = roots^

    def root(self, name: String) raises -> Fact:
        """An imported root's fact, by its library name (`root_name(alias)`)."""
        var f = self.roots.get(name)
        if not f:
            raise Error(String("root not imported: ", name))
        return f.value()

    def _known(self, kind: String, name: String) raises -> Bool:
        # Whether the session declares it; a probe through the public lookups, which roll back on failure.
        try:
            if kind == "type":
                _ = self.session.import_type(name)
            elif kind == "class":
                _ = self.session.import_class(name)
            else:
                _ = self.session.import_symbol(name)
            return True
        except e:
            if e.kind == LibErrorKind.NO_MATCH:
                return False
            if e.kind == LibErrorKind.LIMIT:
                raise Error(String(e))
            # A type operator of arguments, or a polymorphic constant without type arguments: declared. A name that
            # is not a class's (`SHAPE`) is not one.
            return e.kind != LibErrorKind.SHAPE

    def full_name(self, kind: String, name: String) raises -> Optional[String]:
        """The session's name for a `NativeNames` entity, or None when neither the import nor the profile declares it.

        Args:
            kind: `type`, `constant`, or `class`.
            name: Its theory-qualified name, such as `Groups.zero_class.zero`.

        Returns:
            The name `import_type` (a type), `import_symbol` (a constant) or `import_class` (a class) takes.
        """
        if kind != "type" and kind != "constant" and kind != "class":
            raise Error(String("unknown kind ", kind))
        if kind == "class" and name == _PROFILE_CLASS:
            return name if self._known(kind, name) else None
        for s in _sessions():
            var full = String(_PREFIX, s, ".", kind, ".", name)
            if self._known(kind, full):
                return full
        return None

    def type(self, name: String) raises -> TypeExpr:
        """A type of no arguments, by its theory-qualified name (`Real.real`)."""
        var full = self.full_name("type", name)
        if not full:
            raise Error(String("no type ", name, " in the import"))
        return self.session.import_type(full.value())

    def class_(self, name: String) raises -> Class:
        """A class by its theory-qualified name (`Orderings.order`, or the profile's `HOL.type`)."""
        var full = self.full_name("class", name)
        if not full:
            raise Error(String("no class ", name, " in the import"))
        return self.session.import_class(full.value())

    def constant(self, name: String, type_args: List[TypeExpr] = List[TypeExpr]()) raises -> Expr:
        """A constant by its theory-qualified name (`Groups.zero_class.zero`), at type arguments for a polymorphic one."""
        var full = self.full_name("constant", name)
        if not full:
            raise Error(String("no constant ", name, " in the import"))
        return self.session.import_symbol(full.value(), type_args)


def isabelle_session(mut bank: DagBank, w: ArcPointer[DagWriter], work: UInt64 = 1000000) raises -> Session:
    """A session over the core and the Isabelle profile, decided and checked, with the profile's marker."""
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var core_end = w[].view().top()
    var first = Int(w[].view().count[T_DECL]())
    _ = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), PROFILE_ISABELLE, b)
    _ = w[].publish()
    _st9_decide_theories(bank)
    var report = _check_all(bank, 1)
    if len(report.refused) > 0:
        raise Error("the Isabelle profile does not check")
    var count = Int(w[].view().count[T_DECL]()) - first
    var view = w[].view()
    return Session._over(bank, view, PROFILE_ISABELLE, core_end, Optional(ProfileMarker(PROFILE_ISABELLE, count)), work)


def open_judgment_mathlib_dag(path: String, names: List[String], work: UInt64 = 100000000) raises -> JudgmentMathlibDag:
    """Open a session over the core and the Isabelle profile and import the roots `names` from the library at `path`.

    Args:
        path: The converted library's directory (`judgment_mathlib_v6_path()`).
        names: Library names of roots, such as `scalar_aliases(Library.open(path))`.
        work: The session's allowance; adopting the import's declarations is charged to it.

    Returns:
        The session, the library and each root's fact.

    Raises:
        Error: For a library over another profile, an unknown name, or a refused row (the session's `LibError`).
    """
    var library = Library.open(path)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = isabelle_session(bank, w, work)
    var facts = session.import_theorems(library, names)
    var roots = Dict[String, Fact]()
    for i in range(len(names)):
        roots[names[i]] = facts[i]
    return JudgmentMathlibDag(bank^, w^, session^, library^, roots^)
