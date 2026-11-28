"""judgment_mathlib over a proof-DAG session: its location, version, session and entities (Scalar X8's test support).

The library is the format-2.2 proof-DAG library of the version-6 article, the one library Scalar's X8 reads. It is too
large for the repository, so it lives in a default directory outside it, `$XDG_DATA_HOME/judgment_mathlib` (else
`$HOME/.local/share/judgment_mathlib`), which `pixi run fetch-judgment-mathlib` fills; `JUDGMENT_MATHLIB` names another
directory (`judgment_mathlib_path`). The version is pinned (`judgment_mathlib_version`): opening takes the pin unless the caller
names another version explicitly.

Two ways in, both over the core and the Isabelle profile:

- **Statements** (`open_judgment_mathlib`): a session over the library's profile alone (`Library.profile_snapshot`), then the
  wanted roots' statements imported trusted (ST9.8), each root's declaration and signature closure and the whole class
  layer, never a proof. This is what Scalar's model reads (`scalar_x82_*`).
- **The whole version** (`open_judgment_mathlib_snapshot`): `Library.snapshot`, every row loaded and rechecked, and a session
  over it (`Session.open`).

Entities are named, not declarations (plans/stateless-kernel.md, P5 item 8): an entity's kind (`type`, `constant` or
`class`) and theory-qualified name, such as `constant Groups.zero_class.zero`, map to the session's name,
`Isabelle.Isabelle2025-2.<session>.<kind>.<qualified>` (`judgment_mathlib_full_name`), which `import_type`, `import_symbol`
and `import_class` take. Of the profile's own entities, the class `HOL.type` and the choice operation
`classical.epsilon` keep their own names. Only the imported closure and the profile resolve. A lookup probes inside a
transaction it discards, so it leaves the session as it found it, whether it answers or fails.

Errors keep their kinds: opening raises the Store's `StoreError`, and a session refusal during it becomes the
`StoreError` of the same meaning (`LIMIT` as `LIMIT`, `FORMAT` as `FORMAT`, `NO_MATCH` and `SHAPE` as `LIBRARY`,
anything else as `KERNEL`), its own kind named in the message; lookups raise the session's `LibError` unchanged.

The old `judgment_mathlib_foundation` (infinity in the witness form, proved from the classical foundation) is not ported: the
Isabelle profile's foundation proves it as it is built (the Store's Isabelle profile builder). A library over another
profile is refused (`LIBRARY`): its profile lacks the Isabelle profile's class `HOL.type`.
"""
from std.collections import Dict
from std.os import getenv
from std.os.path import exists

from termbank import BankError, BankErrorKind, Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Class, Expr, Fact, TypeExpr, Session,
)
from judgment_store import Identity, Library, StoreError, StoreErrorKind, normalized_theorem_name

comptime JUDGMENT_MATHLIB_ENV = "JUDGMENT_MATHLIB"
"""The environment variable naming the library's directory, instead of the default one."""
comptime JUDGMENT_MATHLIB_DEFAULT = "judgment_mathlib"
"""The library's default directory, under the user's data directory (`$XDG_DATA_HOME`, else `$HOME/.local/share`)."""
comptime JUDGMENT_MATHLIB_VERSION = "dde4c488c83cd03f33345666297fbf42ed7087c7fd6998f1f198970fd4131652"
"""The pinned version: the manifest identity the version-6 conversion's `CURRENT` named when the port was pinned
(2026-11). No gate holds the library, so a wrong pin shows only where it is set: `Library.open` refuses it (`FORMAT`,
not `CURRENT` or an ancestor of it)."""
comptime ROOT_SESSION = "Judgment_Mathlib"
"""The session of the root theory, `Judgment_Mathlib.Judgment_Mathlib`."""
comptime SCALAR_PREFIX = "scalar_x82_"
"""The aliases of the roots Scalar's model reads."""
comptime _PREFIX = "Isabelle.Isabelle2025-2."


def _sessions() -> List[String]:
    # The Isabelle sessions whose entities the library holds, in lookup order (as `judgment_mathlib._sessions`).
    return ["HOL", "HOL-Library", "HOL-Analysis", "HOL-Computational_Algebra", "Pure", "Scalar_X8_Imports",
            "Scalar_X8_Model", "Scalar_X8_Bridge_Inputs", "Scalar_X8_Bridges", "Scalar_X8_Classes",
            "Scalar_X8_Analysis", "Judgment_Mathlib"]


def _profile_entity(kind: String, name: String) -> Bool:
    # The Isabelle profile's own entities that are also the model's, by their own names.
    return (kind == "class" and name == "HOL.type") or (kind == "constant" and name == "classical.epsilon")


def _store_error(e: LibError, what: String) -> StoreError:
    # A session refusal while opening, as the Store's error of the same meaning; its own kind stays in the message.
    var kind = StoreErrorKind.KERNEL
    if e.kind == LibErrorKind.LIMIT:
        kind = StoreErrorKind.LIMIT
    elif e.kind == LibErrorKind.FORMAT:
        kind = StoreErrorKind.FORMAT
    elif e.kind == LibErrorKind.NO_MATCH or e.kind == LibErrorKind.SHAPE:
        kind = StoreErrorKind.LIBRARY
    return StoreError(kind, String(what, ": ", e))


def _bank_error(e: BankError, what: String) -> StoreError:
    # A bank refusal as the Store's error: a spent budget or a full table is `LIMIT`, anything else `KERNEL`.
    var kind = StoreErrorKind.KERNEL
    if e.kind == BankErrorKind.LIMIT or e.kind == BankErrorKind.CAPACITY:
        kind = StoreErrorKind.LIMIT
    return StoreError(kind, String(what, ": ", e))


def judgment_mathlib_default_path() -> String:
    """The library's default directory: `$XDG_DATA_HOME/judgment_mathlib`, else `$HOME/.local/share/judgment_mathlib`."""
    var data = getenv("XDG_DATA_HOME")
    if data.byte_length() == 0:
        data = String(getenv("HOME"), "/.local/share")
    return String(data, "/", JUDGMENT_MATHLIB_DEFAULT)


def _library_path(explicit: String, default: String) -> Optional[String]:
    # `explicit` when it is non-empty; else `default` when it holds a library (its `CURRENT`); else none.
    if explicit.byte_length() > 0:
        return explicit
    if exists(String(default, "/CURRENT")):
        return default
    return None


def judgment_mathlib_path() -> Optional[String]:
    """The library's directory: `JUDGMENT_MATHLIB` when it is set and non-empty, else the default directory when it
    holds a library (`judgment_mathlib_default_path`); None otherwise."""
    return _library_path(getenv(JUDGMENT_MATHLIB_ENV), judgment_mathlib_default_path())


def judgment_mathlib_version() raises StoreError -> Identity:
    """The pinned version, `JUDGMENT_MATHLIB_VERSION`."""
    return Identity.from_hex(JUDGMENT_MATHLIB_VERSION)


def root_name(alias: String) raises StoreError -> String:
    """A root's library name: its source's long name, `Judgment_Mathlib.Judgment_Mathlib.<alias>`, normalized (ST9.9).

    Raises:
        StoreError: `LIBRARY` for an alias without a normalized name.
    """
    var long = String(ROOT_SESSION, ".", ROOT_SESSION, ".", alias)
    var name = normalized_theorem_name(long)
    if not name:
        raise StoreError(StoreErrorKind.LIBRARY, String("no library name for ", long))
    return name.value()


def root_theory() raises StoreError -> String:
    """The root theory's catalogue path: the library name of `Judgment_Mathlib.Judgment_Mathlib`, normalized as its
    roots' names are (`root_name("x")` without its last component)."""
    var probe = root_name("x")
    return String(probe[byte=: probe.byte_length() - 2])


def scalar_roots(library: Library, mut budget: Budget) raises StoreError -> List[String]:
    """The library names of the roots Scalar's model reads: the root theory's theorems named `scalar_x82_*`.

    `Library.theorems` lists a statement once, by its first alias: a root whose statement another root of the theory
    states too is listed under that one's name. The roots of the version-6 conversion state distinct statements.

    Args:
        library: The library.
        budget: Charged one unit per theorem of the root theory.

    Raises:
        StoreError: `LIMIT` when the budget runs out.
    """
    var under = root_theory()
    var prefix = String(under, ".", SCALAR_PREFIX)
    var out = List[String]()
    for t in library.theorems(under):
        try:
            budget.charge(1)
        except e:
            raise _bank_error(e, "listing the scalar roots")
        if t.name.startswith(prefix):
            out.append(t.name)
    return out^


def _known(session: Session, kind: String, name: String) raises LibError -> Bool:
    # Whether the session declares it. Only an unknown name (`NO_MATCH`) is an answer of no; a type is probed as a
    # constructor, so one of arguments needs none; a polymorphic constant without type arguments (`UNSUPPORTED`) is
    # declared; a `class.` name that is not a class's predicate (`SHAPE`) is not a class. The session is open (the
    # caller's transaction is), so every other refusal (an exhausted allowance, an unreadable workspace) is raised.
    try:
        if kind == "type":
            _ = session.import_type_constructor(name)
        elif kind == "class":
            _ = session.import_class(name)
        else:
            _ = session.import_symbol(name)
        return True
    except e:
        if e.kind == LibErrorKind.NO_MATCH:
            return False
        if kind == "constant" and e.kind == LibErrorKind.UNSUPPORTED:
            return True
        if kind == "class" and e.kind == LibErrorKind.SHAPE:
            return False
        raise e^


def _full_name(session: Session, kind: String, name: String) raises LibError -> Optional[String]:
    if _profile_entity(kind, name):
        return name if _known(session, kind, name) else None
    for s in _sessions():
        var full = String(_PREFIX, s, ".", kind, ".", name)
        if _known(session, kind, full):
            return full
    return None


def _check_kind(kind: String) raises LibError:
    if kind != "type" and kind != "constant" and kind != "class":
        raise LibError(LibErrorKind.SHAPE, String("unknown kind ", kind, ": type, constant or class"))


def judgment_mathlib_full_name(session: Session, kind: String, name: String) raises LibError -> Optional[String]:
    """The session's name of an entity, or None when neither the import nor the profile declares it.

    The probes run in a transaction that is discarded: the session is left as it was.

    Args:
        session: A session over the Isabelle profile and an import or snapshot of the library.
        kind: `type`, `constant` or `class`.
        name: Its theory-qualified name, such as `Groups.zero_class.zero`.

    Returns:
        The name `import_type` (a type), `import_symbol` (a constant) or `import_class` (a class) takes.

    Raises:
        LibError: `SHAPE` for another kind, a closed session or one with a transaction it cannot nest; `LIMIT` when
            the allowance runs out; `KERNEL` for an unreadable workspace.
    """
    _check_kind(kind)
    var t = session.transaction()
    var found: Optional[String]
    try:
        found = _full_name(session, kind, name)
    except e:
        t.discard()
        raise e^
    t.discard()
    return found^


def judgment_mathlib_entities(session: Session,
                     wanted: List[Tuple[String, String]]) raises LibError -> List[Tuple[String, String, String]]:
    """The session's names of entities, by kind and theory-qualified name: the name-keyed `judgment_mathlib_names`.

    All or nothing (G9): the probes run in one transaction that is discarded, so the session is left as it was
    whether every entity resolves or one does not.

    Args:
        session: As `judgment_mathlib_full_name`.
        wanted: `(kind, name)` pairs.

    Returns:
        `(kind, name, session name)` for each, in order: what Scalar's `_DagNatives.add` records.

    Raises:
        LibError: `NO_MATCH` naming the first entity that does not resolve; as `judgment_mathlib_full_name`.
    """
    for entry in wanted:
        _check_kind(entry[0])
    var t = session.transaction()
    var out = List[Tuple[String, String, String]]()
    try:
        for entry in wanted:
            var full = _full_name(session, entry[0], entry[1])
            if not full:
                raise LibError(LibErrorKind.NO_MATCH,
                               String("judgment_mathlib has no ", entry[0], " ", entry[1], " in the session"))
            out.append((entry[0], entry[1], full.value()))
    except e:
        t.discard()
        raise e^
    t.discard()
    return out^


struct JudgmentMathlib(Movable):
    """A session over the core and the Isabelle profile with judgment_mathlib's wanted roots imported, by name."""

    var session: Session
    """The session, over the library's profile snapshot (`Library.profile_snapshot`), which it keeps alive."""
    var library: Library
    """Underlying proof-DAG library from which roots were imported."""
    var roots: Dict[String, Fact]
    """Each imported root's fact, by its library name."""

    def __init__(out self, var session: Session, var library: Library, var roots: Dict[String, Fact]):
        """Internal constructor; produced by `open_judgment_mathlib`.

        Args:
            session: Session over the library's profile snapshot.
            library: Opened proof-DAG library handle.
            roots: Imported root facts indexed by library name.
        """
        self.session = session^
        self.library = library^
        self.roots = roots^

    def root(self, name: String) raises LibError -> Fact:
        """An imported root's fact, by its library name (`root_name(alias)`).

        Raises:
            LibError: `NO_MATCH` for a root not imported.
        """
        var f = self.roots.get(name)
        if not f:
            raise LibError(LibErrorKind.NO_MATCH, String("root not imported: ", name))
        return f.value()

    def full_name(self, kind: String, name: String) raises LibError -> Optional[String]:
        """`judgment_mathlib_full_name` over this session."""
        return judgment_mathlib_full_name(self.session, kind, name)

    def _named(self, kind: String, name: String) raises LibError -> String:
        var full = self.full_name(kind, name)
        if not full:
            raise LibError(LibErrorKind.NO_MATCH, String("no ", kind, " ", name, " in the import"))
        return full.value()

    def type(self, name: String) raises LibError -> TypeExpr:
        """A type of no arguments, by its theory-qualified name (`Real.real`)."""
        return self.session.import_type(self._named("type", name))

    def class_(self, name: String) raises LibError -> Class:
        """A class by its theory-qualified name (`Orderings.order`, or the profile's `HOL.type`)."""
        return self.session.import_class(self._named("class", name))

    def constant(self, name: String, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Expr:
        """A constant by its theory-qualified name (`Groups.zero_class.zero`), at type arguments for a polymorphic
        one."""
        return self.session.import_symbol(self._named("constant", name), type_args)


def _require_isabelle(session: Session, path: String) raises StoreError:
    # The profile's own class `HOL.type` is the Isabelle profile's: a library over another profile is refused.
    var found: Optional[String]
    try:
        found = judgment_mathlib_full_name(session, "class", "HOL.type")
    except e:
        raise _store_error(e, "reading the library's profile")
    if not found:
        raise StoreError(StoreErrorKind.LIBRARY, String("the library at ", path, " is not over the Isabelle profile"))


def _open_session(library: Library, path: String, mut budget: Budget, work: UInt64) raises StoreError -> Session:
    # A session over the library's profile alone (`Library.profile_snapshot`), the Isabelle profile's.
    var snapshot = library.profile_snapshot(budget)
    var session: Session
    try:
        session = Session.open(snapshot, work)
    except e:
        raise _store_error(e, "opening the session over the profile")
    _require_isabelle(session, path)
    return session^


def _version(version: Optional[Identity]) raises StoreError -> Identity:
    # The caller's explicit version, else the pin.
    if version:
        return version.value()
    return judgment_mathlib_version()


def open_judgment_mathlib(path: String, names: List[String], mut budget: Budget, work: UInt64 = 100000000,
                 version: Optional[Identity] = None) raises StoreError -> JudgmentMathlibDag:
    """Open the library's pinned version (or `version`) and import the roots `names` statement-only into a session
    over the Isabelle profile.

    Args:
        path: The converted library's directory (`judgment_mathlib_path()`).
        names: Library names of roots, such as `scalar_roots(library, budget)`.
        budget: Charged for building the core and the library's profile (`Library.profile_snapshot`).
        work: The session's allowance; opening it and adopting the import's declarations are charged to it.
        version: An explicit version instead of the pin, `JUDGMENT_MATHLIB_VERSION`.

    Returns:
        The session, the library and each root's fact.

    Raises:
        StoreError: `FORMAT` or `DIGEST` when the directory does not hold the version; `VERSION` for a library of another format; `LIMIT`; for the import, the
            session's refusal as the Store's kind (`LIBRARY` for an unknown name or a library over another profile).
    """
    var library = Library.open(path, Optional(_version(version)))
    var session = _open_session(library, path, budget, work)
    var facts: List[Fact]
    try:
        facts = session.import_theorems[Library](library, names)
    except e:
        raise _store_error(e, "importing the roots")
    var roots = Dict[String, Fact]()
    for i in range(len(names)):
        roots[names[i]] = facts[i]
    return JudgmentMathlibDag(session^, library^, roots^)


def open_judgment_mathlib_snapshot(path: String, mut budget: Budget, workers: Int = 1, work: UInt64 = 100000000,
                          version: Optional[Identity] = None) raises StoreError -> Session:
    """A session over the library's whole pinned version (or `version`), loaded and rechecked (`Library.snapshot`,
    `Session.open`).

    Args:
        path: The converted library's directory.
        budget: Charged for the load and recheck.
        workers: Parallel check workers.
        work: The session's allowance; opening charges it one unit per adopted declaration.
        version: An explicit version instead of the pin, `JUDGMENT_MATHLIB_VERSION`.

    Returns:
        The session; its theorems are its own declarations and its imports from the version.

    Raises:
        StoreError: As `Library.open` and `Library.snapshot`; `LIBRARY` for a library over another profile than
            Isabelle's; the session's refusal as the Store's kind.
    """
    var library = Library.open(path, Optional(_version(version)))
    var snapshot = library.snapshot(budget, workers)
    var session: Session
    try:
        session = Session.open(snapshot, work)
    except e:
        raise _store_error(e, "opening the session over the snapshot")
    _require_isabelle(session, path)
    return session^


comptime JudgmentMathlibDag = JudgmentMathlib
"""Compatibility alias for `JudgmentMathlib`."""
