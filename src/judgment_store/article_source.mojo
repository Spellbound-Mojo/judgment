"""An OpenTheory article as a `TheoremSource`: a file's theorems, checked, imported into a session.

File operations are owned fp_mojo IO actions; synchronous entry points drive those actions to completion.

A file is untrusted, so `Article.open` converts it with the checking converter (`convert_dag`: every row
produced and checked by the kernel) into a private temporary library, and serves `resolve` and `declare` from that
library through the statement-only import (ST9.8), as `Library` does. The temporary directory belongs to the
`Article`: made exclusively (`mkdtemp`), removed when the value is destroyed and on every failure of `open`. A
session imports from an `Article` while it lives: `import_theorem` reads the temporary library during the call.

A plain OpenTheory article (version 6) names no theorem: its theorems are found by statement identity or by
canonical name `judgment.stmt.<sid>`.
"""
from judgment_shell import LibError, LibErrorKind
from fp.callables import OnceThunk
from fp.data import Ok, Err
from fp.effects.async_runtime import IO, Resource
from ._effects import _BudgetResult, _BudgetValue, _run_store_io
from std.collections import Dict
from std.os import listdir, remove, rmdir
from std.os.path import exists, isdir, islink
from std.tempfile import mkdtemp
from termbank import Budget
from termbank.dag import DagWriter
from std.collections import Array
from judgment_shell import ImportBase, ImportedLayer, TheoremExport, TheoremIdentity, TheoremSource

from ._opentheory_writer import _ArticleWriter
from ._convert_dag import _ConversionRequest, _convert_into_run
from ._identity_types import Identity
from ._library_files import _close, _create_exclusive, _open_root, _random_token, _rename_at, _unlink_at
from ._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, PROFILE_NONE
from ._library_change import _ChangeBank
from .errors import StoreError, StoreErrorKind, _context
from .theorem_library import Library, TheoremInfo


def _remove_tree(path: String):
    # Remove a directory and everything in it, best effort: a failure leaves the rest in place. A symbolic link is
    # removed itself, never followed, so nothing outside the directory is touched. Iterative postorder stack (G2).
    var stack = List[Tuple[String, Bool]]()
    stack.append((path, False))
    while len(stack) > 0:
        var entry = stack.pop()
        var current = entry[0]
        var remove_dir = entry[1]
        try:
            if remove_dir:
                rmdir(current)
                continue
            if islink(current):
                remove(current)
                continue
            if not exists(current):
                continue
            if not isdir(current):
                remove(current)
                continue
            stack.append((current, True))
            for name in listdir(current):
                stack.append((String(current, "/", name), False))
        except:
            pass


struct Article(Movable, TheoremSource):
    """An OpenTheory article (version 6), checked, as a source of theorems for a session.

    `open` checks every row of the file and keeps the result in a private
    temporary library; `resolve` and `declare` import its theorems
    statement-only, as from a `Library`. The article's own axioms are
    imported like any library's, with the provenance `open` was given.

    A theorem proved from an article's theorem cites the temporary
    library's declaration, by identity and version: publishing it to a
    library (`Library.change().add`) needs the article added to that library
    first (`add_article`), which gives the same declaration identities.
    """

    var library: Library
    """The article's temporary library, at its one version."""
    var directory: String
    """The temporary directory that holds it, removed with the value."""

    var _cleanup_on_drop: Bool

    def __init__(out self, var library: Library, var directory: String):
        """Take a converted article's library; `open` makes one.

        Args:
            library: The article's library.
            directory: The temporary directory to remove with the value.
        """
        self.library = library^
        self.directory = directory^
        self._cleanup_on_drop = True

    def __deinit__(deinit self):
        """Remove the temporary library."""
        if self._cleanup_on_drop:
            try:
                _ = _run_store_io(IO[NoneType, StoreError].blocking(_RemoveArticleDirectory(self.directory)))
            except:
                pass

    @staticmethod
    def open(path: String, profile: String = "none", source: String = "", scratch: String = "") raises StoreError -> Article:
        """Check an article and hold its theorems for import.

        Args:
            path: The article file.
            profile: The profile it is read over, as `Library.create` names them: `none`, `classical` or `isabelle`;
                a session imports from it only over the same profile.
            source: The provenance of the article's axioms, `PROVER|RELEASE|SESSION|THEORY`; empty for none, and
                then an article with an axiom of its own is refused.
            scratch: The directory to make the temporary library in; empty for the system's temporary directory.

        Returns:
            The article.

        Raises:
            StoreError: `KERNEL` when a row of the article is refused; `LIBRARY` for an unknown profile, an axiom
                without provenance, or an article the converter does not read; `IO`. Nothing is left in `scratch`.
        """
        return _run_store_io(Article.open_io(path, profile, source, scratch))

    @staticmethod
    def open_io(path: String, profile: String = "none", source: String = "", scratch: String = "") -> IO[Article, StoreError]:
        """Defer checking an article and acquiring its temporary library.

        Args:
            path: The input file.
            profile: The profile used to check it.
            source: The provenance of its own axioms.
            scratch: The parent of its exclusive temporary directory.

        Returns:
            An IO owning its inputs. The returned Article owns cleanup; use `resource` to bind cleanup to an IO scope.
        """
        return IO[Article, StoreError].blocking(_OpenArticle(path, profile, source, scratch, False))

    @staticmethod
    def resource(path: String, profile: String = "none", source: String = "", scratch: String = "") -> Resource[Article, StoreError]:
        """Acquire and remove a checked article's temporary files within an fp IO resource scope.

        Args:
            path: The input file.
            profile: The profile used to check it.
            source: The provenance of its own axioms.
            scratch: The parent of its exclusive temporary directory.

        Returns:
            A deferred resource. `use` releases its files after success, failure, or cancellation, after workers join.
        """
        return Resource[Article, StoreError].make(
            IO[Article, StoreError].blocking(_OpenArticle(path, profile, source, scratch, True)), _release_article)

    @staticmethod
    def _open(path: String, profile: String = "none", source: String = "", scratch: String = "") raises StoreError -> Article:
        """Acquire inside an owned IO operation; failure cleans up before returning."""
        if profile != "none" and profile != "classical" and profile != "isabelle":
            raise StoreError(StoreErrorKind.LIBRARY, String("unknown profile ", profile, ": none, classical or isabelle"))
        var directory: String
        try:
            # Made exclusively, so the `Article` owns it: no other process or value gets the same directory.
            directory = mkdtemp(dir=scratch) if scratch.byte_length() > 0 else mkdtemp()
        except e:
            raise StoreError(StoreErrorKind.IO, String("the temporary directory: ", e))
        var lib_dir = String(directory, "/library")
        var request = _ConversionRequest()
        request.out = lib_dir
        request.profile = PROFILE_CLASSICAL if profile == "classical" else (
            PROFILE_ISABELLE if profile == "isabelle" else PROFILE_NONE
        )
        request.sources = [source]
        request.articles = [path]
        try:
            var version = _convert_into_run(request^)
            return Article(Library._open(lib_dir, Optional(version)), directory)
        except e:
            _remove_tree(directory)
            raise e^

    @staticmethod
    def write(path: String, exports: List[TheoremExport], mut budget: Budget, library: String = "",
              profile: String = "none", verify: Bool = True, scratch: String = "") raises StoreError:
        """Write session theorems as an OpenTheory article (version 6).

        The synchronous adapter copies the borrowed export data into an owned IO action.
        Use `write_article_io` to transfer that data without a copy.

        Each theorem's proof rows are replayed and checked (as `Library.change().add` does), then written as
        OpenTheory commands: the sequent rules as the primitives of the same names, the declarations a proof cites
        (imported theorems, the profile's and the core's) as `axiom`s of their statements, and each theorem as a
        `thm`. The same theorems give the same bytes.

        The writer is not trusted. With `verify` (the default), the file is read back through the checking
        converter (`Article.open`) before it is written, and must provide each theorem as a theorem with its
        statement identity, and as axioms exactly the statements of the theorems' imports: a writer that dropped a
        step or added an assumption is refused, and no file is written.

        Natural-deduction rows are written over the classical profile, as instances of schemas the article proves
        once from the profile's definitions of the connectives; over `none` a row that needs a schema is refused.
        A definition's, a specification's or a type definition's fact that a proof uses is an `axiom`, as an
        import's statement is. The natural-deduction `use`, `of_class` and `unconstrain`, `ofClass`, the
        witnesses of instances and class relations, a class, a class predicate's definition and sorted type
        variables have no version-6 form here and are refused.

        Args:
            path: The article to write.
            exports: The theorems (`Session.export`).
            budget: Charged one step per command written.
            library: The library the theorems' imports come from, at its current version; empty when they have none.
            profile: `none` or `classical`; `isabelle` is refused (no OpenTheory form).
            verify: Read the article back and check it before writing it.
            scratch: Where the read-back's temporary library goes; empty for the system's temporary directory.

        Raises:
            StoreError: `LIBRARY` for a construct with no version-6 form, an Isabelle profile, or an article whose
                read-back does not provide exactly the theorems and assumptions; `REPLAY` when a theorem does not
                replay; `LIMIT`; `IO`. No file is left at `path`.
        """
        write_article(path, exports, budget, library, profile, verify, scratch)

    def theorems(self) -> List[TheoremInfo]:
        """The article's theorems and axioms, as its temporary library lists them.

        Returns:
            One entry per statement.
        """
        return self.library.theorems()

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        """Name the statements of theorems: by statement identity or canonical name, as `Library.resolve`.

        Args:
            names: Statement identities or canonical names.
            budget: Charged.

        Returns:
            Each name's statement identity, in order.

        Raises:
            LibError: For a statement the article does not provide.
        """
        return self.library.resolve(names, budget)

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase,
                mut budget: Budget) raises LibError -> ImportedLayer:
        """Declare the wanted statements' providers into a session's workspace, as `Library.declare`.

        Args:
            wanted: Statement identities, from `resolve`.
            w: The workspace's writer.
            base: What the workspace holds.
            budget: Charged.

        Returns:
            The layer written.

        Raises:
            LibError: As `Library.declare`.
        """
        return self.library.declare(wanted, w, base, budget)


def _profile_number(profile: String) raises StoreError -> Int:
    if profile == "none":
        return PROFILE_NONE
    if profile == "classical":
        return PROFILE_CLASSICAL
    if profile == "isabelle":
        return PROFILE_ISABELLE
    raise StoreError(StoreErrorKind.LIBRARY, String("unknown profile ", profile, ": none, classical or isabelle"))


def write_article(path: String, exports: List[TheoremExport], mut budget: Budget, library: String = "",
                  profile: String = "none", verify: Bool = True, scratch: String = "") raises StoreError:
    """Write session theorems as an OpenTheory article: `Article.write`.

    This synchronous adapter copies its borrowed exports into an owned IO action.
    `write_article_io` consumes them without that copy.

    Args:
        path: The article to write.
        exports: The theorems (`Session.export`).
        budget: Charged one step per command written.
        library: The library the theorems' imports come from, at its current version; empty when they have none.
        profile: `none` or `classical`; `isabelle` is refused (no OpenTheory form).
        verify: Read the article back and check it before writing it.
        scratch: Where the read-back's temporary library goes; empty for the system's temporary directory.

    Raises:
        StoreError: As `Article.write`.
    """
    var result = _run_store_io(_write_article_io(path, exports.copy(), budget, library, profile, verify, scratch))
    _ = result^.take(budget)


def write_article_io(path: String, var exports: List[TheoremExport], steps: UInt64 = UInt64.MAX,
                     library: String = "", profile: String = "none", verify: Bool = True,
                     scratch: String = "") -> IO[NoneType, StoreError]:
    """Defer encoding, optional read-back, and atomic article publication.

    Args:
        path: The output file.
        exports: Proof exports transferred into the action, without copying their DAG rows.
        steps: Maximum work steps for writing.
        library: The imports' library, if any.
        profile: `none` or `classical`.
        verify: Check the encoded article before publication.
        scratch: The parent for temporary verification files.

    Returns:
        An IO with the same errors as `write_article`. Construction and dropping an unopened action touch no files.
    """
    return _write_article_io(path, exports^, Budget(steps), library, profile, verify, scratch).map(_BudgetValue[NoneType]())


def _write_article_io(path: String, var exports: List[TheoremExport], budget: Budget, library: String,
                      profile: String, verify: Bool, scratch: String) -> IO[_BudgetResult[NoneType], StoreError]:
    return IO[_BudgetResult[NoneType], StoreError].blocking(
        _WriteArticle(path, exports^, budget, library, profile, verify, scratch))


def _write_article(path: String, exports: List[TheoremExport], mut budget: Budget, library: String = "",
                   profile: String = "none", verify: Bool = True, scratch: String = "",
                   tamper: Bool = False, corrupt: Bool = False) raises StoreError:
    # `Article.write`. `tamper` and `corrupt` are for tests: an added assumption, and a schema derivation missing a step.
    var p = _profile_number(profile)
    if p == PROFILE_ISABELLE:
        raise StoreError(StoreErrorKind.LIBRARY, "not writable as an OpenTheory article (version 6): the Isabelle profile")
    var version = Identity(Array[UInt8, 32](fill=0))
    var imported_statements = Dict[Identity, Bool]()
    if library.byte_length() > 0:
        var lib = Library._open(library)
        version = lib.version()
        for i in range(len(exports)):
            for imp in exports[i].imports:
                var id = Identity(imp.identity.bytes.copy())
                for st in lib._catalog[].manifest.statements:
                    if st.provider.identity == id:
                        imported_statements[st.identity] = True
    var c: _ChangeBank
    try:
        c = _ChangeBank(library, version, p, exports)
    except e:
        raise _context(e, "replaying article exports: ")
    var text: String
    try:
        var w = _ArticleWriter(c.w[].view())
        w.corrupt = corrupt
        for i in range(len(exports)):
            w.theorem(c.proofs[i], c.engine.engine, budget)
        if tamper:
            # Tests only: a writer that adds an assumption, |- q for a variable q : bool, which the read-back refuses.
            w.out += 'nil\n"q"\n"bool"\ntypeOp\nnil\nopType\nvar\nvarTerm\naxiom\npop\n'
        text = w.out
    except e:
        raise _context(e, "writing article: ")
    if verify:
        _verify_article(text, exports, c.stated, imported_statements, profile, scratch)
    _write_file_atomically(path, text)


def _write_file_atomically(path: String, text: String) raises StoreError:
    # Write `path` whole or not at all: a new file made exclusively in its directory, flushed, then renamed over it.
    # A failure removes only that new file, never what `path` names (a directory is refused by the rename).
    var slash = -1
    var bytes = path.as_bytes()
    for i in range(len(bytes)):
        if bytes[i] == 47:
            slash = i
    var parent = String(path[byte=0:slash]) if slash > 0 else (String("/") if slash == 0 else String("."))
    var name = String(path[byte=slash + 1:])
    if name.byte_length() == 0:
        raise StoreError(StoreErrorKind.IO, String("not a file name: ", path))
    var temporary = String(".", name, ".", _random_token(), ".tmp")
    var directory = _open_root(parent, False)
    try:
        var made = _create_exclusive(directory, temporary, text.as_bytes())
        if not made:
            raise StoreError(StoreErrorKind.IO, String("a temporary file of this name exists: ", temporary))
        try:
            _rename_at(directory, temporary, name)
        except e:
            _ = _unlink_at(directory, temporary)
            raise e^
    except e:
        _close(directory, parent)
        raise StoreError(StoreErrorKind.IO, String("writing the article ", path, ": ", e))
    _close(directory, parent)


def _verify_article(text: String, exports: List[TheoremExport], stated: List[Identity],
                    imported: Dict[Identity, Bool], profile: String, scratch: String) raises StoreError:
    # Read the article back through the checking converter and pin it: each theorem a theorem with its statement
    # identity, the article's axioms exactly the imports' statements (the profile's and the core's resolve to them).
    var directory: String
    try:
        # Made exclusively, as `Article.open` makes its own.
        directory = mkdtemp(dir=scratch) if scratch.byte_length() > 0 else mkdtemp()
    except e:
        raise StoreError(StoreErrorKind.IO, String("the read-back's directory: ", e))
    try:
        var file = String(directory, "/written.art")
        try:
            with open(file, "w") as f:
                f.write(text)
        except error:
            raise StoreError(StoreErrorKind.IO, String("writing read-back article: ", error))
        var art = Article._open(file, profile, String("Judgment|write_article|export|export"), directory)
        art._cleanup_on_drop = False  # The enclosing directory is removed on both paths below.
        var theorems = Dict[Identity, Bool]()
        var axioms = Dict[Identity, Bool]()
        for t in art.theorems():
            if t.kind == "theorem":
                theorems[t.sid] = True
            elif t.kind == "axiom":
                axioms[t.sid] = True
        for i in range(len(stated)):
            if stated[i] not in theorems:
                raise StoreError(StoreErrorKind.LIBRARY, String("the written article does not prove ", exports[i].name,
                                                                "'s statement ", stated[i], " as a theorem"))
        for item in axioms.items():
            if item.key not in imported:
                raise StoreError(StoreErrorKind.LIBRARY, String("the written article assumes ", item.key,
                                                                ", which no theorem imports"))
        for item in imported.items():
            if item.key not in axioms:
                raise StoreError(StoreErrorKind.LIBRARY, String("the written article does not assume the import ",
                                                                item.key))
    except e:
        _remove_tree(directory)
        raise _context(e, "verifying article: ")
    _remove_tree(directory)


@fieldwise_init
struct _OpenArticle(OnceThunk):
    var path: String
    var profile: String
    var source: String
    var scratch: String
    var managed: Bool
    comptime Out = Article
    comptime Error = StoreError

    def call_once(deinit self) raises StoreError -> Article:
        var article = Article._open(self.path, self.profile, self.source, self.scratch)
        article._cleanup_on_drop = not self.managed
        return article^


@fieldwise_init
struct _RemoveArticleDirectory(OnceThunk):
    var path: String
    comptime Out = NoneType
    comptime Error = StoreError

    def call_once(deinit self) raises StoreError -> NoneType:
        _remove_tree(self.path)
        if exists(self.path):
            raise StoreError(StoreErrorKind.IO, String("removing the temporary article directory: ", self.path))
        return None


def _release_article(article: Article) -> IO[NoneType, StoreError]:
    return IO[NoneType, StoreError].blocking(_RemoveArticleDirectory(article.directory))


@fieldwise_init
struct _WriteArticle(OnceThunk):
    var path: String
    var exports: List[TheoremExport]
    var budget: Budget
    var library: String
    var profile: String
    var verify: Bool
    var scratch: String
    comptime Out = _BudgetResult[NoneType]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = self.budget
        try:
            _write_article(self.path, self.exports, budget, self.library, self.profile, self.verify, self.scratch)
            return Self.Out(Ok(NoneType()), budget.remaining)
        except e:
            return Self.Out(Err(e^), budget.remaining)
