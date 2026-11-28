# judgment_store API

Import public names from `judgment_store`. ST1
specifies the typed errors, the container and identities;
ST7 and ST9 proof libraries,
versioned directories of proof-DAG partitions; ST6
and ST5 OpenTheory import and export; and
ST4 re-checking and interpretations between
sessions.

## Errors

Match on `error.kind`, not the diagnostic text. An offset is zero-based
and optional: offset zero is a real location, distinct from no location.
Constructing `StoreError(kernel_error, offset)` wraps a `KernelError` as
`KERNEL` and includes the original kernel kind and message. The conversion
is also implicit: a kernel call inside a function declared `raises
StoreError` raises the converted error, without an offset. `LIBRARY` wraps `judgment_shell` refusals and preserves their original kind;
library budget exhaustion becomes `LIMIT`.

<!-- api: src/judgment_store/errors.mojo StoreErrorKind -->

<!-- api: src/judgment_store/errors.mojo StoreError -->

## SHA-256

The one-shot and incremental interfaces use the same FIPS 180-4
compression function. Each update copies or processes its bytes before
returning; it never retains the caller's span. Empty updates are harmless.
Working memory is fixed-size, independent of the input length.

`InlineArray` in the design and signatures is an import alias for
`std.collections.Array`, a fixed-size inline array. A digest is
32 bytes in big-endian word order, as required by SHA-256; the
container's little-endian integer encoding does not change digest bytes.

`state^.finish()` consumes a state. `state.copy().finish()` finalizes a
snapshot and leaves the original available for more updates. As in FIPS
180-4, the message must contain fewer than 2**64 bits (2**61 bytes).
The hash API is non-raising and has no budget argument; callers must
admit and charge input bytes before hashing them in a budgeted reader.

<!-- api: src/termbank/sha256.mojo sha256 -->

<!-- api: src/termbank/sha256.mojo Sha256 -->

## Containers

Writers emit container version two. The known kinds are 4, a library
manifest (ST7.3), and 6, a
proof-DAG partition (ST9.1),
with tags 1 to 8 and 1 to 10. Every other container version or kind is refused
at its field. The default section count limit
is nine; a partition's reader and writer raise it to ten. `format_version()`
reports the validated version.

`ContainerWriter(kind, kernel_commit, budget, limits)` writes a version-two
JDGB envelope. Add sections in increasing tag order, then call
`writer^.finish(budget)` for owned bytes. The kernel revision must contain
40 ASCII hexadecimal digits; it is recorded verbatim. The writer copies
payloads, and rejected additions leave it unchanged. Finalization consumes
the writer even if its budget is insufficient.

`ContainerReader.open(data, budget, limits)` validates the entire envelope
and checksum, then owns a copy. Changing or releasing the input cannot
change the validated reader. `section(tag)` borrows immutable bytes tied
to the reader's lifetime. `has_section(tag)` tests presence, while `kind`,
`kernel_commit`, `format_version`, and `section_count` expose header metadata.

Pass a mutable `termbank.Budget` to each operation. Defaults cap total
serialized bytes and individual payloads at 64 MiB and the section count
at nine; all limits are configurable and nonnegative, and are applied as
given. A successful reader open spends twice the input length. The writer
spends 61 for the header, 12 plus payload length for each section, and body
length plus 32 at finalization. See
ST1.3 for validation order and
precise error offsets.

Payloads are opaque here: an accepted envelope is not yet a checked library
manifest or partition. Different kernel revisions are accepted; a
`termbank` format other than this build's (`termbank.TERMBANK_FORMAT`, 2)
is refused with `VERSION`, so the files of a library written before format
2.2 are refused at their envelope.

<!-- api: src/judgment_store/container.mojo ContainerLimits -->

<!-- api: src/judgment_store/container.mojo ContainerWriter -->

<!-- api: src/judgment_store/container.mojo ContainerReader -->

## Identities

`Identity` holds 32 digest bytes, prints 64 hexadecimal digits, and
`Identity.from_hex` parses them. `Reference` pairs a declaration's identity
with part zero for the declaration itself or the part number defined by
[Definition I-1](../theory/identity.md#canonical-serialization). `identity`
hashes a serialized declaration and `core_identity` a core declaration's
name, in separate version-one domains. A digest is a content key, not
validation evidence, and the non-raising hash primitives require callers to
budget their hashing work. See
ST1.4 for the
byte layouts.

<!-- api: src/judgment_store/_identity_types.mojo Identity -->

<!-- api: src/judgment_store/_identity_types.mojo Reference -->

<!-- api: src/judgment_store/_identity_types.mojo identity -->

<!-- api: src/judgment_store/_identity_types.mojo core_identity -->

## Proof libraries

A proof library is a versioned directory of proof-DAG partitions
(ST7, ST9,
[Proof libraries](../theory/library.md)). The
[proof library guides](../guides/index.md) explain the model and show each
operation in a program you can run.

### The theorem database

`Library.create` publishes a library's first version over a profile.
`Library.open` reads one version from its manifest alone, without reading
partition files or proof rows (ST7.3).
It reads library format 2.2 only, and refuses a library of another format
with `VERSION`.
`theorems` and `categories` list the statements the version provides and
its catalogue, `find` looks one up by name or by statement identity, and
`dependents` lists the statements whose providers cite it, by record or by
proof (Definition L-4), from the manifest's declaration index.
Copies of a `Library` and its pending changes share the immutable catalog and
lookup indexes for that version. They remain valid when another version is
published. A failed rebase keeps the change's original catalog and base.

`Library.snapshot` loads the opened version whole into a fresh bank and
rechecks it, as the snapshot a proof session opens over: its theorems are
the session's own, imported by any name `find` takes, and a theorem proved
from them is exported for the next version. `Library.recheck` checks the
version whole and reports what it verified, the same at any worker count
(guide: [re-checking](../guides/rechecking.md)).
`Library.profile_snapshot` seals the version's profile alone, built and
checked in a fresh bank under the caller's budget, for a session that then
imports the library's theorems statement-only. A session over either snapshot
classifies the profile's axioms `PROFILE_AXIOM`. A `Library` is a
`TheoremSource`: a session imports its theorems statement-only (ST9.8),
trusting the version's producer for them.

`Library.change` starts a pending change over the opened version: articles
or session theorems to add, theorems whose proofs to replace, and
statements to withdraw, or a whole sealed snapshot to add
(`add_snapshot`). `LibraryChange.publish` writes it as the next
version, atomically, and is refused with `CONFLICT` when another version was
published since; `rebase` moves the change onto the current version. Guide:
[changing a library](../guides/changing.md).

<!-- api: src/judgment_store/theorem_library.mojo Library -->

<!-- api: src/judgment_store/theorem_library.mojo LibraryChange -->

<!-- api: src/judgment_store/theorem_library.mojo LibraryChangeResult -->

<!-- api: src/judgment_store/theorem_library.mojo LibraryRecheck -->

<!-- api: src/judgment_store/theorem_library.mojo TheoremInfo -->

### Theorem names

A theorem name is a dotted name of snake_case components whose first
component is not `judgment` (Definition L-3a). `normalized_theorem_name`
turns a source's long name into its theorem name (Definition L-3b), as a
conversion names the theorems it adds.

<!-- api: src/judgment_shell/_ws_snapshots.mojo valid_theorem_name -->

<!-- api: src/judgment_store/theorem_library.mojo normalized_theorem_name -->

## OpenTheory articles

`Article.open` checks an OpenTheory article (version 6) into a private
temporary library and serves its theorems to a session as a `TheoremSource`;
`Article.write` and `write_article` write session theorems as one, verified
by reading it back. `LibraryChange.add_article` adds an article to a
library. Guides: [importing articles](../guides/importing-articles.md) and
[changing a library](../guides/changing.md#importing-from-an-article).

<!-- api: src/judgment_store/article_source.mojo Article -->

<!-- api: src/judgment_store/article_source.mojo write_article -->

<!-- api: src/judgment_store/article_source.mojo write_article_io -->

`Source` names an external theorem's origin; `ArticleLimits` bounds an
article read, and `ArticleInput` and `SeekableArticleInput` are the bounded
inputs of the article reader (ST6).

<!-- api: src/judgment_store/sources.mojo Source -->

<!-- api: src/judgment_store/article_limits.mojo ArticleLimits -->

<!-- api: src/judgment_store/article_input.mojo ArticleInput -->

<!-- api: src/judgment_store/article_input.mojo SeekableArticleInput -->

## Interpretations

An interpretation carries results of one `judgment_shell` session to
another over a common base snapshot (ST4.2,
Definition IN-1). `prepare_interpretation` checks a map of constants, type
constructors and literal kinds once; `transport_term`,
`transport_scoped_term` and `transport_type` translate syntax, which proves
nothing by itself; `reuse` translates a source theorem's derivation and
checks it in the target session, and `reuse_eliminated` and
`reuse_batch_eliminated` also eliminate ACU and rational conversions on the
way.

<!-- api: src/judgment_store/_dag_interpret_terms.mojo PreparedInterpretation -->

<!-- api: src/judgment_store/_dag_interpret_terms.mojo TypeImage -->

<!-- api: src/judgment_store/_dag_interpret_terms.mojo prepare_interpretation -->

<!-- api: src/judgment_store/_dag_interpret_terms.mojo transport_term -->

<!-- api: src/judgment_store/_dag_interpret_terms.mojo transport_scoped_term -->

<!-- api: src/judgment_store/_dag_interpret_terms.mojo transport_type -->

<!-- api: src/judgment_store/_dag_interpret_proofs.mojo reuse -->

<!-- api: src/judgment_store/_dag_interpret_proofs.mojo reuse_eliminated -->

<!-- api: src/judgment_store/_dag_interpret_proofs.mojo reuse_batch_eliminated -->
