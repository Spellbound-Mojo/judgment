# Loading a library

This guide opens the current version of a proof-DAG library, rechecks its
proof rows with the stateless checker, opens a `Session` over its snapshot,
and imports or finds its theorems. See
[what a load lets you believe](concepts.md#what-a-load-lets-you-believe).

## The call

```text
var lib = Library.open(path)
var recheck = lib.recheck(budget, workers=1)
var snap = lib.snapshot(budget, workers=1)
var s = Session.open(snap)
```

- `Library.open(path, version=None)` opens the directory's `CURRENT` version
  (or an ancestor, by its manifest hash) and checks its manifest without
  reading a partition. A library written before format 2.2 is refused with
  `VERSION`, a missing directory with `MISSING_DEPENDENCY`, and a version
  that is not `CURRENT` or an ancestor of it with `FORMAT`.
- `lib.recheck(budget, workers)` loads every partition into a fresh bank over
  the library's profile and checks every row in parallel across `workers`
  threads; a row the checker refuses is `LIBRARY`
  ([re-checking](rechecking.md)).
- `lib.snapshot(budget, workers)` runs the same load and returns the bank as
  a `Snapshot` over the whole version for `Session.open(snap)`.
- `lib.profile_snapshot(budget)` returns a `Snapshot` holding only the core
  and the profile; a session opened over it imports individual theorems
  statement-only with `session.import_theorem(lib, name)` (or several with
  `import_theorems(lib, names)`), without loading the library. A
  statement-only import trusts the library version's producer for that
  statement ([what a load lets you believe](concepts.md#what-a-load-lets-you-believe)).

## Composing file operations with IO

`Library.open_io`, `create_io`, `is_current_io`, `snapshot_io`,
`profile_snapshot_io`, and `recheck_io` return deferred `fp_mojo`
`IO` actions. Constructing an action performs no file access. Run it with
`fp.effects.async_runtime.run`, or compose it with other IO actions.
`run` returns an outcome containing the value, typed `StoreError` failures,
or cancellation.

An open action without a version selects `CURRENT` when it runs. Actions
created from an opened library retain that library's version and manifest;
the partition bytes are read when the action runs. Load actions take an
owned `steps` allowance and optional `workers` count. They retain no
borrowed caller budget or session.

The synchronous methods above run the same implementations through IO and
restore the supplied budget before returning or raising. Catalogue methods
such as `find` and `theorems` operate on the already decoded manifest.
Statement-only session imports remain synchronous: their IO leaves return
owned manifest and declaration bytes, and the caller then mutates and
checks its own workspace. A live session or writer is never sent to a file
worker.

## Work and workers

The load checks the committed rows in chunks, in parallel, with
`judgment_core`'s stateless checker over the bank. Its result is the same
at every worker count (G1). The budget is charged for every byte and row
read, and a refusal or an exhausted budget leaves the caller's session and
the library unchanged (G9).

The manifest lists the partitions in load order. A load reads each one,
checks its file hash and its blocks' digests, commits its rows after the
earlier partitions' rows, then decides every theory and checks every row
before it seals the bank ([loading, for implementers](../format/loading.md)).
A file that the manifest names at several positions is loaded at each of
them. One upcoming partition is read and hashed while the current one is
processed. Blocks inflate and decode concurrently, then join in row order;
the prior partition's tag prefix is shared without copying the whole library.
Compressed and expanded block queues have byte bounds as well as worker
bounds. File descriptors stay pinned until every read has joined.

## Finding a theorem

Use `lib.theorems(under="")`, `lib.categories(under="")`, and `lib.find(key)`
to browse or look up theorems by human-readable name or canonical
`judgment.stmt.<hex>` statement identity. Once a session is opened over
`lib.snapshot(budget)`, `session.import_fact(name)` retrieves any theorem by
its library name or canonical statement name.

## Example

<!-- example: docs/examples/store/load_library.mojo -->

## See also

- [Publishing a library](publishing.md)
- [Re-checking a library](rechecking.md)
- [Changing a library](changing.md)
- [External claims](claims.md)
- [Proofs from Python](../../guides/python.md#read-a-published-library): reading
  a library through the prebuilt core
