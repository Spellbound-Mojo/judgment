# termbank reference

`termbank` provides the trusted storage primitives for the proof-DAG stack:
shared work budgets, storage error types, content hashing (`TERMBANK_FORMAT`,
`fnv1a64`, `mix64`, `combine`), SHA-256 digests, and the node id `TermId`.
The hash-consed proof-DAG tables, workspaces, and verified watermarks live in
the `termbank.dag` subpackage (DAG storage).

For typed expressions and proofs, start with the [API guide](../guides/api.md).

The public root API of `termbank`: every name `src/termbank/__init__.mojo`
exports, rendered from the sources' docstrings. The shared contracts are on the
termbank page and the DAG storage page.

## Ids

The id of a node (T1.1).

<!-- api: src/termbank/ids.mojo TermId -->

## Budgets and errors

Every input-dependent loop charges a `Budget` (G3); every failing storage call
raises a `BankError` (T1.1).

<!-- api: src/termbank/budget.mojo Budget -->

<!-- api: src/termbank/errors.mojo BankError -->

<!-- api: src/termbank/errors.mojo BankErrorKind -->

## Hashes and digests

The structural hash primitives, their versioned format (`TERMBANK_FORMAT`),
and SHA-256 hashing (T1.2).

<!-- api: src/termbank/hash.mojo TERMBANK_FORMAT -->

<!-- api: src/termbank/hash.mojo mix64 -->

<!-- api: src/termbank/hash.mojo combine -->

<!-- api: src/termbank/hash.mojo fnv1a64 -->

<!-- api: src/termbank/sha256.mojo Sha256 -->

<!-- api: src/termbank/sha256.mojo sha256 -->
