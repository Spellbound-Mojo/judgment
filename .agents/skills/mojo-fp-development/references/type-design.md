# Types that enforce invariants

Choose representations so ordinary well-typed use preserves the contract. Every
claimed guarantee should name its source: the compiler, a representation's
construction rules, a runtime check, or a caller obligation.

## Closed alternatives and validated values

Use product types for facts that coexist and sum types for alternatives. A result
should carry either a successful value or a failure, rather than a status integer
plus optional success and error fields that permit contradictory combinations.
Use `Result`, `Optional`, `Choice`, or a domain-specific closed sum as appropriate.
Absence, invalid input, failure and cancellation are different outcomes.

Use [Result-based guardrails](guardrails-chaining.md) to validate values and
sequence dependent work. A successful runtime predicate does not itself refine
the static type; a validated representation needs constructors and operations
that preserve its invariant.

Parse and validate external input once at a boundary, then pass the validated
representation. Constructors must establish the invariant and every supported
mutator must preserve it. An underscore-prefixed field alone is not a proof that
invalid values cannot be constructed: check the language's actual access and
construction rules. If the invariant is conventional rather than enforced,
say so and validate at the necessary boundary.

Use distinct types for incompatible units, identifiers, capabilities and resource
states when mixing them would be an error. Use consuming operations for one-shot
transitions where the compiler can enforce them. A closed or consumed resource
must not retain a public operation that silently assumes it is still open.
Do not add `Copyable` to a unique capability merely to satisfy a convenience API.

## Exhaustive elimination

`fp.match` checks coverage of closed constructors at compile time. A guarded
clause may decline and therefore cannot provide coverage on its own. Prefer
explicit cases when adding a variant should force clients to make a decision.
Use a catch-all only when the same behavior is deliberately correct for every
remaining variant, including future ones; a catch-all removes that evolution
signal. Changes to a public closed sum can be breaking API changes.

Keep clauses pure when the match is part of the functional core. Supplying an
explicit borrowed context makes dependencies visible; it does not prove the
callback is pure. Exhaustiveness establishes coverage, not the correctness or
termination of each clause.

`fp.match` is a borrowing operation. Matching an inline `Choice`, `Result` or
`Optional` lends its stored payload. For `Node`, fields taken as stored follow
the documented copy/share behavior; evaluated recursive fields supply traversal
results. Use consuming operations such as `fold_owned`, `unwrap` or `take` when
ownership must leave the container. Exhaustive matching is not a universal
zero-copy consuming eliminator.

## Finite structural traversal

The supported `Node[F]` construction interface builds immutable values from
already-existing children. This produces finite acyclic structures with possible
sharing. Recursive positions are declared through the supported `Data` layer
forms, including `R`, `List[R]` and `Optional[R]`.

Prefer the supported structural matching or fold algorithms to hand-written
recursive pointer walking. The matching engine evaluates strict children on an
explicit stack. `Next` must choose a value of smaller height; the current
implementation checks that condition at runtime and aborts on a violation.
This guarantees progress of the traversal over supported finite structures,
assuming user callbacks themselves finish.

These guarantees have precise limits:

| Claim | What establishes it | What it does not establish |
|---|---|---|
| Every constructor is handled | Compile-time `fp.match` coverage | Correct results or total callbacks |
| Supported `Node` structure is finite and acyclic | Immutable construction from existing children | Validity of arbitrary pointer graphs or custom protocol implementations |
| Structural matching progresses | Strict-child traversal and decreasing-height `Next` check | Termination of loops, nested matches or general recursion inside clauses |
| Traversal avoids native recursive stack growth | The matching engine's explicit work stack | Constant heap use or unlimited capacity |
| Shared values cannot be structurally rewritten in place | Supported immutable node interface | Deep immutability of an opaque mutable handle stored as a payload |

For genuinely cyclic graphs, use an explicit graph representation and a traversal
with visited-state handling, bounded work and a stated progress condition. Do not
claim inductive guarantees for it. For unfolding, search, fixpoint iteration or
`tail_rec_m`, state the decreasing measure, finite bound, convergence assumptions
or cooperative cancellation policy. Stack safety alone does not prove termination.

## Algebraic contracts

State the laws a generic algorithm needs: associativity, identity, ordering,
equality, purity, termination or error accumulation. Test representative laws and
edge cases, including empty input, repeated/shared children and deep structures.
Custom implementations of protocols must satisfy the semantic laws, not only
compile with the expected methods.

A parallel regrouping of a reduction requires a lawful associative operation and
compatible observation order. Floating-point addition is not exactly associative;
choose and document a reproducibility or error contract. Memoization requires a
valid identity/key and a callback whose observations may safely be reused.

See [the executable type example](../examples/types_and_traversal.mojo) and
[the missing-case rejection](../examples/compile_fail/missing_case.mojo).
The API guarantees were checked against the upstream
[matching architecture](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/architecture/matching.md)
and [inductive tutorial](https://github.com/Spellbound-Mojo/fp_mojo/blob/7d9465af1b4df96a4a3244c955605d01a63a7de5/docs/content/tutorial/recursion.md).
Recheck these contracts when upgrading the pinned revision.
