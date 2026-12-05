# Verification and repository adoption

## Review only the changed behavior

Use the matching contract page to decide what must hold. Then choose evidence
from this table; do not create another copy of the design checklist.

| Changed behavior | Check |
|---|---|
| Closed alternatives, borrow lifetimes, unavailable copies | Compile valid use and reject invalid use with the expected diagnostic. |
| Constructors, transitions or algebraic operations | Check boundary inputs and the laws required by callers. |
| Result guards and method chains | Check accepted input, the intended rejection, skipped callbacks, error preservation and explicit recovery. |
| State combined with failure | Check the returned state/error shape and retained data; do not infer rollback. |
| Recursive traversal | Exercise empty, shared and deep inputs; state what establishes progress. |
| Resource lifecycle | Inject failure at acquisition, use and release; check cancellation, release counts and all reported errors. |
| Concurrent work | Check child draining, active-work and queue bounds, ordering/race policy and each claimed runtime profile. |
| Ownership or performance | Check relevant storage identities, copy/destructor counts and representative optimized benchmarks. |
| Public API or toolchain | Compile supported callers and examples with the locked compiler and dependencies. |

A negative compiler test must match the intended diagnostic and have a valid
counterpart; missing imports or syntax errors are not evidence. A failure test
must establish that execution reached the intended operation. Test observations
rather than transcribing the implementation. Small prose edits need no new
runtime tests; rerun affected examples when their source or API advice changes.

A source scan can find suspicious imports, but cannot prove purity or transitive
thread safety. A timing-only concurrency test is weak evidence: use runtime
controls, synchronization or counters. Review callbacks and foreign contracts
where the compiler has no proof. Record unsupported cases honestly.

For migrations, preserve representative observable behavior, replace one slice,
and remove its obsolete path. Check the final diff for duplicate mechanisms and
adapters without a removal condition. Report the checks actually run and any
material limits; compilation alone is not a semantic or performance proof.

## Pin and upgrade deliberately

Record the exact Mojo compiler and a tested `fp_mojo` commit from nightly in the
project's dependency configuration. Keep lockfiles and build fingerprints in
sync. Detached checkouts at verified nightly commits are valid; branch names
alone do not establish source identity. Do not silently substitute stable APIs,
fetch a moving branch on every build, or reuse artifacts from another toolchain.
Requalify the changed contracts before updating a dependency pin.

## Adopt the skill

Install this skill and `mojo-syntax`, or vendor reviewed copies where the agent
can read them. Add this instruction to the repository's existing agent guidance,
using real installed paths if named skills are unavailable:

```text
For Mojo library changes, apply $mojo-fp-development and $mojo-syntax.
Start with the selection table, adapt the linked example, read the contract
for each mechanism used, and run the checks appropriate to the change.
Record justified exceptions beside the affected contract.
```

Pin the skill revision so remote edits do not silently change project policy.
Link it from contributor instructions and connect checks to the existing CI
entry points; installing a SKILL.md does not enable CI automatically.

## Maintain this skill

Keep selection decisions in `SKILL.md`, implementation recipes in
`primitive-selection.md`, detailed rules in their contract page, and test
coverage and execution instructions in [the example catalog](../examples/README.md).
Use links for cross-cutting details. A short reminder next to a risky operation
is useful; a second full explanation will drift.

When adding advice, link a runnable local example or state that the case is not
qualified here. Keep examples focused and use public APIs. Verify local links,
imports, expected diagnostics and the catalog's coverage claims. Do not report
an example's passing output as conformance of an arbitrary library.
