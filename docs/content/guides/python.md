# Proofs from Python

The `judgment` Python package calls the compiled [prebuilt core](prebuilt-core.md)
through `ctypes` on **Linux and macOS**. There is no Mojo extension build, no
per-script compilation, and startup takes about 30 ms.

It exposes the same facade as Mojo with matching names, defaults, and operators,
along with Python keyword arguments, arbitrary-precision `int`s, and
`fractions.Fraction` rationals.

!!! tip "Python tutorial track"
    Every core, Scalar, and Store lesson in the
    [Tutorials](../tutorials/index.md) includes a runnable Python version via
    the language toggle.

## Requirements

- **Platform:** **Linux (`x86_64`, `aarch64`, glibc 2.34+) or Apple Silicon macOS (`arm64`)**.
- **From PyPI (recommended for Python):** Python 3.10+ with `pip` or `uv` — `pip install judgment-prover` installs `import judgment`, the full Store-enabled `libjudgment_store`, and `judgment-fetch-mathlib` with no Pixi, no `PYTHONPATH`, and no `JUDGMENT_CORE`.
- **From `modular-community` (once merged):** `pixi add judgment` installs `libjudgment_store`, the Mojo client, and the Python package ready to import (`pixi run python my_proof.py`).
- **From a source checkout:** [Pixi](https://pixi.sh/latest/installation/) and a one-time core build of ~40–50 minutes on 4 cores (~10 GB RAM with 2 workers, or ~5 GB with `--jobs 1`), cached under `.cache/prebuilt-core/`. After that, Python starts in ~30 ms and calls straight into the shared library without compiling anything.

## 1. Install or build the core { #build-the-core-from-a-source-checkout }

### From PyPI (`pip` / `uv`)

```sh
pip install judgment-prover
python -c "import judgment; s = judgment.Session(); print(s.prop('P').format())"
```

### With Pixi (`modular-community`)

Once the `modular-community` pull request merges:

```sh
pixi add judgment
pixi run python -c "import judgment; s = judgment.Session(); print(s.prop('P').format())"
```

### From a source checkout

```sh
git clone https://github.com/Spellbound-Mojo/judgment.git
cd judgment
pixi install --locked
pixi run build-core
```

`pixi run build-core` builds the packages, compiles the 23 core shim parts, and
links `.cache/prebuilt-core/lib/libjudgment.so` (or `libjudgment.dylib` on macOS).
On a lower-memory machine, run
`pixi run build && pixi run python bindings/build_core.py --jobs 1`. Later runs
only recompile parts whose inputs changed.

If you also want binary libraries, OpenTheory articles, and theory
interpretations, build the Store variant (~3 extra minutes, reusing the compiled
default parts):

```sh
pixi run build-core-store
```

`import judgment` loads `libjudgment_store` automatically when it is up to date
(at least as new as `libjudgment` and matching the current Store packages).
Otherwise it falls back to `libjudgment`, and Store calls raise `JudgmentError`
with `LibErrorKind.UNSUPPORTED`.

## 2. Run your first Python proof

Put `bindings/python` on `PYTHONPATH` and run an example:

```sh
PYTHONPATH=bindings/python pixi run python docs/examples/python/first_proof.py
```

```text
Proved: (P and Q) implies (Q and P)
Remaining hypotheses: 0
```

Here is a short standalone script (`my_proof.py`) that proves a theorem and then
triggers a kernel refusal:

```python
from judgment import ErrorKind, JudgmentError, Session, implies

s = Session()
p, q = s.prop("P"), s.prop("Q")

proof = s.proof()
premise = proof.assume(p & q)
theorem = proof.finish(proof.conjoin(proof.right(premise), proof.left(premise)))
print(theorem.statement().same_as(implies(p & q, q & p)), theorem)

try:
    s.prop("P")
except JudgmentError as e:
    print(e.kind, e.kernel_kind == ErrorKind.NAME_CLASH, e)
```

```sh
PYTHONPATH=bindings/python pixi run python my_proof.py
```

```text
True ⊢ P ∧ Q → Q ∧ P
KERNEL True KERNEL(NAME_CLASH): the constant P: a constant named P is already declared
```

### Using your own system Python

Any compatible CPython on the same machine (3.13+ checked) can import `judgment`
by pointing `JUDGMENT_CORE` at the built shared library:

```sh
JUDGMENT_CORE=$PWD/.cache/prebuilt-core/lib/libjudgment.so \
  PYTHONPATH=bindings/python python3 my_proof.py
```

On macOS, point `JUDGMENT_CORE` at `libjudgment.dylib` (or
`libjudgment_store.dylib`). Keep the shared library in `.cache/prebuilt-core/lib/`
so it can find its Pixi Mojo runtime.

## 3. Binary libraries, OpenTheory, and theory interpretations

With `pixi run build-core-store` built, Python supports the synchronous Store API:
creating and updating binary libraries (`Library`, `LibraryChange`), reading and
writing OpenTheory v6 articles (`Article`, `write_article`), and transporting
checked proofs between theories (`TypeImage`, `prepare_interpretation`,
`transport_type`, `transport_term`, `reuse`).

See [Lesson 5.4: Save and reopen a binary library](../tutorials/saving-libraries.md),
[Lesson 5.7: Exchange proofs with OpenTheory](../tutorials/opentheory.md),
[Lesson 5.8: Verify an exported proof in Isabelle/HOL](../tutorials/verify-in-isabelle.md), and
[Lesson 5.9: Transport theorems with interpretations](../tutorials/theory-interpretations.md).

### Read a published library { #read-a-published-library }

The `load_library.py` example below reads a fixture library written by a small
Mojo helper binary:

```sh
pixi run build-core-store
pixi run mojo build -I build -I docs/examples/store bindings/python/tests/example_library.mojo -o .cache/example_library
.cache/example_library .cache/example-library
JUDGMENT_EXAMPLE_LIBRARY=.cache/example-library PYTHONPATH=bindings/python pixi run python docs/examples/python/store/load_library.py
```

### Run the client test suite

```sh
pixi run core-test
```

This builds or reuses both core variants, runs the Python and Mojo client tests,
and checks all Python documentation examples. If a shared library does not match
the generated client's ABI or generator hash, `import judgment` fails immediately
with an `ImportError` telling you what to rebuild.

## What differs from Mojo { #what-differs-from-mojo }

Most examples translate line for line, with a few Python-specific details to keep
in mind:

| Topic | Python behavior |
|---|---|
| **Errors** | Core refusals raise `JudgmentError(kind, kernel_kind, message)` (`str(e)` matches Mojo's `LibError`). Store catalog and publication refusals raise `StoreError(kind, message, offset)`. |
| **Expression equality** | `a == b` builds a HOL equation `Expr`, just like in Mojo. Expressions set `__hash__ = None` and raise `TypeError` on `bool(e)` to catch accidental `!=` or `if e:`. Use `a.same_as(b)` to compare handles. |
| **Exact numbers** | Arbitrary-precision integers are ordinary Python `int`s of any size; rationals are `fractions.Fraction` (plain `int`s are also accepted). `ComplexBall` exposes exact rational `real_mid`, `real_rad`, `imag_mid`, and `imag_rad`. |
| **Records and `Budget`** | Records (`ExactValue`, `ScalarAtom`, `TypeImage`, `TheoremInfo`, `Identity`, …) are plain value objects. `Budget(n)` updates `.remaining` in place on both success and failure. |
| **Overloads** | Overloaded Mojo methods map to one Python method that dispatches on runtime argument types. |
| **Memory and lifetimes** | Each `Session` owns a ~35 MB workspace, so reuse sessions instead of allocating thousands at once. Session-owned handles keep their `Session` alive automatically, and GC finalizers queue deferred frees safely without causing `BUSY`. |
| **Threads and `fork`** | `ctypes` releases the GIL during core calls, but each `Session`, object (`ScalarProfile`, `Library`, …), or `Budget` serves one call at a time (concurrent calls raise `BUSY`; non-raising accessors wait). Handles cannot be pickled, and processes forked after `import judgment` refuse calls; use `multiprocessing` with `"spawn"`. |

## Examples

Each program is the Python port of a Mojo example and prints exactly what
it prints.

### Check a proposed substitution, preserve its guard, and retain a reusable theorem

<!-- example: docs/examples/python/certified_rewrite.py -->

### Check a proof against its promised conclusion and reject a mismatch

<!-- example: docs/examples/python/checking_proofs.py -->

### Compare transparent and opaque definitions and save a proven equation

<!-- example: docs/examples/python/definitions.py -->

### Prove that a conjunction can be swapped without adding an axiom

<!-- example: docs/examples/python/first_proof.py -->

### Build a lambda and reuse a quantified theorem at different types

<!-- example: docs/examples/python/quantified_theorem.py -->

### Retain checked results across transactions, discard scratch work, and check out snapshots

<!-- example: docs/examples/python/scoped_work.py -->

### Define a singleton type using a proved nonemptiness witness

<!-- example: docs/examples/python/subset_type.py -->

### Recognize common Session errors and recover through the public API

<!-- example: docs/examples/python/troubleshooting.py -->

## Library examples

### Correct a supplied premise, then defer and recover the remaining goal

<!-- example: docs/examples/python/library/application_troubleshooting.py -->

### Use a theorem backward, proving its premises as independent subgoals

<!-- example: docs/examples/python/library/applying_theorems.py -->

### Rewrite beneath a quantifier through an explicit fresh-variable scope

<!-- example: docs/examples/python/library/binder_rewrites.py -->

### Prove a readable chain and discharge a step after writing the calculation

<!-- example: docs/examples/python/library/calculation_chains.py -->

### Restore an exploratory rewrite and retry at a different occurrence

<!-- example: docs/examples/python/library/checkpoint_retry.py -->

### Swap a disjunction by explicitly choosing what each case proves

<!-- example: docs/examples/python/library/choosing_disjuncts.py -->

### Declare a semigroup class, instances at a type and at list(α) by an instance definition, and use a theorem over a sorted parameter

<!-- example: docs/examples/python/library/classes.py -->

### Use a theorem parameter for a leading universal quantifier

<!-- example: docs/examples/python/library/compact_quantified_proof.py -->

### Replace a premise loop with one atomic, explicitly chosen tactic sequence

<!-- example: docs/examples/python/library/composable_application.py -->

### Compose explicit tactics and inspect their outcome

<!-- example: docs/examples/python/library/composed_tactics.py -->

### Keep conditional calculation steps and their required evidence explicit

<!-- example: docs/examples/python/library/conditional_calculations.py -->

### Use partial inverses in nested branches with a shared deferred claim

<!-- example: docs/examples/python/library/conditional_rewrites.py -->

### Define typed functions and unfold exactly the selected occurrence

<!-- example: docs/examples/python/library/definitions.py -->

### Use compact exact literals with an explicitly registered arithmetic profile

<!-- example: docs/examples/python/library/exact_arithmetic.py -->

### Separate deferred work from an explicitly labeled mathematical assumption

<!-- example: docs/examples/python/library/explicit_admission.py -->

### Prove conjunction commutativity with a small session-owned API

<!-- example: docs/examples/python/library/first_proof.py -->

### Seal a base theory snapshot, then open a new Session over it and import its declarations

<!-- example: docs/examples/python/library/imported_theory.py -->

### Inspect a deferred claim and recover it by name or exact goal identity

<!-- example: docs/examples/python/library/inspecting_proofs.py -->

### Develop a named intermediate claim independently of its continuation

<!-- example: docs/examples/python/library/intermediate_claims.py -->

### Name an expression inside a proof, then fold and unfold it explicitly

<!-- example: docs/examples/python/library/local_definitions.py -->

### Prove contraposition and equivalence symmetry with explicit logical steps

<!-- example: docs/examples/python/library/logical_proofs.py -->

### Select nested branches by stable names and literal path components

<!-- example: docs/examples/python/library/named_goals.py -->

### Use an existential fact through its scoped witness and checked property

<!-- example: docs/examples/python/library/obtaining_witnesses.py -->

### Mix direct evidence with named proof holes

<!-- example: docs/examples/python/library/partial_recipes.py -->

### Prove a common consequence in two independently scoped cases

<!-- example: docs/examples/python/library/proof_by_cases.py -->

### State quantified goals, introduce arbitrary variables, and supply witnesses

<!-- example: docs/examples/python/library/quantified_proof.py -->

### Open quantifiers and cases with one tactic, then finish each branch directly; name nested binders freshly

<!-- example: docs/examples/python/library/quantifier_tactics.py -->

### Prove an equality by stating each intermediate expression and its reason

<!-- example: docs/examples/python/library/quick_start_calculation.py -->

### Complete a goal-first proof by composing checked facts directly

<!-- example: docs/examples/python/library/quick_start_goal.py -->

### Prove a generic theorem once, then use it for a targeted rewrite

<!-- example: docs/examples/python/library/reusing_theorems.py -->

### Specify constants by a theorem, and define an overloaded constant at two types

<!-- example: docs/examples/python/library/specifications.py -->

### Construct a subset type from a proved nonemptiness witness

<!-- example: docs/examples/python/library/subset_types.py -->

### Describe a goal as data, propose two candidate programs, try both, and commit the one that solves

<!-- example: docs/examples/python/library/tactic_data.py -->

### Rewrite one occurrence in a nested expression using explicit evidence

<!-- example: docs/examples/python/library/targeted_rewrite.py -->

### Inspect a theorem application before selecting it

<!-- example: docs/examples/python/library/theorem_discovery.py -->

### Retain replacement results and discard temporary work explicitly

<!-- example: docs/examples/python/library/transactions.py -->

### State a generic theorem with typed parameters and rewrite an argument

<!-- example: docs/examples/python/library/typed_proof.py -->

### Compute literal polynomials while retaining their declared laws

<!-- example: docs/examples/python/library/polynomial_arithmetic.py -->

### Share one explicitly assumed rational base between two polynomial carriers

<!-- example: docs/examples/python/library/shared_polynomial_base.py -->

### Shared setup modules

`exact_arithmetic.py`, `polynomial_arithmetic.py` and
`shared_polynomial_base.py` import these modules:

<!-- source: docs/examples/python/library/exact_arithmetic_setup.py -->

<!-- source: docs/examples/python/library/ring_assumptions.py -->

<!-- source: docs/examples/python/library/polynomial_setup.py -->

## Exact numbers and Scalar

### Compute rational and polynomial literals under explicitly declared laws

Rationals are `int`s and `Fraction`s; integers of any size cross exactly.

<!-- example: docs/examples/python/arithmetic.py -->

`arithmetic.py` imports its teaching theory:

<!-- source: docs/examples/python/arithmetic_theory.py -->

### Build the Scalar profile and open a Scalar session

<!-- example: docs/examples/python/scalar/build_foundation.py -->

## The Store

### Read a published library, recheck it, and import a theorem into a session

The program reads the library that the Mojo example publishes; the
documentation gate publishes it and passes its path in
`JUDGMENT_EXAMPLE_LIBRARY`.

<!-- example: docs/examples/python/store/load_library.py -->
