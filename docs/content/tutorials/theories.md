# 1.7 Define names and track assumptions

[Tutorial sequence](index.md) · Previous: [1.6 Reuse a theorem](reusing-theorems.md)

**Goal:** declare transparent and opaque definitions, unfold definitions
explicitly during conversion, register named theorems, and audit axiom
dependencies.

A `Session` maintains a current theory of declarations (types, constants,
definitions, axioms, and proved theorems). Each declaration extends the theory
under a fresh name.

## Transparent vs. opaque definitions

The example below defines two proposition constants equal to `True` (`s.true_()`):
one transparent to conversion and one opaque. It proves the transparent equation
by controlled unfolding and reflexivity, saves the opaque defining equation as
a theorem, and demonstrates expected kernel refusals when unfolding is omitted
or disallowed.

<!-- example: docs/examples/definitions.mojo -->

`s.define(name, body, transparent=...)` declares a closed constant and returns
a `Definition` with `.symbol()` and its checked defining `.equation()`.

`transparent` controls only whether conversion may unfold the symbol when
explicitly requested:

- `Visible` and `True` remain distinct expressions until unfolded.
- `change(truth == truth, unfold=[visible])` checks convertibility while
  unfolding only the definitions listed, leaving a reflexive goal for `rfl()`.
- Without `unfold=[visible]`, `change` fails because conversion unfolds no
  definitions by default.
- `Hidden` cannot be unfolded by conversion even if listed, though
  `hidden.equation()` still provides the checked equality `Hidden = True`.

See [three ways to compare expressions](../guides/concepts.md#three-ways-to-compare-expressions)
for the distinction between syntactic identity, conversion, and proved equality.

## Named theorems and lookup

`finish()` registers a theorem under its name, retrievable via `s.fact(name)`
(an undeclared name raises `NO_MATCH`; `s.find(prefix)` lists matching names).

## Premises, definitions, and axioms

| Construct | Contribution | Effect on finished theorems |
|---|---|---|
| `given` / `intro` | Local hypothesis | Discharged as an implication premise. |
| `s.define(...)` | Conservative constant with defining equation | No axiom added; defining equation is checked. |
| `s.axiom(...)` | Unproved closed proposition | Recorded in `axioms()` of every dependent theorem. |

`s.axiom(name, prop)` checks well-formedness and tracks provenance in the
dependency closure; the kernel does not check consistency of user axioms.

Inspect any `Fact` with:

- `fact.statement()` — the proved proposition;
- `fact.axioms()` — transitive axiom dependencies;
- `fact.admissions()` — explicitly admitted obligations (`admit`);
- `fact.format(details=True)` — statement together with dependencies.

For exploratory declarations that should not pollute the main theory, use
[transactions, snapshots, or forks](scoped-work.md). See also the
[API guide](../guides/api.md#theories-and-declarations) and
[`Session` reference](../library/reference/judgment_shell.md#proof-authoring).

## Exercise

Set `transparent=False` on `Visible`. How must the proof of `visible_is_true`
change?

<details markdown="1">
<summary>Answer</summary>

Conversion can no longer unfold `Visible`. Replace `change(..., unfold=[visible])`
and `rfl()` with `by_conv.exact(visible.equation())`.

</details>

**Next:** [1.8 Inspect and repair a proof](proof-debugging.md).
