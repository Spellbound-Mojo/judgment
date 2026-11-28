# 1.6 Reuse a theorem

[Tutorial sequence](index.md) · Previous: [1.5 Write an equality calculation](calculations.md)

**Goal:** prove conjunction symmetry via backward rule application (`apply`) of
a previously proved lemma.

## Defining and applying a reusable lemma

We first prove

$$
\forall L:\mathrm{Prop}.\;\forall R:\mathrm{Prop}.\;L \to R \to (L \land R)
$$

as a theorem `join`, then apply it backward to prove $(P \land Q) \to (Q \land P)$.

<!-- example: docs/examples/library/applying_theorems.mojo -->

## Backward chaining with `apply`

After `intro("pair")`, the goal is `Q & P`. Calling `proof.apply(conjunction)`
matches the conclusion `L ∧ R` against `Q ∧ P` (instantiating `L := Q`,
`R := P`) and spawns one subgoal per premise:

| Subgoal | Instantiated premise | Closed with |
|---|---|---|
| `premise_1`: `Q` | `L` | `right(h)` |
| `premise_2`: `P` | `R` | `left(h)` |

Subgoals can be solved in any order (the example solves `premise_2` first).
Calling `finish()` on the root proof handle checks the completed derivation.

You can pass the `Fact` returned by `finish()` directly or look it up later
with `s.fact("join")`. `apply` infers the proposition instantiations from the
goal; for APIs that require explicit type and term arguments, see
[Lesson 3.1](polymorphic-reuse.md).

## Exercise

In the `join` proof, replace `join.conjoin(left, right)` with
`join.conjoin(right, left)` while keeping the goal `Left & Right`. Does `exact`
accept it?

<details markdown="1">
<summary>Answer</summary>

No. `exact` checks syntactic/definitional match against the goal (`Left & Right`)
and does not infer commutativity of conjunction.

</details>

**Next:** [1.7 Define names and track assumptions](theories.md).
