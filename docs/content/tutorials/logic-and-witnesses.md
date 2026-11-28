# 2.1 Negation, equivalence, and using witnesses

[Tutorial sequence](index.md) · Previous: [1.9 See what remains to prove](inspecting-progress.md)

**Goal:** prove contraposition and equivalence symmetry constructively, and
eliminate existential hypotheses with `obtain`.

## Negation and equivalence

- **Negation (`~P` or `not_(P)`):** defined constructively as $P \to \bot$.
  Calling `intro` on `~P` introduces `P` and sets the target to `False`. Given
  `nq : ~Q` and `q : Q`, `contradiction(nq, q)` derives `False`.
- **Equivalence (`iff(P, Q)`):** represents $(P \to Q) \land (Q \to P)$.
  `split()` on an equivalence goal creates `"forward"` and `"backward"`
  branches; `left(eqv)` and `right(eqv)` project the two directions from an
  equivalence fact.

The example proves contraposition, $(P \to Q) \to (\neg Q \to \neg P)$, and
equivalence symmetry, $(P \leftrightarrow Q) \to (Q \leftrightarrow P)$, with no
classical axioms:

<!-- example: docs/examples/library/logical_proofs.mojo -->

Because `~P` is `P → False`, `intro("hp")` assumes `P` and leaves `False`.
`proof.use(pq, using=[hp])` derives `Q`, and `proof.contradiction(nq, ...)`
closes `False`.

The core logic is constructive: double-negation elimination ($\neg\neg P \to P$)
is not derivable without a classical profile (as in [Part 4](scalar-basics.md)).

## Existential elimination (`obtain`)

In [Lesson 1.3](quantified-theorems.md), `witness(value)` proved an existential
goal. To eliminate an existential hypothesis `h : ∃x. P(x) ∧ Q(x)`, call
`proof.obtain(h, "w")`:

| Return value | Meaning |
|---|---|
| `w` (`Expr`) | Fresh arbitrary witness scoped to the current branch. |
| `hw` (`Fact`) | Checked evidence that `w` satisfies the existential body (`P(w) ∧ Q(w)`). |

<!-- example: docs/examples/library/obtaining_witnesses.mojo -->

The witness `w` is scoped to the branch and cannot escape into sibling branches
or outer frames. `proof.finish()` discharges both `w` and `hw` via constructive
existential elimination.

## Exercises

In `logical_proofs`, change `contraposition` to `implies(~~P, P)`. Can it be
proved using only `intro` and `contradiction`?

<details markdown="1">
<summary>Answer</summary>

No. Introducing `~~P` leaves the goal `P` rather than `False`. Constructive
logic derives `P → ~~P` and `(P → Q) → (~Q → ~P)`, but double-negation
elimination requires excluded middle.

</details>

In `obtaining_witnesses`, what happens if `proof.witness(w)` is called before
`proof.obtain(h, "w")`?

<details markdown="1">
<summary>Answer</summary>

No witness `w` is in scope yet; `obtain` introduces the scoped variable and its
checked property `P(w) ∧ Q(w)`.

</details>

**Next:** [2.2 Claims, abbreviations, and binders](structuring-proofs.md).
