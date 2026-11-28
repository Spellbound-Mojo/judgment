# 2.3 Conditional rewrites and deferred calculations

[Tutorial sequence](index.md) · Previous: [2.2 Structure larger proofs](structuring-proofs.md)

**Goal:** apply conditional equality rules with explicit side conditions, defer
calculation steps as subgoals, and share a deferred lemma across branches.

## Conditional and deferred calculation steps

Given $f : A \to A$, $\forall t:A.\; D(t) \to f(t) = t$, $D(f(x))$, and
$D(x)$, we prove $f(f(x)) = x$ via

$$
f(f(x)) = f(x) = x
$$

using both immediate and deferred steps:

1. **Immediate conditional step (`chain.eq`):** supplies `using=law` and
   `premises=[inside]` inline; matching instantiates $t := f(x)$ and checks
   `inside : D(f(x))` immediately.
2. **Deferred calculation step (`chain.step`):** declares the next expression
   `to=x` and returns a `Proof` handle `cancel` for $f(x) = x$. Applying `law`
   backward spawns the side condition $D(x)$ as an explicit subgoal.

<!-- example: docs/examples/library/conditional_calculations.mojo -->

Even when `at_x : D(x)` is already in scope, `cancel.apply(law)` does not
discharge it implicitly. `domain.exact(at_x)` closes the obligation explicitly,
and `chain.finish()` verifies all step obligations before returning equality
evidence.

## Conditional rewrites across nested branches

In the next example, $f : A \to B$ has two partial left inverses: $g$ on domain
$D$ and $h$ on domain $E$. On either domain, $f(x) = f(y) \leftrightarrow x = y$.
Both backward directions use $x = y \to f(x) = f(y)$, which is introduced once
as a deferred `have` claim, while a host helper function drives both domain
branches via `rw(rule, using=[...])` (and `reverse=True`):

<!-- example: docs/examples/library/conditional_rewrites.mojo -->

- `proof.obligations()` reports every open and deferred branch by path
  (`[left, forward]`, `[right, backward]`, `[claim, same_inputs_same_image]`).
- Closing the `right` branch first does not renumber or shift paths in `left`.
- `cancel_on_domain` is ordinary Mojo/Python code driving checked `Proof`
  operations; user-defined helpers never extend the trusted base.

## Exercise

In `conditional_calculations`, pass `premises=[at_x]` instead of
`premises=[inside]` on the first `chain.eq` step. Why is it rejected?

<details markdown="1">
<summary>Answer</summary>

Proving $f(f(x)) = f(x)$ instantiates the law at $t = f(x)$, requiring
$D(f(x))$. `at_x` proves $D(x)$, which does not match.

</details>

**Next:** [2.4 Tactics, proof holes, and theorem discovery](tactics-and-automation.md).
