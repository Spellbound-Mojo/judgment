# 1.5 Write an equality calculation

[Tutorial sequence](index.md) · Previous: [1.4 Rewrite with a reason](rewriting.md)

**Goal:** prove transitivity of equality ($a = b \to b = c \to a = c$) using an
explicit equational chain (`calc`).

## Statement and example

$$
a = b = c.
$$

`proof.vars("a b c", A)` declares multiple term parameters of type `A` in one
call and returns them as a list. The two `given` hypotheses become implications
in the finished theorem (`a = b → b = c → a = c`).

<!-- example: docs/examples/library/quick_start_calculation.mojo -->

## Equational chains

`proof.calc(a)` starts a chain at `a`. Each `chain.eq(next, using=..., label=...)`
extends the chain to `next` using checked equality evidence; `label` is purely
for human-readable output.

| Call | Effect |
|---|---|
| `chain.finish()` | Produces checked evidence for the equality between the chain's endpoints under its active hypotheses. |
| `proof.exact(...)` | Closes the theorem's goal with that evidence. |
| `proof.finish()` | Verifies all obligations and registers the named theorem. |

The `[ab: checked]` and `[bc: checked]` lines confirm that each link was
checked relative to the active hypotheses; the resulting theorem retains `a = b`
and `b = c` as premises.

## Exercise

Change the second step to `chain.eq(c, using=ab, label="bc")`. Does the label
affect checking?

<details markdown="1">
<summary>Answer</summary>

No. The chain expects evidence for `b = c`, whereas `ab` proves `a = b`, so the
kernel rejects the step regardless of its label.

</details>

**Next:** [1.6 Reuse a theorem](reusing-theorems.md).
