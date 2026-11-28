# 4.5 Natural numbers, induction, and primitive recursion

[Tutorial sequence](index.md) · Previous: [4.4 Test conjectures numerically](scalar-numeric-filter.md)

**Goal:** construct the Peano natural numbers conservatively inside a classical
HOL session using `judgment_nat`, inspect `nat.induct`, and define a recursive
function (`double`) via `define_primrec`.

*(Direct-package Mojo only. Build once from the repository root with
`pixi run build-nat`.)*

## Conservative construction from classical HOL

Instead of postulating Peano axioms, `judgment_nat` constructs `nat`
conservatively from standard classical HOL principles (Hilbert choice
$\varepsilon$, function extensionality, and an infinite type `ind`), following
Isabelle/HOL and HOL Light:

1. `recognize(s, budget)` locates choice, function extensionality, and infinity
   by matching their exact logical statements rather than declaration names.
2. `build_nat(s, inputs, budget)` defines `nat.nat` as the smallest inductive
   subset of `ind`, defines `nat.zero` and `nat.suc`, and proves the Peano
   axioms, mathematical induction (`nat.induct`), and the primitive recursion
   combinator without adding axioms.
3. `build_arithmetic(s, nat, budget)` constructs checked addition,
   multiplication, order, and standard lemmas on `nat`.
4. `define_primrec(s, nat, name, base, step, budget)` defines a recursive
   function satisfying $f(0) = \text{base}$ and
   $f(\text{suc}(n)) = \text{step}(n, f(n))$, returning checked defining
   equations `zero_eq` and `suc_eq`.

## Primitive recursion example

The example builds a classical profile, constructs `nat` and its arithmetic
theorems, and defines $\mathrm{double}(0) = 0$,
$\mathrm{double}(\text{suc}(n)) = \text{suc}(\text{suc}(\mathrm{double}(n)))$:

<!-- example: docs/examples/nat/primrec.mojo -->

`Axioms in double.zero_eq: 2` confirms that the defining equations depend only
on the pre-existing classical profile axioms (`choice`, `infinity`, `funext`);
neither `build_nat` nor `define_primrec` introduces new axioms.

## Using induction and defining equations in proofs

- Cite `s.fact(nat.get(NatName.INDUCT).name)` to prove universal statements
  $\forall n:\text{nat}.\ P(n)$ from base and inductive steps.
- Cite `double.zero_eq` and `double.suc_eq` in `rw` or `calc` proofs (for
  example, to prove $\forall n.\ \mathrm{double}(n) = n + n$).

See [natural numbers theory](../theory/naturals.md) and the
[`judgment_nat` API reference](../reference/judgment_nat.md).

## Exercise

What `base` and `step` define $\mathrm{triple}(0) = 0$,
$\mathrm{triple}(\text{suc}(n)) = \text{suc}(\text{suc}(\text{suc}(\mathrm{triple}(n))))$?

<details markdown="1">
<summary>Answer</summary>

`base = zero` and `step = lambda_(n, lambda_(r, suc(suc(suc(r)))))`.

</details>

**Next:** [5.1 Transactions, snapshots, and forks](scoped-work.md).
