# 3.4 Class hierarchies, parameterized subsets, and custom ACU

[Tutorial sequence](index.md) · Previous: [3.3 Specifications, overloading, and classes](classes-and-overloading.md)

**Goal:** layer classes with `superclass` and `class_relation`, define a
parameterized subset type via `SubsetBuilder`, and register a custom ACU
operator with the kernel's conversion engine.

## Hierarchies, generic subsets, and ACU operators

1. **Class hierarchies (`ClassBuilder.superclass`) and relations (`Session.class_relation`):**
   - `mon_b.superclass(semigroup)` makes `semigroup` a superclass of `monoid`;
     `monoid.intro()` requires both `semigroup(a)` and the monoid unit law, and
     every `monoid` instance implies `semigroup`.
   - `s.class_relation(monoid, pointed, fact)` registers a checked implication
     showing that every `monoid` also satisfies an independently declared class
     `pointed`.
2. **Parameterized subset types (`SubsetBuilder`):**
   - Calling `s.subset("IdentityFn")` without arguments opens a `SubsetBuilder`
     where type parameters (`sb.type_var("A")`) precede the predicate and
     nonemptiness witness. `id_subset.constructor()` yields a unary
     `TypeConstructor` (`IdentityFn(N)`, `IdentityFn(Prop)`, …) with zero
     axioms.
3. **Custom ACU operators (`Session.acu_operator`):**
   - Given a binary symbol `combine`, an optional unit `empty`, and checked
     associativity, commutativity, and left-unit facts, `s.acu_operator(...)`
     registers `combine` for canonical conversion so equalities such as
     `combine(x, combine(empty, y)) = combine(y, x)` close by `rfl()`.

<!-- example: docs/examples/library/classes_and_acu.mojo -->

The three law facts (`combine_assoc`, `combine_comm`, `combine_unit`) remain
recorded in `proved.axioms()` unless proved as theorems from prior definitions.

## Exercise

In `classes_and_acu`, pass `None` for the unit and unit-law arguments in
`s.acu_operator` (registering an AC operator without a unit). What happens to
`combine(x, y) == combine(y, x)` vs. `combine(x, combine(empty, y)) == combine(y, x)`?

<details markdown="1">
<summary>Answer</summary>

`combine(x, y) == combine(y, x)` still closes by `rfl()` under AC conversion,
while `combine(x, combine(empty, y)) == combine(y, x)` fails because `empty` is
no longer eliminated by conversion.

</details>

**Next:** [4.1 Compute exact arithmetic and polynomial literals](arithmetic.md).
