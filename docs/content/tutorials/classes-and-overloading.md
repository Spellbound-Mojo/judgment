# 3.3 Specifications, overloading, and type classes

[Tutorial sequence](index.md) · Previous: [3.2 Define nonempty subset types](subset-types.md)

**Goal:** introduce constants by specification, declare overloaded symbols with
type-specific defining equations, define a `semigroup` type class with generic
instances, and prove theorems over sorted type parameters.

## Constant specifications and overloading

- **Constant specification (`s.specification`):** declares a constant `c`
  satisfying $\varphi(c)$ without exposing a concrete definition, given a
  checked witness of the form $\forall v.\; v = t \to \varphi(v)$. No axiom is
  added.
- **Overloaded constants (`s.overloaded` and `s.instance_definition`):**
  declares a polymorphic symbol (here `default`) with non-overlapping opaque
  defining equations at distinct types (`T` and `Prop`).

<!-- example: docs/examples/library/specifications.mojo -->

Overloaded instance definitions remain opaque to conversion so definitional
equality stays uniform; cite the returned equation fact (`at_t`) explicitly.

## Type classes, generic instances, and sorted polymorphism

A type class (`s.class_(name)`) packages overloaded operations with class
axioms. The example builds a `semigroup` class and proves a generic theorem
over it:

1. **Class declaration:** `semigroup` over type parameter `a`, overloaded
   binary operation `times : a → a → a`, and associativity
   $\forall x\,y\,z.\; (x \cdot y) \cdot z = x \cdot (y \cdot z)$.
2. **Ground instance:** prove `semigroup(N)` via `semigroup.intro()` and
   register it with `s.instance(N, semigroup, ...)`.
3. **Type-constructor instance:** define `times` on `list(g)` as `append`,
   prove `semigroup(list(f))` for arbitrary `f`, and register the generic
   instance on `list`. `s.of_class(list_(list_(N)), semigroup)` then derives
   membership for nested list types.
4. **Sorted polymorphism:** `proof.type_var("m", [semigroup])` constrains `m`
   to `semigroup`. Inside the proof, `s.of_class(m, semigroup)` and
   `semigroup.elim()` provide the class associativity law.
5. **Sort-checked instantiation:** instantiating `reassociate` at `list(N)`
   succeeds using the checked instance, whereas instantiating at `N → N` (which
   has no instance) fails with `KERNEL`.

<!-- example: docs/examples/library/classes.mojo -->

The resulting theorem `at_lists` records `append_assoc` in its axiom list:
instance derivations are checked kernel derivations rather than an unchecked
dispatch table.

## Exercise

In `classes`, how would `list_semigroup` change if it required the element type
`f` to be a `semigroup`?

<details markdown="1">
<summary>Answer</summary>

Declare `f = list_witness.type_var("f", [semigroup])` and pass `[[semigroup]]`
as the `sorts` argument to `s.instance(list_, sorts, semigroup, ...)`. Then
`list(N)` inherits `semigroup` from `N`, while `list(N → N)` is rejected.

</details>

**Next:** [3.4 Class hierarchies, parameterized subsets, and custom ACU](classes-and-acu.md).
