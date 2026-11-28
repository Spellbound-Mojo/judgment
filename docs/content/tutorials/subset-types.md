# 3.2 Define nonempty subset types

[Tutorial sequence](index.md) · Previous: [3.1 Instantiate polymorphic theorems](polymorphic-reuse.md)

Define `Singleton` from the propositions equal to `True`, then use the
generated theorem `abs(rep(s)) = s`. This demonstrates HOL's requirement
that a new type have at least one inhabitant.

The predicate is `P(p) = (p = True)`. Its witness is the proposition
`True` itself: reflexivity proves `True = True`. The program proves the
existential statement as a named theorem and passes that fact when
defining the type. It adds no new axiom.

<!-- example: docs/examples/subset_type.mojo -->

## Establish nonemptiness

`s.subset(name, predicate, inhabited)` needs a fact whose statement is
exactly `∃p:Prop. P(p)`. A checked element or a Boolean returned by a Mojo
function is not a substitute for that logical witness.

The theorem `singleton_exists` states `exists(p, p == truth)` as its goal.
`witness.witness(truth)` reduces the existential goal to the predicate at
the explicit witness, `True = True`, which `rfl` closes. `finish()` checks
the proof and declares the theorem, and the assertion confirms that it
rests on no axiom. Existential introduction is derived from the core's
definition of `∃`; it is not an additional primitive rule.

## Use the new type and its facts

The declaration creates the type, an abstraction function
`abs: Prop → Singleton`, and a representation function
`rep: Singleton → Prop`, named here `abs_singleton` and `rep_singleton`.
The returned `Subset` exposes them with `kind()`, `abstraction()`, and
`representation()`, applies them with `abstract` and `represent`, and
supplies two laws:

$$
\forall s:\mathrm{Singleton}.\;\mathrm{abs}(\mathrm{rep}(s))=s,
$$

$$
\forall p:\mathrm{Prop}.\;P(p)=
\bigl(\mathrm{rep}(\mathrm{abs}(p))=p\bigr).
$$

`abs_rep()` is the first and `rep_abs()` the second. The second equality
is between propositions. It only gives the familiar representation round
trip for a `p` satisfying the predicate. `abs` is total, but the law does
not say every arbitrary `p` belongs to the subset.

The program cites `abs_rep()`, instantiates it with `forall_elim` at
`abs(True)`, and asserts the exact resulting equation. These equations are
used as theorems; abstraction and representation do not disappear during
conversion.

The subset predicate constrains which values represent the new type. It
does not make the type depend on an arbitrary run-time term. See
[simple types and HOL compatibility](../architecture/why-hol.md) and
[type definitions, overloading, and classes](../theory/classes.md).

**Next:** [3.3 Specifications, overloading, and type classes](classes-and-overloading.md).
