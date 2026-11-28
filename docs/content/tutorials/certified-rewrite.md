# 5.10 Check a symbolic transformation

[Tutorial sequence](index.md) · Previous: [5.9 Transport theorems between theories with interpretations](theory-interpretations.md)

Suppose your application knows `a = b` and wants to replace `f(a)` with
`f(b)`. It can build the justification from checked rules, compare the
result with the equation it expected, and save the resulting conditional
theorem for later use. This example follows that whole path, including a
rejected replacement and a transaction that keeps only the results it
names.

You only need a type `A`, three constants of that type, and a function
`f: A → A`. No arithmetic profile or new axiom is needed. Read
[your first proof](first-proof.md) first if sessions and proofs are new
to you.

<!-- example: docs/examples/certified_rewrite.mojo -->

## Specify what the application wants checked

The application constructs the input `f(a)`, the candidate `f(b)`, and
the expected equation `f(a) = f(b)`. The guard `a = b` is an explicit
assumption: `s.assume(outer, guard, "ab")` extends the base frame with it
and returns the new frame. Frames are the contexts of session steps: the
base frame, a fixed variable, or an assumption.

An actual search engine would decide which replacement to propose. Here
that choice is fixed so the example can concentrate on the checking
boundary. The justification has three steps, each a checked rule:

1. `s.eq_refl(assumed, f)` proves `f = f` in the assumption's frame.
2. `s.hypothesis(assumed)` cites the available `a = b`.
3. `s.congruence` combines the function equality with the argument
   equality into `f(a) = f(b)`.

The resulting step proves precisely the expected equation, and its
`hypotheses()` list the one assumption it uses. Asking for the same
evidence to prove `f(a) = f(c)` is refused: `s.convert` changes a proved
proposition only to a definitionally equal one, and a valid derivation of
one result cannot satisfy a request for another.

## Inspect and preserve the condition

`s.imp_intro(assumed, checked)` discharges the assumption frame. The
statement becomes

$$
a = b \;\to\; f(a) = f(b).
$$

The new step has no outstanding hypotheses because the condition is now
in its proposition. It has not established `a = b`. The assertions check
both the proposition and the hypothesis lists.

`s.prove_step("rewrite_f", exported)` publishes the closed step as a named
theorem. Later, `s.use(context, theorem)` instantiates it, and its
`axioms()` list is empty: the derivation used no admitted mathematical
axiom. Its statement still needs the declared symbols and the logical
vocabulary; this check is not permission to move the theorem into an
unrelated session.

## Keep the result and use it again

The work runs inside `s.transaction()`. Committing it with
`tx.commit(expressions=[a, b, f], facts=[saved])` keeps the theorem and
returns replacement handles for exactly the expressions and facts named.
Every other handle made inside the transaction, including the old frames
and steps of the derivation, is stale after the commit. The application
therefore reads the retained expressions from the `Retained` result and
looks the theorem up by name; it does not reuse handles from inside the
transaction. `tx.discard()` would instead drop everything made inside.

The final `imp_elim` combines the retained theorem with evidence for
`a = b`. `lift_to` moves the instantiated theorem into the frame of a new
assumption, whose hypothesis supplies that evidence, so the resulting
equality still lists the assumption. In an application, the evidence
could instead be a theorem already checked in the session.

Use this pattern when an optimizer, simplifier, or solver proposes a
result: choose the expected claim, check the derivation, inspect its
conditions, and retain the evidence your caller needs.

**Next:** [5.11 Check a proof against a promised conclusion](checking-proofs.md).
