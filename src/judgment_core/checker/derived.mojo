"""Derived rules of the construction engine, built only from checked rows.

`Derivations` emits, over a `Constructor`, the equality steps of the
deduction page that TD1.8's checked kinds do not yet cover: (Refl),
(Sym), (Trans), (Cong) and (Subst), at any frame and with any
hypotheses. No step is trusted: each is a closed *lemma*, a sequent row
whose locals are the engine's own, read by natural deduction as its
closure (Definition LC-21(1)), instantiated by `forall_elim` at the
step's terms and discharged by `imp_elim` with the step's premises.
Every row is checked like any other.

| Step | Lemma (sequent rows) | Closure |
|---|---|---|
| `eq_refl(t)` | `refl(a)` | `∀a. a = a` |
| `eq_sym(p)` | `sym(assume(a = b))` | `∀a b. a = b → b = a` |
| `eq_trans(p, q)` | `trans(assume(a = b), assume(b = c))` | `∀a b c. a = b → b = c → a = c` |
| `eq_apply(p, q̄)` | `appThm(assume(F = G), assume(X = Y))`, once per argument | `∀F G X Y. F = G → X = Y → F X = G Y` |
| `eq_subst(P, p, q)` | `eqMp(appThm(refl(P), assume(A = B)), assume(P A))` | `∀P A B. A = B → P A → P B` |

A lemma is made once per type and reused, for one `Constructor` and
its writer: keep one `Derivations` per engine, and drop it when the
bank's rows above a mark are discarded. A lemma lies at the engine's
chain, so a derived step's site is its premises' entry frame rebased to
the larger of their theory and the lemma's (Definition LC-9): Γ itself
when Γ's theory is the current one. Its quantifiers follow the
locals' binding depths (Definition Q-3), which the instantiation reads back;
its hypotheses are discharged in the closure's order, each by the first
premise whose conclusion is that hypothesis. A premise is a
natural-deduction row, or a sequent row without hypotheses and locals,
whose closure is its conclusion.

∃ is a transparent definition (K1.4), so (∃I) and (∃E) are derived too:
`exists_intro` proves `∀q. (∀x. P x → q) → q` by ∀E, →E, →I and ∀I and
`convert`s it to `∃x. P x` by unfolding `core.exists`; `exists_elim`
`convert`s the existential the other way, instantiates it at the branch's
conclusion, and discharges it with the branch generalized by →I and ∀I.

(ξ) is the checked kind `eq_abstract`, and `and_left` and `and_right`
the checked kinds of ∧; `Derivations` names them beside the derived
steps.
"""
from std.collections import Dict
from termbank import Budget

from ..checker_base import (
    DEP_LOCAL, NONE, dep_id, dep_tag, RULE_REFL, RULE_SYM, RULE_TRANS, RULE_APP_THM, RULE_ASSUME, RULE_EQ_MP,
    RULE_IMP_ELIM, RULE_FORALL_ELIM, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_EQ_ABSTRACT, RULE_FIRST_AUTHORING,
    RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_FORALL_INTRO, RULE_TRUTH, RULE_AND_INTRO, RULE_CONVERT, ENTRY_NONE,
)
from .construct import ConstructorWithError
from ..errors import ErrorKind, ConstructionFailure, _ErasedConstructionError
from .dag_view import DagCheckView


struct DerivationsWithError[Failure: ConstructionFailure = _ErasedConstructionError](Movable):
    """Derived equality steps over one constructor, caching lemmas once per type.

    Parameters:
        Failure: The associated constructor's error boundary.
    """

    var lemmas: Dict[Tuple[UInt8, UInt64], Int]
    """Lemma rows by rule and type."""

    def __init__(out self):
        """Start with no lemma."""
        self.lemmas = Dict[Tuple[UInt8, UInt64], Int]()

    # ------------------------------------------------------------------ plumbing

    @staticmethod
    def _row(mut c: ConstructorWithError[Self.Failure], rule: UInt8, ops: List[UInt64], mut budget: Budget) raises Self.Failure -> UInt32:
        # Commit a row at the fields its rule computes (natural-deduction rows at their site).
        return c.nd_row(rule, ops, budget)

    @staticmethod
    def _local(mut c: ConstructorWithError[Self.Failure], name: StaticString, type: UInt64, mut budget: Budget) raises Self.Failure -> Tuple[UInt64, UInt64]:
        # One of the engine's own locals, the same for the same name and type, and its term.
        var n = UInt64(c.w[].intern_bytes(name.as_bytes(), budget).index)
        var l = c.variable(n, type, budget)
        return (l, c.variable_term(l, budget))

    @staticmethod
    def _arrow(mut c: ConstructorWithError[Self.Failure], a: UInt64, b: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        var args: List[UInt64] = [a, b]
        return c.type_application(UInt64(c.core.arrow), Span(args), budget)

    @staticmethod
    def _eq(mut c: ConstructorWithError[Self.Failure], type: UInt64, a: UInt64, b: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        # eq[τ](a, b).
        var ty = Self._arrow(c, type, Self._arrow(c, type, UInt64(c.core.prop), budget), budget)
        var e = c.constant_term(UInt64(c.core.eq), ty, budget)
        return c.application(c.application(e, a, budget), b, budget)

    @staticmethod
    def _claim(c: ConstructorWithError[Self.Failure], p: UInt32) raises Self.Failure -> UInt32:
        # A premise's conclusion as natural deduction reads it (Definition LC-21(1)): a closed sequent's is its own.
        var v = DagCheckView(c.w[].view())
        if v.proof_rule(p) < RULE_FIRST_AUTHORING:
            if v.hset_count(v.proof_hyps(p)) != 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a derived step's sequent premise has hypotheses")
            var d = v.proof_deps(p)
            for i in range(Int(v.dset_count(d))):
                if dep_tag(v.dset_item(d, UInt32(i))) == DEP_LOCAL:
                    raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a derived step's sequent premise has free locals")
        return v.proof_conclusion(p)

    @staticmethod
    def _sides(c: ConstructorWithError[Self.Failure], phi: UInt32) raises Self.Failure -> Tuple[UInt32, UInt32, UInt32]:
        # The type and sides of an equation.
        var v = DagCheckView(c.w[].view())
        if v.node_head(phi) != c.core.eq or v.node_arity(phi) != 3:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a derived equality step's premise is not an equation")
        return (v.node_child(phi, 0), v.node_child(phi, 1), v.node_child(phi, 2))

    def _instance(mut self, mut c: ConstructorWithError[Self.Failure], lemma: UInt32, locals: List[UInt64], terms: List[UInt64],
                  premises: List[UInt32], mut budget: Budget) raises Self.Failure -> UInt32:
        # The lemma's closure instantiated by forall_elim, the local locals[i] at terms[i] in binding order, then
        # each hypothesis discharged by imp_elim with a premise concluding it.
        var v = DagCheckView(c.w[].view())
        var order = List[Int]()
        for i in range(len(locals)):
            order.append(i)
        for i in range(1, len(order)):
            var j = i
            while j > 0 and v.local_depth(UInt32(locals[order[j - 1]])) > v.local_depth(UInt32(locals[order[j]])):
                order.swap_elements(j - 1, j)
                j -= 1
        var row = lemma
        for i in order:
            var ops: List[UInt64] = [UInt64(row), terms[i]]
            row = Self._row(c, RULE_FORALL_ELIM, ops, budget)
        var used = List[Bool]()
        for _ in range(len(premises)):
            used.append(False)
        for _ in range(len(premises)):
            v = DagCheckView(c.w[].view())
            var phi = v.proof_conclusion(row)
            if v.node_head(phi) != c.core.imp or v.node_arity(phi) != 2:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a derived step's lemma has fewer hypotheses than premises")
            var a = v.node_child(phi, 0)
            var found = -1
            for k in range(len(premises)):
                if not used[k] and Self._claim(c, premises[k]) == a:
                    found = k
                    break
            if found < 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "no premise of a derived step concludes its lemma's hypothesis")
            used[found] = True
            var ops: List[UInt64] = [UInt64(row), UInt64(premises[found])]
            row = Self._row(c, RULE_IMP_ELIM, ops, budget)
        var w = DagCheckView(c.w[].view())
        var last = w.proof_conclusion(row)
        if w.node_head(last) == c.core.imp and len(premises) < Self._hyps(c, lemma):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a derived step's lemma has more hypotheses than premises")
        return row

    @staticmethod
    def _hyps(c: ConstructorWithError[Self.Failure], lemma: UInt32) raises Self.Failure -> Int:
        # The lemma's hypotheses: the antecedents of its closure.
        var v = DagCheckView(c.w[].view())
        return Int(v.hset_count(v.proof_hyps(lemma)))

    # ------------------------------------------------------------------ equality

    def eq_refl(mut self, mut c: ConstructorWithError[Self.Failure], term: UInt64, type: UInt64, mut budget: Budget) raises Self.Failure -> UInt32:
        """(Refl): `⊢ t = t`, a natural-deduction row.

        Args:
            c: The engine.
            term: `t`, a committed canonical term.
            type: Its type.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: What the engine raises.
        """
        var a = Self._local(c, "·judgment.derived.a", type, budget)
        var key = (RULE_REFL, type)
        var found = self.lemmas.get(key)
        var lemma: UInt32
        if found:
            lemma = UInt32(found.value())
        else:
            lemma = Self._row(c, RULE_REFL, [a[1]], budget)
            self.lemmas[key] = Int(lemma)
        return self._instance(c, lemma, [a[0]], [term], List[UInt32](), budget)

    def eq_sym(mut self, mut c: ConstructorWithError[Self.Failure], p: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(Sym): from `Γ ⊢ s = t`, `Γ ⊢ t = s`.

        Args:
            c: The engine.
            p: The premise.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: When the premise is not an equation; what the engine raises.
        """
        var e = Self._sides(c, Self._claim(c, p))
        var type = UInt64(e[0])
        var a = Self._local(c, "·judgment.derived.a", type, budget)
        var b = Self._local(c, "·judgment.derived.b", type, budget)
        var key = (RULE_SYM, type)
        var found = self.lemmas.get(key)
        var lemma: UInt32
        if found:
            lemma = UInt32(found.value())
        else:
            var h = Self._row(c, RULE_ASSUME, [Self._eq(c, type, a[1], b[1], budget)], budget)
            lemma = Self._row(c, RULE_SYM, [UInt64(h)], budget)
            self.lemmas[key] = Int(lemma)
        return self._instance(c, lemma, [a[0], b[0]], [UInt64(e[1]), UInt64(e[2])], [p], budget)

    def eq_trans(mut self, mut c: ConstructorWithError[Self.Failure], p: UInt32, q: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(Trans): from `Γ ⊢ s = t` and `Γ ⊢ t = u`, `Γ ⊢ s = u`.

        Args:
            c: The engine.
            p: The first premise.
            q: The second; its left side is `p`'s right side.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: When a premise is not an equation or the middle terms differ; what the engine raises.
        """
        var e = Self._sides(c, Self._claim(c, p))
        var f = Self._sides(c, Self._claim(c, q))
        if f[1] != e[2] or f[0] != e[0]:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "eq_trans: the middle terms differ")
        var type = UInt64(e[0])
        var a = Self._local(c, "·judgment.derived.a", type, budget)
        var b = Self._local(c, "·judgment.derived.b", type, budget)
        var d = Self._local(c, "·judgment.derived.c", type, budget)
        var key = (RULE_TRANS, type)
        var found = self.lemmas.get(key)
        var lemma: UInt32
        if found:
            lemma = UInt32(found.value())
        else:
            var h1 = Self._row(c, RULE_ASSUME, [Self._eq(c, type, a[1], b[1], budget)], budget)
            var h2 = Self._row(c, RULE_ASSUME, [Self._eq(c, type, b[1], d[1], budget)], budget)
            lemma = Self._row(c, RULE_TRANS, [UInt64(h1), UInt64(h2)], budget)
            self.lemmas[key] = Int(lemma)
        return self._instance(c, lemma, [a[0], b[0], d[0]], [UInt64(e[1]), UInt64(e[2]), UInt64(f[2])], [p, q], budget)

    def eq_apply(mut self, mut c: ConstructorWithError[Self.Failure], p: UInt32, arguments: List[UInt32], mut budget: Budget) raises Self.Failure -> UInt32:
        """(Cong): from `Γ ⊢ f = g` and `Γ ⊢ aᵢ = bᵢ`, `Γ ⊢ f(ā) = g(b̄)`, one argument at a time, with β.

        Args:
            c: The engine.
            p: The functions' equation.
            arguments: The arguments' equations, in order.
            budget: Charged.

        Returns:
            The row; `p` itself without arguments.

        Raises:
            Self.Failure: When a premise is not an equation or an argument's type is not the function's domain; what the
                engine raises.
        """
        var row = p
        for q in arguments:
            var e = Self._sides(c, Self._claim(c, row))
            var x = Self._sides(c, Self._claim(c, q))
            var v = DagCheckView(c.w[].view())
            var fun = e[0]
            if v.node_head(fun) != c.core.arrow or v.node_arity(fun) != 2 or v.node_child(fun, 0) != x[0]:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "eq_apply: an argument's type is not the function's domain")
            var sigma = UInt64(x[0])
            var tau = UInt64(fun)
            var f = Self._local(c, "·judgment.derived.F", tau, budget)
            var g = Self._local(c, "·judgment.derived.G", tau, budget)
            var a = Self._local(c, "·judgment.derived.a", sigma, budget)
            var b = Self._local(c, "·judgment.derived.b", sigma, budget)
            var key = (RULE_APP_THM, tau)
            var found = self.lemmas.get(key)
            var lemma: UInt32
            if found:
                lemma = UInt32(found.value())
            else:
                var h1 = Self._row(c, RULE_ASSUME, [Self._eq(c, tau, f[1], g[1], budget)], budget)
                var h2 = Self._row(c, RULE_ASSUME, [Self._eq(c, sigma, a[1], b[1], budget)], budget)
                lemma = Self._row(c, RULE_APP_THM, [UInt64(h1), UInt64(h2), 0], budget)
                self.lemmas[key] = Int(lemma)
            row = self._instance(c, lemma, [f[0], g[0], a[0], b[0]],
                                 [UInt64(e[1]), UInt64(e[2]), UInt64(x[1]), UInt64(x[2])], [row, q], budget)
        return row

    def eq_subst(mut self, mut c: ConstructorWithError[Self.Failure], predicate: UInt64, p: UInt32, q: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(Subst): from `P: τ → Prop`, `Γ ⊢ a = b` and `Γ ⊢ app(P, a)`, `Γ ⊢ app(P, b)`, with β.

        Args:
            c: The engine.
            predicate: `P`, a committed canonical term of type `τ → Prop`.
            p: The equation.
            q: `app(P, a)`'s row.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: When `p` is not an equation or `q` does not conclude `app(P, a)`; what the engine raises.
        """
        var e = Self._sides(c, Self._claim(c, p))
        var tau = UInt64(e[0])
        var pt = Self._arrow(c, tau, UInt64(c.core.prop), budget)
        var pv = Self._local(c, "·judgment.derived.P", pt, budget)
        var a = Self._local(c, "·judgment.derived.a", tau, budget)
        var b = Self._local(c, "·judgment.derived.b", tau, budget)
        var key = (RULE_EQ_MP, tau)
        var found = self.lemmas.get(key)
        var lemma: UInt32
        if found:
            lemma = UInt32(found.value())
        else:
            var h1 = Self._row(c, RULE_ASSUME, [Self._eq(c, tau, a[1], b[1], budget)], budget)
            var r = Self._row(c, RULE_REFL, [pv[1]], budget)
            var pab = Self._row(c, RULE_APP_THM, [UInt64(r), UInt64(h1), 0], budget)
            var h2 = Self._row(c, RULE_ASSUME, [c.application(pv[1], a[1], budget)], budget)
            lemma = Self._row(c, RULE_EQ_MP, [UInt64(pab), UInt64(h2)], budget)
            self.lemmas[key] = Int(lemma)
        return self._instance(c, lemma, [pv[0], a[0], b[0]], [predicate, UInt64(e[1]), UInt64(e[2])], [p, q], budget)

    # ------------------------------------------------------------------ connectives

    @staticmethod
    def and_left(mut c: ConstructorWithError[Self.Failure], p: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(∧E₁): from `Γ ⊢ A ∧ B`, `Γ ⊢ A`; the checked kind `and_left`.

        Args:
            c: The engine.
            p: The conjunction.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: What the engine raises.
        """
        return Self._row(c, RULE_AND_LEFT, [UInt64(p)], budget)

    @staticmethod
    def and_right(mut c: ConstructorWithError[Self.Failure], p: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(∧E₂): from `Γ ⊢ A ∧ B`, `Γ ⊢ B`; the checked kind `and_right`.

        Args:
            c: The engine.
            p: The conjunction.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: What the engine raises.
        """
        return Self._row(c, RULE_AND_RIGHT, [UInt64(p)], budget)

    @staticmethod
    def eq_abstract(mut c: ConstructorWithError[Self.Failure], local: UInt32, p: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """(ξ): from `Γ, x:τ ⊢ a = b`, `Γ ⊢ (λ:τ. abs_x a) = (λ:τ. abs_x b)`; the checked kind `eq_abstract`.

        Args:
            c: The engine.
            local: `x`, the innermost entry of `p`'s frame.
            p: The equation.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: What the engine raises.
        """
        return Self._row(c, RULE_EQ_ABSTRACT, [UInt64(local), UInt64(p)], budget)

    # ------------------------------------------------------------------ ∃

    @staticmethod
    def _at(mut c: ConstructorWithError[Self.Failure], frame: UInt32, p: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        # p at the entry frame `frame` below its site: itself when its site's entry frame is `frame`, else
        # and_left(and_intro(p, truth(frame))).
        var v = DagCheckView(c.w[].view())
        var f = v.proof_context(p)
        while f != 0 and v.ctx_entry_kind(f) == ENTRY_NONE:
            f = v.ctx_parent(f)
        if f == frame:
            return p
        var truth = Self._row(c, RULE_TRUTH, [UInt64(frame)], budget)
        return Self._row(c, RULE_AND_LEFT, [UInt64(Self._row(c, RULE_AND_INTRO, [UInt64(p), UInt64(truth)], budget))], budget)

    @staticmethod
    def _imp(mut c: ConstructorWithError[Self.Failure], a: UInt64, b: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        var prop = UInt64(c.core.prop)
        var ty = Self._arrow(c, prop, Self._arrow(c, prop, prop, budget), budget)
        var imp = c.constant_term(UInt64(c.core.imp), ty, budget)
        return c.application(c.application(imp, a, budget), b, budget)

    @staticmethod
    def _forall(mut c: ConstructorWithError[Self.Failure], local: UInt64, type: UInt64, body: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        # forall[τ](λ:τ. abs_local body).
        var prop = UInt64(c.core.prop)
        var all = c.constant_term(UInt64(c.core.forall_), Self._arrow(c, Self._arrow(c, type, prop, budget), prop, budget), budget)
        return c.application(all, c.abstraction(local, body, budget), budget)

    @staticmethod
    def _unfolded(mut c: ConstructorWithError[Self.Failure], type: UInt64, predicate: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        # ∀q. (∀x:τ. P x → q) → q, core.exists's body at P.
        var prop = UInt64(c.core.prop)
        var q = Self._local(c, "·judgment.derived.q", prop, budget)
        var x = Self._local(c, "·judgment.derived.x", type, budget)
        var px = c.application(predicate, x[1], budget)
        var inner = Self._forall(c, x[0], type, Self._imp(c, px, q[1], budget), budget)
        return Self._forall(c, q[0], prop, Self._imp(c, inner, q[1], budget), budget)

    @staticmethod
    def _exists(mut c: ConstructorWithError[Self.Failure], type: UInt64, predicate: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        # exists[τ](P).
        var prop = UInt64(c.core.prop)
        var ex = c.constant_term(UInt64(c.exists_head), Self._arrow(c, Self._arrow(c, type, prop, budget), prop, budget), budget)
        return c.application(ex, predicate, budget)

    @staticmethod
    def exists_intro(mut c: ConstructorWithError[Self.Failure], predicate: UInt64, type: UInt64, witness: UInt64, p: UInt32,
                     mut budget: Budget) raises Self.Failure -> UInt32:
        """(∃I), derived: from `Γ ⊢ P t`, `Γ ⊢ ∃x:τ. P x`.

        Off the premise's frame: fix `q`, assume `∀x. P x → q`, ∀E at `t`, →E with `p`, →I, ∀I `q`, then `convert`
        to `exists[τ](P)` by unfolding `core.exists`.

        Args:
            c: The engine.
            predicate: `P`, a committed canonical term of type `τ → Prop`.
            type: `τ`.
            witness: `t`.
            p: The proof of `app(P, t)`.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: What the engine raises; the checker's refusal when `p` does not conclude `app(P, t)`.
        """
        var prop = UInt64(c.core.prop)
        var v = DagCheckView(c.w[].view())
        var parent = v.proof_context(p)
        var qn = UInt64(c.w[].intern_bytes("·judgment.derived.q".as_bytes(), budget).index)
        var qf = c.nd_fix(parent, qn, prop, budget)
        var qt = c.variable_term(UInt64(qf[0]), budget)
        var x = Self._local(c, "·judgment.derived.x", type, budget)
        var all_x = Self._forall(c, x[0], type, Self._imp(c, c.application(predicate, x[1], budget), qt, budget), budget)
        var af = c.nd_assume(qf[1], all_x, budget)
        var h = Self._row(c, RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], budget)
        var inst = Self._row(c, RULE_FORALL_ELIM, [UInt64(h), witness], budget)
        var q = Self._row(c, RULE_IMP_ELIM, [UInt64(inst), UInt64(p)], budget)
        var discharged = Self._row(c, RULE_IMP_INTRO, [UInt64(af), UInt64(Self._at(c, af, q, budget))], budget)
        var general = Self._row(c, RULE_FORALL_INTRO, [UInt64(qf[0]), UInt64(Self._at(c, qf[1], discharged, budget))], budget)
        var ex = Self._exists(c, type, predicate, budget)
        var decl = DagCheckView(c.w[].view()).head_decl(c.exists_head)
        return Self._row(c, RULE_CONVERT, [UInt64(general), ex, 1, UInt64(decl)], budget)

    @staticmethod
    def exists_elim(mut c: ConstructorWithError[Self.Failure], existence: UInt32, local: UInt32, h: UInt32, branch: UInt32,
                    mut budget: Budget) raises Self.Failure -> UInt32:
        """(∃E), derived: from `Γ ⊢ ∃x:τ. P x` and `Γ, x:τ, h: P x ⊢ C`, with `x` not in `C`, `Γ ⊢ C`.

        `convert`s the existential to `∀q. (∀x. P x → q) → q`, instantiates it at `C`, and discharges it with
        `∀x. P x → C`, the branch by →I `h` and ∀I `x`.

        Args:
            c: The engine.
            existence: The proof of `exists[τ](P)`.
            local: `x`, whose fix frame is `h`'s parent.
            h: The assume frame of `app(P, x)`.
            branch: The proof of `C` at `h`.
            budget: Charged.

        Returns:
            The row.

        Raises:
            Self.Failure: When `existence` is not an existential; what the engine raises; the checker's refusal when `x`
                occurs in `C` or `h` is not `P x`.
        """
        var v = DagCheckView(c.w[].view())
        var ex = Self._claim(c, existence)
        if v.node_head(ex) != c.exists_head or v.node_arity(ex) != 2:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "exists_elim: the premise is not an existential")
        var type = UInt64(v.node_child(ex, 0))
        var predicate = UInt64(v.node_child(ex, 1))
        var conclusion = UInt64(v.proof_conclusion(branch))
        var decl = v.head_decl(c.exists_head)
        var unfolded = Self._unfolded(c, type, predicate, budget)
        var conv = Self._row(c, RULE_CONVERT, [UInt64(existence), unfolded, 1, UInt64(decl)], budget)
        var inst = Self._row(c, RULE_FORALL_ELIM, [UInt64(conv), conclusion], budget)
        var branch_case = Self._row(c, RULE_IMP_INTRO, [UInt64(h), UInt64(Self._at(c, h, branch, budget))], budget)
        var x_frame = DagCheckView(c.w[].view()).local_frame(local)
        var general = Self._row(c, RULE_FORALL_INTRO, [UInt64(local), UInt64(Self._at(c, x_frame, branch_case, budget))], budget)
        return Self._row(c, RULE_IMP_ELIM, [UInt64(inst), UInt64(general)], budget)


comptime Derivations = DerivationsWithError[]
"""Derived steps over the default construction boundary."""
