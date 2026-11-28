"""Independent checks of H-2's constructor cases over a proof-DAG session (Scalar X8.1).

The checks reach the model only through the session's public rules: the carrier's type-definition law
`rep_abs`, the constructors' and operations' transparent definitions, and judgment_mathlib's statement-only roots
`scalar_x8_model_basis` (the pair projections and the four tags' distinctness) and `scalar_x8_direction_basis` (the
four axis directions' norms and distinctness).

- **Projections.** `rep(C z) = (tag, value)` for each constructor `C` is proved from `rep_abs` at the pair, the
  pair's membership being proved by ∃-introduction and the class condition's disjuncts; `Dir` keeps its norm-one
  premise, so a directed projection needs a proof that the direction has norm one. The selectors then give
  `fst (rep (C z)) = tag` and `snd (rep (C z)) = value`.
- **Tags.** The four tags are pairwise distinct, in both orders.
- **Cases.** An operation applied to constructors is unfolded by its definition's equation and walked bottom-up: a
  projection equation replaces its left side; a conditional (`scalar.model.ite` or `scalar.ite`) whose condition the
  facts decide is replaced by the selected branch, by a selection lemma proved from `classical.choice` and the
  conditional's transparent definition; any other proposition is simplified relative to the facts. An unknown
  condition stays unreduced. The result must be the expected value, and the case's proof must assume no `scalar.*`
  axiom.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Equality, EqualityWalker, Expr, Fact, Frame, PropositionDecision,
    Step, TermView, TypeExpr, Session, abstract_equality, apply_equalities, conjunct,
    contradiction, decide_proposition, exists, exists_intro, expr_type, fresh_name, implies,
    lambda_, move_to, not_intro, read_equality, reflexivity, simplify_proposition, transitive, view_at,
    walk_equalities,
)
from termbank import Budget
from scalar._dag_model_carrier import _DagModelCarrier
from scalar._dag_natives import _DagNatives
from scalar_tests.support.judgment_mathlib import JudgmentMathlib, judgment_mathlib_entities, root_name

comptime MODEL_BASIS = "scalar_x8_model_basis"
"""The root stating the pair projections and the tags' distinctness."""
comptime DIRECTION_BASIS = "scalar_x8_direction_basis"
"""The root stating the axis directions' norms and distinctness."""
comptime _BASIS_CONJUNCTS = 8
comptime _DIRECTION_CONJUNCTS = 10


def model_natives(m: JudgmentMathlib) raises -> _DagNatives:
    """The entities H-1 and H-2 read, by kind and theory-qualified name, with their names in the session; the Isabelle
    profile's own choice operation by its name."""
    return session_natives(m.session)


def session_natives(session: Session) raises -> _DagNatives:
    """`model_natives` over any session over judgment_mathlib: the statement-only one or the whole version's."""
    var natives = _DagNatives()
    var wanted: List[Tuple[String, String]] = [("type", "Nat.nat"), ("type", "Real.real"), ("type", "Complex.complex"),
                  ("type", "Product_Type.prod"), ("constant", "Groups.zero_class.zero"),
                  ("constant", "Groups.one_class.one"), ("constant", "Nat.Suc"),
                  ("constant", "Real_Vector_Spaces.norm_class.norm"), ("constant", "Product_Type.Pair"),
                  ("constant", "Product_Type.prod.fst"), ("constant", "Product_Type.prod.snd"),
                  ("constant", "Complex.complex.Re"), ("constant", "Complex.complex.Im"),
                  ("constant", "Complex.imaginary_unit"), ("constant", "Orderings.ord_class.less"),
                  ("constant", "Real_Vector_Spaces.of_real"), ("constant", "Rings.divide_class.divide"),
                  ("constant", "Groups.uminus_class.uminus"), ("constant", "Groups.plus_class.plus"),
                  ("constant", "Groups.times_class.times"), ("constant", "Fields.inverse_class.inverse"),
                  ("constant", "Transcendental.powr"), ("constant", "Transcendental.ln_class.ln"),
                  ("constant", "Transcendental.exp"), ("constant", "Transcendental.pi")]
    for entry in judgment_mathlib_entities(session, wanted):
        natives.add(entry[0], entry[1], entry[2])
    natives.add("constant", "classical.epsilon", "classical.epsilon")
    return natives^


def basis_roots() raises -> List[String]:
    """The library names of the two basis roots, `MODEL_BASIS` then `DIRECTION_BASIS`."""
    return [root_name(MODEL_BASIS), root_name(DIRECTION_BASIS)]


struct ModelCases(Movable):
    """The carrier's terms and the basis facts the case checks read."""

    var natives: _DagNatives
    var model: _DagModelCarrier
    var basis: Fact
    """`∀n z. fst (Pair n z) = n ∧ snd (Pair n z) = z ∧ ¬(0 = 1) ∧ … ∧ ¬(Suc 1 = Suc (Suc 1))`."""
    var directions: Fact
    """`‖1‖ = 1 ∧ ‖−1‖ = 1 ∧ ‖i‖ = 1 ∧ ‖−i‖ = 1 ∧` the six distinctions of `1, −1, i, −i`."""
    var scalar: TypeExpr
    var nat: TypeExpr
    var real: TypeExpr
    var complex: TypeExpr
    var axioms: List[String]
    """The axioms a case may rest on: those of the two basis facts and of `classical.choice` (statement-only basis
    facts are their own axioms, imported statements; rechecked ones rest on the library's axioms)."""
    var used: List[String]
    """The axioms the checked cases have rested on, each once."""

    def __init__(out self, d: Session, natives: _DagNatives, model: _DagModelCarrier, basis: Fact,
                 directions: Fact) raises LibError:
        self.natives = natives.copy()
        self.model = model.copy()
        self.basis = basis
        self.directions = directions
        self.scalar = model.subset.kind()
        self.nat = natives.type(d, "Nat.nat")
        self.real = natives.type(d, "Real.real")
        self.complex = natives.type(d, "Complex.complex")
        self.axioms = List[String]()
        for fact in [basis, directions, d.fact("classical.choice")]:
            for axiom in fact.axioms():
                if axiom not in self.axioms:
                    self.axioms.append(axiom)
        self.used = List[String]()

    def check(mut self, d: Session, frame: Frame, name: String, args: List[Expr], expected: Expr,
              equations: List[Equality], facts: List[Step], mut budget: Budget) raises -> Step:
        """`check_case`, whose proof must rest only on `axioms`; the axioms it rests on are recorded in `used`."""
        var proof = check_case(d, frame, self.natives, name, args, expected, equations, facts, budget)
        for axiom in proof.axioms():
            if axiom not in self.axioms:
                raise Error(String("model case ", name, " assumes ", axiom))
            if axiom not in self.used:
                self.used.append(axiom)
        return proof

    def native(self, d: Session, name: String, types: List[TypeExpr] = List[TypeExpr](),
               args: List[Expr] = List[Expr]()) raises LibError -> Expr:
        return self.natives.constant(d, name, types, args)

    def czero(self, d: Session) raises LibError -> Expr:
        return self.native(d, "Groups.zero_class.zero", [self.complex])

    def tag(self, d: Session, kind: Int) raises LibError -> Expr:
        """The tag of constructor `kind` (0 `Fin`, 1 `Dir`, 2 `ComplexInfinity`, 3 `Indeterminate`): `0`, `1`,
        `Suc 1`, `Suc (Suc 1)`."""
        if kind == 0:
            return self.native(d, "Groups.zero_class.zero", [self.nat])
        var n = self.native(d, "Groups.one_class.one", [self.nat])
        for _ in range(1, kind):
            n = self.native(d, "Nat.Suc", [], [n])
        return n

    def pair(self, d: Session, n: Expr, value: Expr) raises LibError -> Expr:
        return self.native(d, "Product_Type.Pair", [self.nat, self.complex], [n, value])

    def symbol(self, kind: Int) raises LibError -> Expr:
        """Constructor `kind`'s constant."""
        if kind == 0:
            return self.model.fin.symbol()
        if kind == 1:
            return self.model.dir.symbol()
        return self.model.cinf.symbol() if kind == 2 else self.model.indet.symbol()

    def constructor(self, kind: Int, z: Expr) raises LibError -> Expr:
        """`Fin z`, `Dir z`, `ComplexInfinity` or `Indeterminate`."""
        return self.symbol(kind).apply([z]) if kind < 2 else self.symbol(kind)

    def unit(self, d: Session, z: Expr) raises LibError -> Expr:
        """`‖z‖ = 1`."""
        var norm = self.native(d, "Real_Vector_Spaces.norm_class.norm", [self.complex], [z])
        return norm == self.native(d, "Groups.one_class.one", [self.real])

    def _directed(self, d: Session, n: Expr, value: Expr) raises LibError -> Expr:
        return (n == self.tag(d, 1)) & self.unit(d, value)

    def _exceptional(self, d: Session, n: Expr, value: Expr) raises LibError -> Expr:
        return ((n == self.tag(d, 2)) | (n == self.tag(d, 3))) & (value == self.czero(d))

    def _member(self, d: Session, n: Expr, value: Expr, pair: Expr) raises LibError -> Expr:
        # `Pair n value = pair ∧ (n = 0 ∨ (directed ∨ exceptional))`.
        var condition = (n == self.tag(d, 0)) | (self._directed(d, n, value) | self._exceptional(d, n, value))
        return (self.pair(d, n, value) == pair) & condition

    def representation(self, d: Session, frame: Frame, kind: Int, z: Expr,
                       unit: Optional[Step] = None) raises LibError -> Equality:
        """`rep (C z) = Pair tag value`, under `frame`: the value is `z` for `Fin` and `Dir`, else complex zero.

        Raises:
            LibError: `SHAPE` for `Dir` without `unit`, a proof of `‖z‖ = 1` under `frame`; `KERNEL` when `unit`
                proves something else.
        """
        var n = self.tag(d, kind)
        var value = z if kind < 2 else self.czero(d)
        var pair = self.pair(d, n, value)
        var classification: Step
        var zero_tag = n == self.tag(d, 0)
        var directed = self._directed(d, n, value)
        var exceptional = self._exceptional(d, n, value)
        if kind == 0:
            classification = d.or_left(d.eq_refl(frame, n), directed | exceptional)
        elif kind == 1:
            if not unit:
                raise LibError(LibErrorKind.SHAPE, "a directed projection needs a proof that the direction has norm one")
            var norm = move_to(d, unit.value(), frame)
            classification = d.or_right(zero_tag, d.or_left(d.and_intro(d.eq_refl(frame, n), norm), exceptional))
        else:
            var tags = d.or_left(d.eq_refl(frame, n), n == self.tag(d, 3)) if kind == 2 else d.or_right(
                n == self.tag(d, 2), d.eq_refl(frame, n))
            classification = d.or_right(zero_tag, d.or_right(directed, d.and_intro(tags, d.eq_refl(frame, value))))
        var evidence = d.and_intro(d.eq_refl(frame, pair), classification)
        # The membership `∃n' v. Pair n' v = pair ∧ condition(n', v)`, its coordinates fixed on one chain.
        var t = d.fix(frame, fresh_name(d, "tag"), self.nat)
        var v = d.fix(t[0], fresh_name(d, "value"), self.complex)
        var inner = exists_intro(d, frame, v[1], self._member(d, n, v[1], pair), value, evidence)
        var member = exists_intro(d, frame, t[1], exists(v[1], self._member(d, t[1], v[1], pair)), n, inner)
        # A type definition's law is cited, not used: closed, moved under the frame, then instantiated there.
        var law = d.forall_elim(move_to(d, d.cite(self.model.subset.rep_abs()), frame), pair)
        # Transport along the law by the identity motive (`eq_mp` reads only closed natural-deduction premises).
        var p = d.bound_var(fresh_name(d, "P"), d.prop_type())
        var represented = d.eq_subst(lambda_(p, p), law, member)
        var left = self.model.subset.representation().apply([self.constructor(kind, value)])
        return Equality(left, pair, d.convert(represented, left == pair, [self.symbol(kind)]))

    def projections(self, d: Session, frame: Frame, kind: Int, z: Expr,
                    unit: Optional[Step] = None) raises LibError -> List[Equality]:
        """`fst (rep (C z)) = tag` and `snd (rep (C z)) = value`, as `representation`."""
        var represented = self.representation(d, frame, kind, z, unit)
        var n = self.tag(d, kind)
        var value = z if kind < 2 else self.czero(d)
        var basis = d.use(frame, self.basis, [n, value])
        var result = List[Equality]()
        for i in range(2):
            var selector = self.native(d, "Product_Type.prod.fst" if i == 0 else "Product_Type.prod.snd",
                                       [self.nat, self.complex])
            var proof = d.congruence(d.eq_refl(frame, selector), [represented.proof])
            proof = d.eq_trans(proof, conjunct(d, basis, i, _BASIS_CONJUNCTS))
            result.append(Equality(selector.apply([represented.left]), n if i == 0 else value, proof))
        return result^

    def tag_facts(self, d: Session, frame: Frame) raises LibError -> List[Step]:
        """`¬(tag a = tag b)` for `a < b`, in the basis's order, then `¬(tag b = tag a)` in the same order."""
        var basis = d.use(frame, self.basis, [self.tag(d, 0), self.czero(d)])
        var result = List[Step]()
        for i in range(2, _BASIS_CONJUNCTS):
            result.append(conjunct(d, basis, i, _BASIS_CONJUNCTS))
        var count = 0
        for a in range(4):
            for b in range(a + 1, 4):
                var h = d.assume(frame, self.tag(d, b) == self.tag(d, a))
                var falsehood = contradiction(d, move_to(d, result[count], h), d.eq_sym(d.hypothesis(h)))
                result.append(not_intro(d, h, falsehood))
                count += 1
        return result^

    def neg(self, d: Session, z: Expr) raises LibError -> Expr:
        return self.native(d, "Groups.uminus_class.uminus", [self.complex], [z])

    def re(self, d: Session, z: Expr) raises LibError -> Expr:
        return self.native(d, "Complex.complex.Re", [], [z])

    def im(self, d: Session, z: Expr) raises LibError -> Expr:
        return self.native(d, "Complex.complex.Im", [], [z])

    def lt(self, d: Session, a: Expr, b: Expr) raises LibError -> Expr:
        return self.native(d, "Orderings.ord_class.less", [self.real], [a, b])

    def phase(self, d: Session, z: Expr) raises LibError -> Expr:
        """`z / ‖z‖`."""
        var norm = self.native(d, "Real_Vector_Spaces.norm_class.norm", [self.complex], [z])
        var embedded = self.native(d, "Real_Vector_Spaces.of_real", [self.complex], [norm])
        return self.native(d, "Rings.divide_class.divide", [self.complex], [z, embedded])

    def axes(self, d: Session) raises LibError -> List[Expr]:
        """`1`, `−1`, `i`, `−i`."""
        var one = self.native(d, "Groups.one_class.one", [self.complex])
        var imag = self.native(d, "Complex.imaginary_unit")
        return [one, self.neg(d, one), imag, self.neg(d, imag)]

    def axis_facts(self, d: Session, frame: Frame) raises LibError -> List[Step]:
        """`¬(a = b)` for the axes `a` before `b`, in the basis's order, then `¬(b = a)` in the same order."""
        var axes = self.axes(d)
        var directions = d.use(frame, self.directions)
        var result = List[Step]()
        for i in range(4, _DIRECTION_CONJUNCTS):
            result.append(conjunct(d, directions, i, _DIRECTION_CONJUNCTS))
        var count = 0
        for i in range(4):
            for j in range(i + 1, 4):
                var h = d.assume(frame, axes[j] == axes[i])
                var falsehood = contradiction(d, move_to(d, result[count], h), d.eq_sym(d.hypothesis(h)))
                result.append(not_intro(d, h, falsehood))
                count += 1
        return result^

    def distinct(self, d: Session, frame: Frame, x: Expr, y: Expr, left: Equality, right: Equality,
                 unequal: Step, value: Bool) raises LibError -> Step:
        """`¬(x = y)` from projections `sel (rep x) = a` and `sel (rep y) = b` (`sel` the value selector when `value`,
        else the tag selector) and `¬(a = b)`."""
        var h = d.assume(frame, x == y)
        var selector = self.native(d, "Product_Type.prod.snd" if value else "Product_Type.prod.fst",
                                   [self.nat, self.complex])
        var represented = d.congruence(d.eq_refl(h, self.model.subset.representation()), [d.hypothesis(h)])
        var selected = d.congruence(d.eq_refl(h, selector), [represented])
        var chain = d.eq_trans(d.eq_trans(d.eq_sym(move_to(d, left.proof, h)), selected), move_to(d, right.proof, h))
        return not_intro(d, h, contradiction(d, move_to(d, unequal, h), chain))

    def axis_units(self, d: Session, frame: Frame) raises LibError -> List[Step]:
        """`‖1‖ = 1`, `‖−1‖ = 1`, `‖i‖ = 1` and `‖−i‖ = 1`, under `frame`."""
        var directions = d.use(frame, self.directions)
        var result = List[Step]()
        for i in range(4):
            result.append(conjunct(d, directions, i, _DIRECTION_CONJUNCTS))
        return result^


def _select(d: Session, frame: Frame, natives: _DagNatives, head: Expr, alpha: TypeExpr, condition: Expr,
            yes: Expr, no: Expr, decision: PropositionDecision) raises LibError -> Equality:
    # `ite c a b = a` from a proof of `c` (or `= b` from one of `¬c`): with `Q = λz. (c → z = a) ∧ (¬c → z = b)`, the
    # selected branch satisfies `Q`, so `ε Q` does (`classical.choice`), and the decided disjunct of `Q (ε Q)` gives
    # `ε Q` as that branch; `ite`'s transparent definition is `λP x y. ε Q`.
    var z = d.bound_var(fresh_name(d, "z"), alpha)
    var q = lambda_(z, implies(condition, z == yes) & implies(~condition, z == no))
    var chosen = natives.constant(d, "classical.epsilon", [alpha], [q])
    var picked = yes if decision.positive else no
    var holds_yes = d.assume(frame, condition)
    var holds_no = d.assume(frame, ~condition)
    var left: Step
    var right: Step
    if decision.positive:
        left = d.imp_intro(holds_yes, d.eq_refl(holds_yes, yes))
        var absurd = contradiction(d, d.hypothesis(holds_no), move_to(d, decision.proof, holds_no))
        right = d.imp_intro(holds_no, d.false_elim(absurd, yes == no))
    else:
        var absurd = contradiction(d, move_to(d, decision.proof, holds_yes), d.hypothesis(holds_yes))
        left = d.imp_intro(holds_yes, d.false_elim(absurd, no == yes))
        right = d.imp_intro(holds_no, d.eq_refl(holds_no, no))
    var law = d.use(frame, d.fact("classical.choice"), [q, picked], [alpha])
    var satisfied = d.imp_elim(law, d.convert(d.and_intro(left, right), q.apply([picked])))
    satisfied = d.convert(satisfied, implies(condition, chosen == yes) & implies(~condition, chosen == no))
    var selected = d.imp_elim(d.and_left(satisfied) if decision.positive else d.and_right(satisfied), decision.proof)
    var term = head.apply([condition, yes, no])
    return Equality(term, picked, d.convert(selected, term == picked, [head]))


def _authored(d: Session, frame: Frame, e: Expr, mut budget: Budget) raises LibError -> Expr:
    # The same term with its logical layer authored as connectives (`∧`, `∨`, `→`, `¬`, `=`): a rewritten term is
    # an application of the core constants, which the natural-deduction rules do not read as connectives.
    var v = view_at(d, frame, e, budget)
    if v.kind() != TermView.APPLY:
        return e
    var head = view_at(d, frame, v.apply()[0], budget)
    if head.kind() != TermView.CONSTANT:
        return e
    var name = head.constant_name(budget)
    var args = v.apply()[1].copy()
    if name == "core.not" and len(args) == 1:
        return ~_authored(d, frame, args[0], budget)
    if name == "core.eq" and len(args) == 2:
        return args[0] == args[1]
    if len(args) != 2 or (name != "core.and" and name != "core.or" and name != "core.imp"):
        return e
    var left = _authored(d, frame, args[0], budget)
    var right = _authored(d, frame, args[1], budget)
    if name == "core.and":
        return left & right
    return left | right if name == "core.or" else implies(left, right)


struct _CaseReduction(EqualityWalker):
    """The model's case reduction policy: projection equations, decided conditionals, simplified propositions."""

    var natives: _DagNatives
    var equations: List[Equality]
    var facts: List[Step]

    def __init__(out self, natives: _DagNatives, equations: List[Equality], facts: List[Step]):
        self.natives = natives.copy()
        self.equations = equations.copy()
        self.facts = facts.copy()

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[
        Equality
    ]:
        try:
            budget.charge(UInt64(len(self.equations)) + 1)
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))
        for equation in self.equations:
            if term.node() == equation.left.node():
                return Equality(equation.left, equation.right, move_to(d, equation.proof, frame))
        return None

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        var result = apply_equalities(d, frame, function, arguments, budget)
        var head = view_at(d, frame, function.right, budget)
        if head.kind() == TermView.CONSTANT and len(arguments) == 3:
            var name = head.constant_name(budget)
            if name == "scalar.model.ite" or name == "scalar.ite":
                var condition = _authored(d, frame, arguments[0].right, budget)
                var decision = decide_proposition(d, frame, condition, self.facts, budget)
                if decision:
                    var alpha = head.constant()[1][0]
                    var selected = _select(d, frame, self.natives, function.right, alpha, condition,
                                           arguments[1].right, arguments[2].right, decision.value())
                    return transitive(d, result, selected)
                return result
        if expr_type(d, result.right, budget).same_as(d.prop_type()):
            var simplified = simplify_proposition(d, frame, _authored(d, frame, result.right, budget), self.facts,
                                                  budget)
            if simplified:
                return transitive(d, result, simplified.value())
        return result

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        return abstract_equality(d, inner, body)


def reduce_case(d: Session, frame: Frame, natives: _DagNatives, name: String, args: List[Expr],
                equations: List[Equality], facts: List[Step], mut budget: Budget) raises LibError -> Equality:
    """`scalar.<name>(args) = r` under `frame`, `r` the operation's definition unfolded at `args` and reduced by the
    case policy: projection `equations`, conditionals decided from `facts`, propositions simplified by them."""
    var symbol = d.import_symbol(String("scalar.", name))
    var unfolded = read_equality(move_to(d, d.definition_equation(symbol), frame))
    if len(args):
        var premises = List[Equality]()
        for a in args:
            premises.append(reflexivity(d, frame, a))
        unfolded = apply_equalities(d, frame, unfolded, premises, budget)
    var policy = _CaseReduction(natives, equations, facts)
    return transitive(d, unfolded, walk_equalities(d, frame, unfolded.right, policy, budget))


def check_case(d: Session, frame: Frame, natives: _DagNatives, name: String, args: List[Expr],
               expected: Expr, equations: List[Equality], facts: List[Step], mut budget: Budget) raises -> Step:
    """Check that `scalar.<name>(args)` reduces to `expected` (`reduce_case`), by a proof that assumes no `scalar.*`
    axiom; return the step concluding `scalar.<name>(args) = expected`."""
    var reduced = reduce_case(d, frame, natives, name, args, equations, facts, budget)
    var target = reduced.left == expected
    var proof: Step
    try:
        proof = d.convert(reduced.proof, target)
    except e:
        print("model case mismatch:", name)
        print("  reduced: ", reduced.right.format())
        print("  expected:", expected.format())
        raise e
    for axiom in proof.axioms():
        if axiom.startswith("scalar."):
            raise Error(String("model case ", name, " assumes ", axiom))
    return proof
