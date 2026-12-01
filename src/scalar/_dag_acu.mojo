"""Associativity, commutativity, and unit laws proved by exhaustive class analysis over a proof-DAG session.

Each law (Theorem A-4: associativity, commutativity and the unit law of `+` and `*`) is proved under fixed operands
by splitting every operand over its class (G1: finite, Indeterminate, ComplexInfinity, directed; for `*` a finite
operand also on zero), then every pair of directed sums on whether their directions agree, and closing each leaf by
the field laws (G2), the class tables (G6a) and the conditional's branch law. Weakening is `_move_to`;
`_exists_elim` takes the witness's fix frame and the assumption's frame (the branch is discharged and generalized
there); generalizing over the operands is `discharge` over their fix frames.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import (
    conditional_branch_fast as _conditional_branch, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, disjunction_elim as _disjunction_elim, exists_elim as _exists_elim, move_to as _move_to, not_intro as _not_intro, step_part as _part,
)
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _FINITE, _INDET, _CINF, _DINF
from ._dag_carrier import _dag_one_nonzero, _dag_table
from ._dag_field import _finite_product, _left_unit, _nonzero_product, _zero_product
from ._dag_proofs import _DagProofs
from ._dag_x1 import _DagSyntax


@fieldwise_init
struct _Value(Copyable):
    # 0 finite; 1 Indeterminate; 2 ComplexInfinity; 3 directed;
    # 4 zero and 5 finite nonzero refine class 0 for multiplication.
    var tag: Int
    var term: DagExpr
    var data: DagExpr
    var facts: List[DagStep]
    var equation: DagStep

    def finite(self) -> Bool:
        return self.tag == 0 or self.tag == 4 or self.tag == 5


@fieldwise_init
struct _Comparison(ImplicitlyCopyable):
    var left: DagExpr
    var right: DagExpr
    var positive: Bool
    var proof: DagStep


def _equal_known(d: _DagSession, frame: DagFrame, left: DagExpr, right: DagExpr,
                 comparisons: List[_Comparison]) raises LibError -> Optional[DagStep]:
    var terms: List[DagExpr] = [left]
    var proofs: List[DagStep] = [d.eq_refl(frame, left)]
    var i = 0
    while i < len(terms):
        if terms[i].node() == right.node():
            return proofs[i]
        for edge in comparisons:
            if not edge.positive:
                continue
            var next = edge.right
            var proof = edge.proof
            if edge.right.node() == terms[i].node():
                next = edge.left
                proof = d.eq_sym(proof)
            elif edge.left.node() != terms[i].node():
                continue
            var seen = False
            for old in terms:
                seen = seen or old.node() == next.node()
            if not seen:
                terms.append(next)
                proofs.append(d.eq_trans(proofs[i], proof))
        i += 1
    return None


def _comparison(d: _DagSession, p: _DagProofs, frame: DagFrame, left: DagExpr, right: DagExpr,
                comparisons: List[_Comparison]) raises LibError -> Tuple[Bool, DagStep]:
    var equal = _equal_known(d, frame, left, right, comparisons)
    if equal:
        return (True, equal.value())
    for edge in comparisons:
        if edge.positive:
            continue
        if edge.left.node() == left.node() and edge.right.node() == right.node():
            return (False, edge.proof)
        if edge.left.node() == right.node() and edge.right.node() == left.node():
            var h = p.assume(d, frame, p.s.eq(left, right))
            var absurd = _contradiction_convertible(d, edge.proof, d.eq_sym(d.hypothesis(h)))
            return (False, _not_intro(d, h, absurd))
    raise LibError(LibErrorKind.SHAPE, "missing direction comparison in ACU recipe")


def _evaluate(d: _DagSession, p: _DagProofs, frame: DagFrame, op: Int, a: _Value, b: _Value,
              comparisons: List[_Comparison]) raises LibError -> _Value:
    var s = p.s.copy()
    var start = p.congr(d, frame, op, [a.equation, b.equation])
    var term = s.op(op, [a.term, b.term])
    if a.finite() and b.finite():
        var closure = p.g2(d, frame, 3 if op == _PLUS else 4, [a.term, b.term], [a.facts[0], b.facts[0]])
        if op == _PLUS:
            return _Value(0, term, term, [closure], start)
        if a.tag == 4 or b.tag == 4:
            var vanishes: DagStep
            if b.tag == 4:
                vanishes = _zero_product(d, p, frame, a.term, a.facts[0])
            else:
                vanishes = p.g2(d, frame, 10, [a.term, b.term], [a.facts[0], b.facts[0]])
                vanishes = d.eq_trans(vanishes, _zero_product(d, p, frame, b.term, b.facts[0]))
            var zero = s.op(_ZERO, [])
            return _Value(4, zero, zero, [p.g2(d, frame, 0, [], [])], d.eq_trans(start, vanishes))
        var nonzero = _nonzero_product(d, p, frame, a.term, b.term, a.facts[0], a.facts[1], b.facts[0], b.facts[1])
        return _Value(5, term, term, [closure, nonzero], start)
    var names: List[String] = ["finite", "indet", "cinf", "directed", "zero", "nonzero"]
    var name = String("plus" if op == _PLUS else "times", "_", names[a.tag], "_", names[b.tag])
    var arguments = List[DagExpr]()
    var facts = List[DagStep]()
    for value in [a.copy(), b.copy()]:
        if value.tag == 0 or value.tag == 3 or value.tag == 5:
            arguments.append(value.data)
            for fact in value.facts:
                facts.append(fact)
    var rule = _dag_table(d, p, frame, name, arguments)
    if len(facts):
        rule = d.imp_elim(rule, _conjunction(d, frame, facts))
    if op == _PLUS and a.tag == 3 and b.tag == 3:
        var comparison = _comparison(d, p, frame, a.term, b.term, comparisons)
        var ite = d.import_symbol(p.profile.name("ite"), [s.scalar])
        var conditional = _conditional_branch(d, frame, ite, d.fact(p.profile.name("choice")), s.scalar,
                                              comparison[0])
        for arg in [s.eq(a.term, b.term), a.term, s.op(_INDET, [])]:
            conditional = d.forall_elim(conditional, arg)
        rule = d.eq_trans(rule, d.imp_elim(conditional, comparison[1]))
    # Obtain table results from checked statements, never a second value table.
    var result = _part(rule, 1)
    var equation = d.eq_trans(start, rule)
    if result.node() == s.op(_INDET, []).node():
        return _Value(1, result, result, [], equation)
    if result.node() == s.op(_CINF, []).node():
        return _Value(2, result, result, [], equation)
    if op == _PLUS:
        if a.term.node() == result.node():
            return _Value(a.tag, result, a.data, a.facts.copy(), equation)
        return _Value(b.tag, result, b.data, b.facts.copy(), equation)
    var data = s.op(_TIMES, [a.data, b.data])
    var finite = _finite_product(d, p, frame, a.data, b.data, a.facts[0], b.facts[0])
    var nonzero = _nonzero_product(d, p, frame, a.data, b.data, a.facts[0], a.facts[1], b.facts[0], b.facts[1])
    return _Value(3, result, data, [finite, nonzero], equation)


def _dag_acu_goal(s: _DagSyntax, kind: Int, variables: List[DagExpr]) raises LibError -> DagExpr:
    """Law `kind % 3` (associativity, commutativity, unit) of `+` (kind < 3) or `*` at the operands."""
    var op = _PLUS if kind < 3 else _TIMES
    var law = kind % 3
    var a = variables[0]
    if law == 2:
        var unit = s.op(_ZERO if op == _PLUS else _ONE, [])
        return s.eq(s.op(op, [unit, a]), a)
    var b = variables[1]
    if law == 1:
        return s.eq(s.op(op, [a, b]), s.op(op, [b, a]))
    var c = variables[2]
    return s.eq(s.op(op, [s.op(op, [a, b]), c]), s.op(op, [a, s.op(op, [b, c])]))


def _acu_leaf(d: _DagSession, mut p: _DagProofs, frame: DagFrame, kind: Int, values: List[_Value],
              variables: List[DagExpr], comparisons: List[_Comparison]) raises LibError -> DagStep:
    var s = p.s.copy()
    var goal = _dag_acu_goal(s, kind, variables)
    for edge in comparisons:
        if not edge.positive:
            var equal = _equal_known(d, frame, edge.left, edge.right, comparisons)
            if equal:
                return d.false_elim(_contradiction_convertible(d, edge.proof, equal.value()), goal)
    var op = _PLUS if kind < 3 else _TIMES
    var law = kind % 3
    var all_finite = True
    var data = List[DagExpr]()
    var finite = List[DagStep]()
    for value in values:
        all_finite = all_finite and value.finite()
        data.append(value.term)
        if value.finite():
            finite.append(value.facts[0])
    if all_finite:
        var proof: DagStep
        if law == 2:
            proof = _left_unit(d, p, frame, op, data[0], finite[0])
        else:
            proof = p.g2(d, frame, (6 if op == _PLUS else 9) + law, data, finite)
        # Transport every representative back to the original variable.
        # A lambda for the entire law handles all repeated occurrences.
        for i in range(len(values)):
            var v = p.fix(d, frame, s.scalar, "operand")[1]
            var terms = data.copy()
            terms[i] = v
            var motive = dag_lambda(v, _dag_acu_goal(s, kind, terms))
            proof = d.eq_subst(motive, d.eq_sym(values[i].equation), proof)
            data[i] = variables[i]
        return proof
    var left: _Value
    var right: _Value
    if law == 2:
        var unit = s.op(_ZERO if op == _PLUS else _ONE, [])
        var facts: List[DagStep] = [p.g2(d, frame, 0 if op == _PLUS else 1, [], [])]
        if op == _TIMES:
            facts.append(_dag_one_nonzero(d, p, frame))
        var value = _Value(0 if op == _PLUS else 5, unit, unit, facts^, d.eq_refl(frame, unit))
        left = _evaluate(d, p, frame, op, value, values[0], comparisons)
        right = values[0].copy()
    elif law == 1:
        left = _evaluate(d, p, frame, op, values[0], values[1], comparisons)
        right = _evaluate(d, p, frame, op, values[1], values[0], comparisons)
    else:
        var ab = _evaluate(d, p, frame, op, values[0], values[1], comparisons)
        var bc = _evaluate(d, p, frame, op, values[1], values[2], comparisons)
        left = _evaluate(d, p, frame, op, ab, values[2], comparisons)
        right = _evaluate(d, p, frame, op, values[0], bc, comparisons)
    var middle: DagStep
    if left.term.node() == right.term.node():
        middle = d.eq_refl(frame, left.term)
    elif op == _PLUS:
        var equal = _equal_known(d, frame, left.term, right.term, comparisons)
        if not equal:
            raise LibError(LibErrorKind.SHAPE, "addition case did not close")
        middle = equal.value()
    else:
        data = []
        finite = []
        for value in values:
            data.append(value.data)
            finite.append(value.facts[0])
        var field: DagStep
        if law == 2:
            field = _left_unit(d, p, frame, _TIMES, data[0], finite[0])
        else:
            field = p.g2(d, frame, 9 + law, data, finite)
        middle = p.congr(d, frame, _DINF, [field])
    return d.eq_trans(d.eq_trans(left.equation, middle), d.eq_sym(right.equation))


def _acu_case_count(kind: Int) -> Int:
    var counts = [80, 17, 4, 125, 25, 5]
    return counts[kind]


def _dag_acu_proof(d: _DagSession, mut p: _DagProofs, kind: Int) raises LibError -> DagStep:
    """The closed law `kind` (Theorem A-4) at the base frame, by exhaustive class analysis.

    Args:
        d: The session, with the scalar foundation and no ACU operator for the law's operation yet.
        p: The adapter over the existing scalar profile.
        kind: 0–2 associativity, commutativity and the unit law of `+`; 3–5 of `*`.

    Returns:
        `∀x₀ … . law` at the base frame.

    Raises:
        LibError: `SHAPE` when the leaves are not exactly the recipe's cases; what the steps raise.
    """
    var s = p.s.copy()
    var root = d.base()
    var frame = root
    var frames = List[DagFrame]()
    var variables = List[DagExpr]()
    for i in range(3 - kind % 3):
        var fixed = p.fix(d, frame, s.scalar, String("x", i))
        frame = fixed[0]
        frames.append(frame)
        variables.append(fixed[1])
    var cases = _AcuCases(kind, 0)
    var proof = _class_split(d, p, cases, frame, variables, [])
    if cases.cursor != _acu_case_count(kind):
        raise LibError(LibErrorKind.SHAPE, String("ACU recipe ", kind, ": ", cases.cursor, " cases, not ",
                                                  _acu_case_count(kind)))
    var innermost_first = List[DagFrame]()
    for i in range(len(frames) - 1, -1, -1):
        innermost_first.append(frames[i])
    return d.discharge(_move_to(d, proof, frame), innermost_first)


def _direction_body(s: _DagSyntax, x: DagExpr, z: DagExpr) raises LibError -> DagExpr:
    # (finite z ∧ ¬(z = 0)) ∧ x = dinf(z): x is directed, with direction z.
    var valid = s.conj([s.op(_FINITE, [z]), s.not_(s.eq(z, s.op(_ZERO, [])))])
    return s.conj([valid, s.eq(x, s.op(_DINF, [z]))])


trait _ClassCases:
    """What `_class_split` needs of a recipe: whether a finite operand is also split on zero, and how a branch closes
    once every operand has its class."""

    def splits_zero(self) -> Bool:
        """Whether a finite operand is also split on zero.

        Returns:
            True for a recipe over `*`.
        """
        ...

    def looks_up_first(self) -> Bool:
        """Whether excluded middle is looked up before the class split rather than at the zero split.

        Returns:
            True for the recipe that has always looked it up first (distributivity).
        """
        ...

    def close(mut self, d: _DagSession, mut p: _DagProofs, frame: DagFrame, variables: List[DagExpr],
              values: List[_Value]) raises LibError -> DagStep:
        """Prove the goal in a branch at which every operand has its class.

        Args:
            d: The session.
            p: The adapter over the profile.
            frame: The branch's frame.
            variables: The fixed operands.
            values: Their classes, in operand order.

        Returns:
            The goal at the frame.

        Raises:
            LibError: What the steps raise.
        """
        ...


@fieldwise_init
struct _AcuCases(_ClassCases):
    # Law `kind`'s branches: every pair of directed sums is split on its directions; `cursor` counts the leaves.
    var kind: Int
    var cursor: Int

    def splits_zero(self) -> Bool:
        return self.kind >= 3

    def looks_up_first(self) -> Bool:
        return False

    def close(mut self, d: _DagSession, mut p: _DagProofs, frame: DagFrame, variables: List[DagExpr],
              values: List[_Value]) raises LibError -> DagStep:
        return _acu_directions(d, p, self.kind, frame, variables, values, [], 0, self.cursor)


struct _SplitFrame(Movable):
    var frame: DagFrame
    var values: List[_Value]
    var x: DagExpr
    var z_frame: DagFrame
    var z_term: DagExpr
    var body: DagExpr
    var exists: DagExpr
    var propositions: List[DagExpr]
    var first: Optional[DagFact]
    var branches: List[DagStep]
    var tag: Int
    var in_zero: Bool
    var zero_h: DagFrame
    var zero_iszero: DagExpr
    var zero_facts: List[DagStep]
    var zero_branches: List[DagStep]
    var zero_step: Int
    var cur_h: DagFrame
    var waiting_child: Bool
    var initialized: Bool

    def __init__(out self, frame: DagFrame, var values: List[_Value], placeholder: DagExpr):
        self.frame = frame
        self.values = values^
        self.x = placeholder
        self.z_frame = frame
        self.z_term = placeholder
        self.body = placeholder
        self.exists = placeholder
        self.propositions = List[DagExpr]()
        self.first = None
        self.branches = List[DagStep]()
        self.tag = 0
        self.in_zero = False
        self.zero_h = frame
        self.zero_iszero = placeholder
        self.zero_facts = List[DagStep]()
        self.zero_branches = List[DagStep]()
        self.zero_step = 0
        self.cur_h = frame
        self.waiting_child = False
        self.initialized = False


def _class_split[C: _ClassCases](d: _DagSession, mut p: _DagProofs, mut cases: C, frame: DagFrame,
                                 variables: List[DagExpr], values: List[_Value]) raises LibError -> DagStep:
    """Split the next unclassified operand over its class (G1), a finite one also on zero when the cases ask; close a
    branch at which every operand has its class by `cases.close`. Explicit stack (no recursion)."""
    var s = p.s.copy()
    var indet = s.op(_INDET, [])
    var cinf = s.op(_CINF, [])
    var zero = s.op(_ZERO, [])
    var stack = List[_SplitFrame]()
    stack.append(_SplitFrame(frame, values.copy(), zero))
    var returned = Optional[DagStep]()
    while len(stack) > 0:
        var top_idx = len(stack) - 1
        if stack[top_idx].waiting_child:
            var child_proof = returned.take()
            stack[top_idx].waiting_child = False
            if stack[top_idx].in_zero:
                var q = stack[top_idx].cur_h
                stack[top_idx].zero_branches.append(d.imp_intro(q, _move_to(d, child_proof, q)))
                if len(stack[top_idx].zero_branches) == 2:
                    var em_fact = (
                        stack[top_idx].first.value()
                        if stack[top_idx].first
                        else d.fact(p.profile.name("excluded_middle"))
                    )
                    var zh = stack[top_idx].zero_h
                    var em = d.use(zh, em_fact, [stack[top_idx].zero_iszero])
                    var proof = d.or_elim(em, stack[top_idx].zero_branches[0], stack[top_idx].zero_branches[1])
                    stack[top_idx].branches.append(d.imp_intro(zh, _move_to(d, proof, zh)))
                    stack[top_idx].in_zero = False
                    stack[top_idx].tag += 1
            else:
                var tag = stack[top_idx].tag
                var h = stack[top_idx].cur_h
                var proof = child_proof
                if tag == 3:
                    var ex = p.assume(d, stack[top_idx].frame, stack[top_idx].exists)
                    proof = _exists_elim(d, d.hypothesis(ex), stack[top_idx].z_frame, h, _move_to(d, proof, h))
                    proof = d.imp_intro(ex, proof)
                else:
                    proof = d.imp_intro(h, _move_to(d, proof, h))
                stack[top_idx].branches.append(proof)
                stack[top_idx].tag += 1
        if not stack[top_idx].initialized:
            var index = len(stack[top_idx].values)
            if index == len(variables):
                var leaf_frame = stack[top_idx].frame
                var leaf_values = stack[top_idx].values.copy()
                _ = stack.pop()
                returned = cases.close(d, p, leaf_frame, variables, leaf_values)
                continue
            var x = variables[index]
            var cur_frame = stack[top_idx].frame
            var finite = s.op(_FINITE, [x])
            var z = p.fix(d, cur_frame, s.scalar, "direction")
            var zt = z[1]
            var body = _direction_body(s, x, zt)
            var exists = s.quantify(False, [zt], body)
            stack[top_idx].x = x
            stack[top_idx].z_frame = z[0]
            stack[top_idx].z_term = zt
            stack[top_idx].body = body
            stack[top_idx].exists = exists
            stack[top_idx].propositions = [finite, s.eq(x, indet), s.eq(x, cinf), exists]
            if cases.looks_up_first():
                stack[top_idx].first = d.fact(p.profile.name("excluded_middle"))
            stack[top_idx].initialized = True
        if stack[top_idx].in_zero:
            var positive = stack[top_idx].zero_step == 0
            stack[top_idx].zero_step += 1
            var zh = stack[top_idx].zero_h
            var iszero = stack[top_idx].zero_iszero
            var x = stack[top_idx].x
            var q = p.assume(d, zh, iszero if positive else s.not_(iszero))
            var f = stack[top_idx].zero_facts.copy()
            var eq = d.eq_refl(q, x)
            var xt = x
            if positive:
                xt = zero
                f = [p.g2(d, q, 0, [], [])]
                eq = d.hypothesis(q)
            else:
                f.append(d.hypothesis(q))
            var nzvalues = stack[top_idx].values.copy()
            nzvalues.append(_Value(4 if positive else 5, xt, xt, f^, eq))
            stack[top_idx].cur_h = q
            stack[top_idx].waiting_child = True
            stack.append(_SplitFrame(q, nzvalues^, zero))
            continue
        if stack[top_idx].tag < 4:
            var tag = stack[top_idx].tag
            var x = stack[top_idx].x
            var zt = stack[top_idx].z_term
            var h = p.assume(
                d,
                stack[top_idx].z_frame if tag == 3 else stack[top_idx].frame,
                stack[top_idx].body if tag == 3 else stack[top_idx].propositions[tag],
            )
            var evidence = d.hypothesis(h)
            var data = zt if tag == 3 else x
            var term = s.op(_DINF, [zt]) if tag == 3 else indet if tag == 1 else cinf if tag == 2 else x
            var facts = List[DagStep]()
            var equation = evidence
            if tag == 0:
                facts.append(evidence)
                equation = d.eq_refl(h, x)
            elif tag == 3:
                facts.append(d.and_left(d.and_left(evidence)))
                facts.append(d.and_right(d.and_left(evidence)))
                equation = d.and_right(evidence)
            if tag == 0 and cases.splits_zero():
                stack[top_idx].in_zero = True
                stack[top_idx].zero_h = h
                stack[top_idx].zero_iszero = s.eq(x, zero)
                stack[top_idx].zero_facts = facts^
                stack[top_idx].zero_branches = List[DagStep]()
                stack[top_idx].zero_step = 0
                continue
            var next = stack[top_idx].values.copy()
            next.append(_Value(tag, term, data, facts^, equation))
            stack[top_idx].cur_h = h
            stack[top_idx].waiting_child = True
            stack.append(_SplitFrame(h, next^, zero))
            continue
        var classified = p.clause(d, stack[top_idx].frame, "G1", 0, 5, [stack[top_idx].x])
        var done = _disjunction_elim(d, classified, stack[top_idx].propositions, stack[top_idx].branches)
        _ = stack.pop()
        returned = done
    return returned.take()


struct _DirFrame(Movable):
    var frame: DagFrame
    var comparisons: List[_Comparison]
    var pair: Int
    var equation: DagExpr
    var branches: List[DagStep]
    var step: Int
    var cur_h: DagFrame
    var waiting_child: Bool

    def __init__(out self, frame: DagFrame, var comparisons: List[_Comparison], pair: Int, equation: DagExpr):
        self.frame = frame
        self.comparisons = comparisons^
        self.pair = pair
        self.equation = equation
        self.branches = List[DagStep]()
        self.step = 0
        self.cur_h = frame
        self.waiting_child = False


def _acu_directions(d: _DagSession, mut p: _DagProofs, kind: Int, frame: DagFrame, variables: List[DagExpr],
                    values: List[_Value], comparisons: List[_Comparison], pair: Int,
                    mut cursor: Int) raises LibError -> DagStep:
    var s = p.s.copy()
    var pairs = List[Tuple[Int, Int]]()
    if kind < 3:
        for i in range(len(values)):
            for j in range(i + 1, len(values)):
                if values[i].tag == 3 and values[j].tag == 3:
                    pairs.append((i, j))
    if pair == len(pairs):
        cursor += 1
        return _acu_leaf(d, p, frame, kind, values, variables, comparisons)
    var stack = List[_DirFrame]()
    var eq0 = s.eq(values[pairs[pair][0]].term, values[pairs[pair][1]].term)
    stack.append(_DirFrame(frame, comparisons.copy(), pair, eq0))
    var returned = Optional[DagStep]()
    while len(stack) > 0:
        var top_idx = len(stack) - 1
        if stack[top_idx].waiting_child:
            var child_proof = returned.take()
            stack[top_idx].waiting_child = False
            var h = stack[top_idx].cur_h
            stack[top_idx].branches.append(d.imp_intro(h, _move_to(d, child_proof, h)))
        if stack[top_idx].step < 2:
            var positive = stack[top_idx].step == 0
            stack[top_idx].step += 1
            var eq = stack[top_idx].equation
            var p_idx = stack[top_idx].pair
            var left = values[pairs[p_idx][0]].term
            var right = values[pairs[p_idx][1]].term
            var h = p.assume(d, stack[top_idx].frame, eq if positive else s.not_(eq))
            var next = stack[top_idx].comparisons.copy()
            next.append(_Comparison(left, right, positive, d.hypothesis(h)))
            stack[top_idx].cur_h = h
            stack[top_idx].waiting_child = True
            if p_idx + 1 == len(pairs):
                cursor += 1
                returned = _acu_leaf(d, p, h, kind, values, variables, next)
            else:
                var next_eq = s.eq(values[pairs[p_idx + 1][0]].term, values[pairs[p_idx + 1][1]].term)
                stack.append(_DirFrame(h, next^, p_idx + 1, next_eq))
            continue
        var em = d.use(stack[top_idx].frame, d.fact(p.profile.name("excluded_middle")), [stack[top_idx].equation])
        var done = d.or_elim(em, stack[top_idx].branches[0], stack[top_idx].branches[1])
        _ = stack.pop()
        returned = done
    return returned.take()
