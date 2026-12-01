"""The theory pass: the declaration and theory rows of a range (KC1.11; Definition LC-12).

`check_theory` visits the declaration and theory rows of a range that
starts at the theory mark, in commit order, and returns a `THEORY`
verdict over it; the first refusal stops the pass. `check_declaration`
checks each declaration under LC-12's local and global conditions, per
form as K1.3 and K2.6 to K2.9 state them: `sorts.mojo` checks instances,
class relations and merges (K2.8), `overloading.mojo` the overloading
condition of every defining declaration (K2.7, Lemma Y-3b), and
`literal_kinds.mojo` literal kinds. Overloading end sets are computed per
pass and cached, not published as snapshot entries.

A declaration's segment predecessor and its segment's base must be in its
parent, and its names fresh in its segment: a part's name (`abs`, `rep`, a
specification's constants) is no earlier declaration's or part's and none
of its declaration's other parts'. Its terms are read *before* it: in its
parent with its segment counted up to the declaration before it, so the
logic core, whose declarations all have the empty theory as their parent
(`core_prefix`), is checked like any other segment. A `Proven`
declaration's parameters may be in any order (key form, Definition I-5);
the canonical closure of its proof row's sequent (Definition Q-3d) is its statement, the proof's
home is before it, and each of its sort hypotheses is witnessed in the
parent (Definition Y-13), else `SIDE_CONDITION`. A natural-deduction proof
row is read as its conclusion, so it must have no hypothesis and no local
(Definition LC-21(2)).

An ACU declaration at a class (K2.9) is checked like any other: its
carrier is a whole sorted type variable `α^S`, it covers an instance whose
type at the carrier has the sort `S` (`_acu_covers`), and a canonical
instance declaration or a join enlarges the signature theory to the least
fixed point of Definition Y-15a (`_closure`). Refused `UNSUPPORTED`: a
`Fact` declaration or any other form the pass does not cover, and a
theory row that joins segments not on one chain and holds an instance
definition (paths across the segments are not re-reduced).

**Theories.** A theory row is valid when each of its segments' bases is
included in it. A row that joins theories no single declaration's
after-theory includes is rechecked for acyclic class relations and
coregularity (`sorts.check_merge`, Lemma Y-4f). Its signature theory
(TD1.6, "Signature answers") is the row itself, or a theory row below it
that the producer interned, else `MISMATCH` (a lookup miss). A theory
below the root, inside the logic core's own segment, gets no `SIGNATURE`
answer: no sequent lives there. Each declaration is read in its parent's
signature theory. The pass reads the view as a producer does
(`DagCheckView.producing`), with the root theory's signature where no
answer says otherwise, and the signature answers it decides go into the
view's pending answers, where its later rows read them.

*Invariant:* a `THEORY` verdict holds, for each row that is its own
signature theory, every non-empty `ACU_OPERATORS` answer; the checker
reads a missing answer for a published signature as "no ACU operator"
(`DagCheckView._sig_answer`) and fails closed (`UNREADY`) for an
unpublished one.
"""
from std.collections import Dict
from std.memory import Pointer

from fp.adt import GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    ANSWER_ACU_OPERATORS, ANSWER_BINDING, ANSWER_CARRIER, ANSWER_SIGNATURE, AnswerRow, DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_LITERAL_KIND,
    DECL_OVERLOADED_CONSTANT, DECL_CLASS, DECL_SPECIFICATION, DECL_TYPE_DEFINITION, DECL_INSTANCE_DEFINITION,
    DECL_INSTANCE, DECL_CLASS_RELATION, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DagView, DeclId, FactRow, PoolId, SegId, TheoryId, VERDICT_THEORY, Verdict,
)

from ..checker_base import (
    CheckFail, DEP_HYP, DEP_LOCAL, DEP_SORT, DETAIL_ADMISSIBLE, DETAIL_SORTS, DETAIL_PREMISE, DETAIL_CHUNK, DETAIL_CONCLUSION, DETAIL_DECL_FORM, DETAIL_FREE_LOCALS,
    DETAIL_HOME, DETAIL_LOOKUP_MISS, DETAIL_NOT_CANONICAL, DETAIL_NOT_PROP, DETAIL_SCRATCH, DETAIL_SIGNATURE, DETAIL_TYPE, DETAIL_VISIBLE, FACT_CANONICAL,
    FACT_PROP, FACT_TYPE, K_APPLY, K_BOUND, K_CONSTANT, K_LAMBDA, K_LITERAL, K_LOCAL, K_TVAR, K_TYPE_CONSTRUCTOR, NONE, NO_OPERAND, NO_REF, OP_ADD, OP_COUNT, OP_EQ, OP_MUL, Ref, Refusal, RefusalKind, T_DECL, T_DSET, T_THEORY, dep_id, dep_tag, fail, is_scratch,
)
from ..checker_engine import constant_type, make_spine, rebuild, sort_node_of, type_arity
from ..checker_graph import _RefGraphView, _ref_head
from ..checker_keys import statement_key
from ..checker_facts import dset_count, dset_item, sort_unique_words, term_info, th_after, th_count, th_entry, th_equal, th_includes, th_join
from ..checker_rules import class_alpha, produce_closure
from ..checker_scratch import SNode, Scratch, charge_steps
from ..checker_terms import make_bvar, make_node, t_arity, t_child, t_class, t_head, t_loose, type_params
from .dag_view import DagCheckView, _fail
from .overloading import Defining, add_defining, scan, unifiable, unit_count, unit_key, unit_lhs_body, unit_part
from .sorts import ClassCache, check_class_relation, check_instance, check_merge
from .literal_kinds import KindLayout, check_literal_kind
from ..checker_answers import class_below, has_sort, in_theory, member_decls, witness_decls
from ..checker_sorts import atom_class
from .verdict import refusal_code


struct TheoryVerdict(Movable):
    """What a theory pass decided."""

    var verdict: Verdict
    """`THEORY` over the range; `passed` is the end of the decided rows."""
    var stop: Optional[Refusal]
    """The refusal that stopped the pass."""
    var steps: UInt64
    """The units charged."""

    def __init__(out self, var verdict: Verdict, stop: Optional[Refusal], steps: UInt64):
        """Assemble a verdict.

        Args:
            verdict: The `THEORY` verdict.
            stop: The refusal, if any.
            steps: The units charged.
        """
        self.verdict = verdict^
        self.stop = stop
        self.steps = steps

    def take(deinit self) -> Verdict:
        """Give up the verdict, for `submit`.

        Returns:
            The `THEORY` verdict.
        """
        return self.verdict^


struct _CoreBeforeVisitor[vo: ImmOrigin, no: ImmOrigin, so: MutOrigin, co: MutOrigin](GraphVisitor):
    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[DagCheckView, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var steps: Pointer[UInt64, Self.so]
    var charged: Pointer[UInt64, Self.co]
    var seg: UInt32
    var pos: UInt32
    var visited: UInt64
    var max_visits: UInt64
    var ok: Bool

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: DagCheckView,
        ref [Self.no] nodes: List[SNode],
        ref [Self.so] steps: UInt64,
        ref [Self.co] charged: UInt64,
        seg: UInt32,
        pos: UInt32,
        max_visits: UInt64,
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.steps = Pointer(to=steps)
        self.charged = Pointer(to=charged)
        self.seg = seg
        self.pos = pos
        self.visited = 0
        self.max_visits = max_visits
        self.ok = True

    @always_inline
    def should_stop(self) -> Bool:
        return not self.ok

    @always_inline
    def visit(mut self, node: Ref) raises CheckFail -> Bool:
        self.visited += 1
        if self.visited > self.max_visits:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        charge_steps(self.steps[], self.charged[], 1)
        var dd = self.v[].head_decl(_ref_head(self.v[], self.nodes[], node))
        if dd != NONE and (self.v[].decl_segment(dd) != self.seg or self.v[].decl_position(dd) >= self.pos):
            self.ok = False
            return False
        return True


def _core_before(v: DagCheckView, mut s: Scratch, d: UInt32, t: Ref) raises CheckFail -> Bool:
    # For a declaration of the root theory's segment: every declaration the term's nodes name is earlier in that
    # segment. Homes always join the root theory, so they cannot say this for the logic core itself.
    var seg = v.decl_segment(d)
    var pos = v.decl_position(d)
    var max_visits = s.graph_visit_budget()
    var graph = _RefGraphView(v, s.nodes, s.ops)
    var visitor = _CoreBeforeVisitor(v, s.nodes, s.steps, s.charged, seg, pos, max_visits)
    try:
        dag_visit_memoized(graph, t, visitor, s.graph_visit_scratch)
        s.room()
    finally:
        s.graph_visit_scratch.clear()
    return visitor.ok


def _in_core(v: DagCheckView, mut s: Scratch, d: UInt32) raises CheckFail -> Bool:
    # A declaration of the root theory: of its first segment, at most its count.
    var e = th_entry(v, s, UInt64(v.core().root), 0)
    return UInt64(v.decl_segment(d)) == (e >> 32) and UInt64(v.decl_position(d)) <= (e & 0xFFFF_FFFF)


def _before_includes(v: DagCheckView, mut s: Scratch, d: UInt32, home: UInt64) raises CheckFail -> Bool:
    # home ⊑ before(d) = parent(d) ⊔ (seg(d), pos(d) - 1): home ⊑ AFTER(d), and home counts fewer than pos(d)
    # declarations of d's segment.
    if not th_includes(v, s, th_after(v, s, d), home):
        return False
    var seg = UInt64(v.decl_segment(d))
    var pos = UInt64(v.decl_position(d))
    for i in range(th_count(v, s, home)):
        var e = th_entry(v, s, home, i)
        if (e >> 32) == seg and (e & 0xFFFF_FFFF) >= pos:
            return False
    return True


def _before(v: DagCheckView, mut s: Scratch, d: UInt32, t: Ref, home: UInt64) raises CheckFail -> Bool:
    if _in_core(v, s, d):
        return _core_before(v, s, d, t)
    return _before_includes(v, s, d, home)


def _op(v: DagCheckView, d: UInt32, i: Int) raises CheckFail -> UInt32:
    if i < 0 or i >= Int(v.decl_operand_count(d)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(i))
    return v.decl_operand(d, UInt32(i))


def _params_are(v: DagCheckView, mut s: Scratch, d: UInt32, t: Ref, count_at: Int) raises CheckFail:
    # The stored parameters at `count_at` are t's type variables in first-occurrence order (Definition S-3).
    var at = len(s.words)
    var n = type_params(v, s, t)
    if Int(_op(v, d, count_at)) != n or Int(v.decl_operand_count(d)) < count_at + 1 + n:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(count_at))
    for i in range(n):
        if UInt64(_op(v, d, count_at + 1 + i)) != s.words[at + i]:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(count_at + 1 + i))
    s.words.shrink(at)


def _params_cover(v: DagCheckView, mut s: Scratch, d: UInt32, t: Ref, count_at: Int) raises CheckFail:
    # A `Proven` declaration's parameters are t's type variables in any order, each once (in key form the producer
    # declares them in first-occurrence order, as ST1.4 writes a keyed theorem).
    var at = len(s.words)
    var n = type_params(v, s, t)
    if Int(_op(v, d, count_at)) != n or Int(v.decl_operand_count(d)) < count_at + 1 + n:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(count_at))
    for i in range(n):
        var p = UInt64(_op(v, d, count_at + 1 + i))
        var found = False
        for k in range(n):
            if s.words[at + k] == p:
                found = True
        for k in range(i):
            if UInt64(_op(v, d, count_at + 1 + k)) == p:
                found = False
        if not found:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(count_at + 1 + i))
    s.words.shrink(at)


def _closed_term(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, t: Ref, operand: Int) raises CheckFail -> Ref:
    # A closed, canonical term before d; its type.
    var info = term_info(v, s, plain, t)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, UInt32(operand))
    if dset_count(v, s, info.locals) != 0:
        raise fail(RefusalKind.SCOPE, DETAIL_FREE_LOCALS, UInt32(operand))
    if not _before(v, s, d, t, info.home):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))
    return info.type


def _type_before(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, t: Ref, operand: Int) raises CheckFail:
    # A well-formed type before d.
    var info = term_info(v, s, plain, t)
    if info.flags & FACT_TYPE == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(operand))
    if not _before(v, s, d, t, info.home):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))


def check_declaration(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, mut parts: PartNames,
                      mut classes: ClassCache, mut canon: _Canon, trusted: Bool = False) raises CheckFail:
    """Check one declaration row under the conditions of K1.3 and K2.6 to K2.9 (Definition LC-12).

    Args:
        v: A producer's view (`DagCheckView.producing`) with the root theory as every signature.
        s: The scratch.
        plain: The signature theory of the declaration's parent (the root theory when it has no canonical
            declaration).
        d: The declaration.
        parts: The names of the parts declared before `d` in its segment, scanned as needed.
        classes: The pass's class-order cache (`sorts.ClassCache`).
        canon: The pass's canonical declarations, per segment (`_Canon`).
        trusted: `d` belongs to a library's class layer imported whole (ST9.8): instances and class relations skip
            the coregularity and acyclicity their library's publication checked (`check_instance`,
            `check_class_relation`); every other condition is checked.

    Raises:
        CheckFail: The declaration's refusal; `UNSUPPORTED` for a form the pass does not cover.
    """
    ref view = v.view
    var seg = v.decl_segment(d)
    var pos = v.decl_position(d)
    var parent = v.decl_parent(d)
    # The segment's base and the declaration's segment predecessor are in its parent.
    var base: TheoryId
    try:
        base = view.segment_base(SegId(seg))
    except e:
        raise _fail(e)
    if not th_includes(v, s, UInt64(parent), UInt64(base.index)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
    if pos > 1 and seg != 0 and not th_includes(v, s, UInt64(parent), th_after(v, s, v.decl_at(seg, pos - 1))):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
    # A fresh name in its segment.
    var kind = v.decl_kind(d)
    var duplicate: Bool
    try:
        var name = view.decl(DeclId(d)).name
        duplicate = name.index != NONE and pos > 1 and Bool(view.lookup_decl(SegId(seg), name, pos - 1))
    except e:
        raise _fail(e)
    if duplicate:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _fresh_names(v, s, d, parts)
    if kind == DECL_TYPE_CONSTRUCTOR:
        if v.decl_operand_count(d) != 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    elif kind == DECL_CONSTANT or kind == DECL_OVERLOADED_CONSTANT:
        var t = Ref(_op(v, d, 1))
        _type_before(v, s, plain, d, t, 1)
        _params_are(v, s, d, t, 2)
    elif kind == DECL_DEFINITION:
        var sigma = Ref(_op(v, d, 1))
        _type_before(v, s, plain, d, sigma, 1)
        var body = Ref(_op(v, d, 2))
        if _closed_term(v, s, plain, d, body, 2) != sigma:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 2)
        if _op(v, d, 3) > 1:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 3)
        _params_are(v, s, d, sigma, 4)
        # TV(t) ⊆ TV(σ).
        var at = len(s.words)
        var n = type_params(v, s, body)
        for i in range(n):
            var found = False
            for k in range(Int(_op(v, d, 4))):
                if UInt64(_op(v, d, 5 + k)) == s.words[at + i]:
                    found = True
            if not found:
                raise fail(RefusalKind.SCOPE, DETAIL_TYPE, 2)
        s.words.shrink(at)
    elif kind == DECL_CLASS:
        _class(v, s, plain, d)
    elif kind == DECL_TYPE_DEFINITION:
        _type_definition(v, s, plain, d)
    elif kind == DECL_SPECIFICATION:
        _specification(v, s, plain, d)
    elif kind == DECL_INSTANCE_DEFINITION:
        _instance_definition(v, s, plain, d, parts)
    elif kind == DECL_INSTANCE:
        check_instance(v, s, plain, d, trusted)
        if plain != v.core().root:
            # Relevant to a class-level ACU declaration of the parent's signature, the instance enlarges it (canonical,
            # Definition Y-15a): the literal bindings are checked again here, at the declaration, before the theory
            # row after it is reached (K2.9).
            _ = _closure(v, s, th_after(v, s, d), UInt64(plain), canon)
    elif kind == DECL_CLASS_RELATION:
        check_class_relation(v, s, plain, d, classes, trusted)
    elif kind == DECL_ACU_OPERATOR:
        _acu_operator(v, s, plain, d)
    elif kind == DECL_LITERAL_KIND:
        _literal_kind(v, s, plain, d)
    elif kind == DECL_AXIOM or kind == DECL_PROVEN:
        var stmt = Ref(_op(v, d, 1))
        var info = term_info(v, s, plain, stmt)
        _ = _closed_term(v, s, plain, d, stmt, 1)
        if info.flags & FACT_PROP == 0:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP, 1)
        if kind == DECL_PROVEN:
            _params_cover(v, s, d, stmt, 2)
        else:
            _params_are(v, s, d, stmt, 2)
        if kind == DECL_PROVEN:
            var count = Int(v.decl_operand_count(d))
            if count != 4 + Int(_op(v, d, 2)):
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
            _proven(v, s, plain, d, stmt, _op(v, d, count - 1))
    else:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)
    # The overloading check (K2.7, Lemma Y-3b): each of its units keeps the parent's defining declarations well formed.
    for u in range(unit_count(v, d)):
        add_defining(v, s, plain, UInt64(parent), unit_key(d, unit_part(v, d, u)), parts.defining)


def _class(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32) raises CheckFail:
    # K2.8 (`S*D;*D;R`): superclasses are classes visible in the parent; parameters are overloaded constants visible
    # in the parent whose types mention exactly one type variable, the same α of the empty sort; the axiom is
    # closed, a proposition, before the class, and its only type variable is α.
    var parent = UInt64(v.decl_parent(d))
    var nsup = Int(_op(v, d, 1))
    for i in range(nsup):
        var c = _op(v, d, 2 + i)
        if v.decl_kind(c) != DECL_CLASS or not th_includes(v, s, parent, th_after(v, s, c)):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(2 + i))
    var npar = Int(_op(v, d, 2 + nsup))
    if Int(v.decl_operand_count(d)) != 4 + nsup + npar:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var alpha = class_alpha(v, s, d)
    if t_arity(v, s, alpha) != 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    for i in range(npar):
        var o = _op(v, d, 3 + nsup + i)
        if v.decl_kind(o) != DECL_OVERLOADED_CONSTANT or not th_includes(v, s, parent, th_after(v, s, o)):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(3 + nsup + i))
        _only_variable(v, s, Ref(v.decl_type(o)), alpha, 3 + nsup + i)
    var axiom = Ref(_op(v, d, 3 + nsup + npar))
    var info = term_info(v, s, plain, axiom)
    _ = _closed_term(v, s, plain, d, axiom, 3 + nsup + npar)
    if info.flags & FACT_PROP == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP, UInt32(3 + nsup + npar))
    _only_variable(v, s, axiom, alpha, 3 + nsup + npar, allow_none=True)


def _instance_definition(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, mut parts: PartNames) raises CheckFail:
    # K2.7 (`D*T;R`): the constant is an overloaded constant visible in the parent; τ̄ has its arity, each a type
    # before d, admissible for the constant's parameters in the parent (Definition Y-11: τᵢ has the sort of the
    # i-th parameter, `member_decls`); the body is closed,
    # canonical, of type σ_c[τ̄], before d, and its type variables occur in τ̄; orthogonality (Definition Y-5b): no
    # instance definition of the constant visible in the parent has type arguments unifiable with τ̄, renamed apart,
    # sorts ignored. Composability and acyclicity are the overloading check's (`add_defining`, Lemma Y-3b), run for
    # every defining declaration.
    var parent = UInt64(v.decl_parent(d))
    var c = _op(v, d, 0)
    if v.decl_kind(c) != DECL_OVERLOADED_CONSTANT or not th_includes(v, s, parent, th_after(v, s, c)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, 0)
    var n = Int(_op(v, d, 1))
    if Int(v.decl_operand_count(d)) != 3 + n or n != Int(v.decl_params(c)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    for i in range(n):
        _type_before(v, s, plain, d, Ref(_op(v, d, 2 + i)), 2 + i)
        var alpha = Ref(v.decl_param(c, UInt32(i)))
        if t_arity(v, s, alpha) != 0:
            var mark = len(s.set_words)
            var ok = member_decls(v, s, UInt32(parent), Ref(_op(v, d, 2 + i)), sort_node_of(v, s, alpha))
            s.set_words.shrink(mark)
            if not ok:
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE, UInt32(2 + i))
    var head = v.decl_head(c)
    if head == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    var at = len(s.refs)
    for i in range(n):
        s.refs.append(Ref(_op(v, d, 2 + i)))
    var instance = make_spine(v, s, plain, head, at)
    var sigma = constant_type(v, s, c, instance)
    var body = Ref(_op(v, d, 2 + n))
    if _closed_term(v, s, plain, d, body, 2 + n) != sigma:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(2 + n))
    # TV(t) ⊆ TV(τ̄).
    var words = len(s.words)
    for i in range(n):
        _ = type_params(v, s, Ref(_op(v, d, 2 + i)))
    var mid = len(s.words)
    var m = type_params(v, s, body)
    for i in range(m):
        var found = False
        for k in range(words, mid):
            if s.words[k] == s.words[mid + i]:
                found = True
        if not found:
            raise fail(RefusalKind.SCOPE, DETAIL_TYPE, UInt32(2 + n))
    s.words.shrink(words)
    # Orthogonality, against the instance definitions of c visible in the parent.
    scan(v, s, parent, parts.defining)
    var earlier = parts.defining.instances.get(Int(c))
    if earlier:
        var mine = unit_lhs_body(v, s, plain, unit_key(d, 0))[0]
        for e in earlier.value():
            if e != d and th_includes(v, s, parent, th_after(v, s, e)):
                if unifiable(v, s, mine, unit_lhs_body(v, s, plain, unit_key(e, 0))[0]):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, 1)


def _joined(v: DagCheckView, mut s: Scratch, plain: UInt32, theory: UInt64, mut parts: PartNames) raises CheckFail:
    # A theory that joins segments (K2.7: a merge adds the defining declarations one at a time, Lemma Y-3b). A chain,
    # one segment whose base includes what every other entry counts, joins nothing new: each declaration was
    # checked against all it can see. Otherwise its instance definitions from different segments must be orthogonal
    # (SIDE_CONDITION), and since paths across the segments are not re-reduced, a join that holds an instance
    # definition is `UNSUPPORTED` (fail closed, G16).
    if _chain(v, s, theory):
        return
    scan(v, s, theory, parts.defining)
    var any = False
    for item in parts.defining.instances.items():
        var visible = List[UInt32]()
        for e in item.value:
            s.charge(1)
            if th_includes(v, s, theory, th_after(v, s, e)):
                visible.append(e)
                any = True
        for i in range(len(visible)):
            for j in range(i):
                var a = visible[i]
                var b = visible[j]
                if v.decl_segment(a) != v.decl_segment(b) and unifiable(
                    v, s, unit_lhs_body(v, s, plain, unit_key(a, 0))[0], unit_lhs_body(v, s, plain, unit_key(b, 0))[0]
                ):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
    if any:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_DECL_FORM)


def _chain(v: DagCheckView, mut s: Scratch, theory: UInt64) raises CheckFail -> Bool:
    # Whether one entry's segment base includes the theory just after the last declaration every other entry counts.
    var n = th_count(v, s, theory)
    if n <= 1:
        return True
    ref view = v.view
    # Physical theory vectors have increasing segment ids and positive counts.
    # A segment's base predates it, so only the last segment can cover all others.
    var ej = th_entry(v, s, theory, n - 1)
    var base: TheoryId
    try:
        base = view.segment_base(SegId(UInt32(ej >> 32)))
    except e:
        raise _fail(e)
    if base.index == NONE:
        return False
    for i in range(n - 1):
        s.charge(1)
        var ei = th_entry(v, s, theory, i)
        var count = UInt32(ei & 0xFFFF_FFFF)
        if count == 0:
            continue
        if not th_includes(v, s, UInt64(base.index), th_after(v, s, v.decl_at(UInt32(ei >> 32), count))):
            return False
    return True


struct PartNames(Movable):
    """The names of the constants that type definitions and specifications declare as parts, per segment."""

    var names: Dict[Int, Int]
    """`segment << 32 | name` for each part name seen; the value is its declaration's position."""
    var scanned: Dict[Int, Int]
    """Per segment, the last position scanned."""
    var defining: Defining
    """The overloading check's units, instance definitions and end sets."""

    def __init__(out self):
        """Start with nothing scanned."""
        self.names = Dict[Int, Int]()
        self.scanned = Dict[Int, Int]()
        self.defining = Defining()


def _part_names(v: DagCheckView, d: UInt32, mut out: List[UInt32]) raises CheckFail:
    # The names a declaration gives its constant parts: a type definition's abs and rep, a specification's c̄.
    var kind = v.decl_kind(d)
    if kind == DECL_TYPE_DEFINITION:
        out.append(_op(v, d, 1))
        out.append(_op(v, d, 2))
    elif kind == DECL_SPECIFICATION:
        for i in range(Int(_op(v, d, 0))):
            out.append(_op(v, d, 1 + i))


def _fresh_names(v: DagCheckView, mut s: Scratch, d: UInt32, mut parts: PartNames) raises CheckFail:
    var reserved = s.temporary_bytes
    try:
        # Names are fresh in the segment (Definition T-1, condition 1; K2.6): the declaration's name is no earlier part's,
        # and each part name is no earlier declaration's or part's, nor another of its own parts'. The segment's earlier
        # part names are scanned once per pass, one unit per declaration.
        ref view = v.view
        var seg = v.decl_segment(d)
        var pos = v.decl_position(d)
        var at = parts.scanned.get(Int(seg)).value() if Int(seg) in parts.scanned else 0
        var own = List[UInt32]()
        while at + 1 < Int(pos):
            at += 1
            s.charge(1)
            own.clear()
            _part_names(v, v.decl_at(seg, UInt32(at)), own)
            for n in own:
                parts.names[(Int(seg) << 32) | Int(n)] = at
        parts.scanned[Int(seg)] = at
        var name: UInt32
        try:
            name = view.decl(DeclId(d)).name.index
        except e:
            raise _fail(e)
        if name != NONE and ((Int(seg) << 32) | Int(name)) in parts.names:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        own.clear()
        _part_names(v, d, own)
        s.reserve_temporary(UInt64(len(own)) * 32)
        var seen = Dict[UInt32, Bool]()
        for i in range(len(own)):
            s.charge(1)
            var n = own[i]
            if ((Int(seg) << 32) | Int(n)) in parts.names:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + i))
            if n in seen:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + i))
            seen[n] = True
            var found: Bool
            try:
                found = pos > 1 and Bool(view.lookup_decl(SegId(seg), PoolId(n), pos - 1))
            except e:
                raise _fail(e)
            if found:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + i))
    finally:
        s.temporary_bytes = reserved


def _witness(v: DagCheckView, mut s: Scratch, d: UInt32, operand: Int) raises CheckFail -> Ref:
    # K2.6's witness: a theorem or axiom visible in the parent; its statement.
    var w = _op(v, d, operand)
    var kind = v.decl_kind(w)
    if (kind != DECL_PROVEN and kind != DECL_AXIOM) or not th_includes(v, s, UInt64(v.decl_parent(d)), th_after(v, s, w)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))
    return Ref(_op(v, w, 1))


def _is_core_exists(v: DagCheckView, d: UInt32) raises CheckFail -> Bool:
    # The logic core's `core.exists`: a declaration of the core's segment with that name.
    if d == NONE or v.decl_segment(d) != v.decl_segment(v.head_decl(v.core().forall_)):
        return False
    var expected = "core.exists".as_bytes()
    ref view = v.view
    try:
        var name = view.decl(DeclId(d)).name
        if name.index == NONE or view.pool_length(name) != len(expected):
            return False
        for i in range(len(expected)):
            if view.pool_byte(name, i) != expected[i]:
                return False
    except e:
        raise _fail(e)
    return True


def _parts(v: DagCheckView, d: UInt32, first: Int, last: Int) raises CheckFail:
    # Every part's head is registered (Definition I-1): part 0 a type constructor, the others constants.
    for part in range(first, last + 1):
        var h = v.part_head(d, UInt32(part))
        if h == NONE or v.head_class(h) != (K_TYPE_CONSTRUCTOR if part == 0 else K_CONSTANT):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)


def _type_definition(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32) raises CheckFail:
    var reserved = s.temporary_bytes
    try:
        # K2.6, Definition Y-1 (`SSS*T;RD`): the parameters are distinct type variables; P is closed, before d, of type
        # σ → Prop, and its type variables are exactly the parameters; the witness, visible in the parent, states
        # N(exists[σ](P)), that is ∃x:σ. P x, up to the key renaming; the type constructor, abs and rep are parts 0 to 2.
        var core = v.core()
        var n = Int(_op(v, d, 3))
        if Int(v.decl_operand_count(d)) != 6 + n:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        s.reserve_temporary(UInt64(n) * 32)
        var parameters = Dict[Ref, Bool]()
        for i in range(n):
            s.charge(1)
            var a = Ref(_op(v, d, 4 + i))
            _type_before(v, s, plain, d, a, 4 + i)
            if t_head(v, s, a) != core.tvar:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(4 + i))
            if a in parameters:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(4 + i))
            parameters[a] = True
        var pred = Ref(_op(v, d, 4 + n))
        var tp = _closed_term(v, s, plain, d, pred, 4 + n)
        if tp == NO_REF or t_head(v, s, tp) != core.arrow or t_child(v, s, tp, 1) != Ref(core.prop):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(4 + n))
        var at = len(s.words)
        var m = type_params(v, s, pred)
        var exact = m == n
        for i in range(m):
            s.charge(1)
            exact = exact and s.words[at + i] in parameters
        s.words.shrink(at)
        if not exact:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(4 + n))
        var stmt = _witness(v, s, d, 5 + n)
        var h = t_head(v, s, stmt)
        if v.head_class(h) != K_CONSTANT or v.head_part(h) != 0 or not _is_core_exists(v, v.head_decl(h)) or t_arity(v, s, stmt) != 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(5 + n))
        if t_child(v, s, stmt, 0) != t_child(v, s, tp, 0) or t_child(v, s, stmt, 1) != pred:
            # A witness states a scheme: ∃x:σ. P x up to the key renaming, statement_key(∃x:σ. P x) = the key of its
            # statement (Proposition I-5); its instance at the renaming back holds (Definition Q-9). A Proven is stored as
            # its key, which keys to itself; an axiom is stored as stated, and its key is computed here (K2.6). Beyond
            # PERMUTED type variables the key is first-occurrence, so a witness stated in another order is refused.
            var words = len(s.words)
            var at = len(s.refs)
            s.refs.append(t_child(v, s, tp, 0))
            s.refs.append(pred)
            var required = make_spine(v, s, plain, h, at)
            var key = statement_key(v, s, plain, required)
            s.words.shrink(words)
            var stated = statement_key(v, s, plain, stmt)
            s.words.shrink(words)
            if key.count == 0 or stated.count != key.count or key.node != stated.node:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(5 + n))
        _parts(v, d, 0, 2)
    finally:
        s.temporary_bytes = reserved


def _specification(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32) raises CheckFail:
    var reserved = s.temporary_bytes
    try:
        # K2.6, Definition Y-2 (`*S;D`): k ≥ 1 names; the witness, visible in the parent, states
        # ∀v₁ ⋯ ∀v_k. Eq(v₁, t₁) → ⋯ → Eq(v_k, t_k) → φ with each tᵢ closed and TV(tᵢ) ⊆ TV(τᵢ); being a closed
        # statement, φ's free variables are among v̄. The constants are parts 1 to k.
        var core = v.core()
        var k = Int(_op(v, d, 0))
        if k == 0 or Int(v.decl_operand_count(d)) != k + 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        var x = _witness(v, s, d, 1 + k)
        var base = len(s.refs)
        for _ in range(k):
            if t_head(v, s, x) != core.forall_ or t_arity(v, s, x) != 2:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + k))
            var lam = t_child(v, s, x, 1)
            if t_class(v, s, lam) != K_LAMBDA:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + k))
            s.refs.append(t_child(v, s, x, 0))
            x = t_child(v, s, lam, 1)
        for i in range(k):
            if t_head(v, s, x) != core.imp or t_arity(v, s, x) != 2:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + k))
            var e = t_child(v, s, x, 0)
            var tau = s.refs[base + i]
            if (t_head(v, s, e) != core.eq or t_arity(v, s, e) != 3 or t_child(v, s, e, 0) != tau
                    or t_child(v, s, e, 1) != make_bvar(v, s, k - 1 - i)):
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(1 + k))
            var ti = t_child(v, s, e, 2)
            if t_loose(v, s, ti) != 0:
                raise fail(RefusalKind.SCOPE, DETAIL_FREE_LOCALS, UInt32(1 + k))
            var at = len(s.words)
            var m = type_params(v, s, ti)
            var m2 = type_params(v, s, tau)
            s.reserve_temporary(UInt64(m2) * 32)
            var allowed = Dict[Ref, Bool]()
            for b in range(m2):
                s.charge(1)
                allowed[s.words[at + m + b]] = True
            for a in range(m):
                s.charge(1)
                if s.words[at + a] not in allowed:
                    raise fail(RefusalKind.SCOPE, DETAIL_TYPE, UInt32(1 + k))
            s.temporary_bytes -= UInt64(m2) * 32
            s.words.shrink(at)
            x = t_child(v, s, x, 1)
        s.refs.shrink(base)
        _parts(v, d, 1, k)
    finally:
        s.temporary_bytes = reserved


def _only_variable(v: DagCheckView, mut s: Scratch, t: Ref, alpha: Ref, operand: Int, allow_none: Bool = False) raises CheckFail:
    # t's type variables are exactly α (or none, when allowed).
    var at = len(s.words)
    var n = type_params(v, s, t)
    var ok = (n == 1 and s.words[at] == alpha) or (n == 0 and allow_none)
    s.words.shrink(at)
    if not ok:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))


def _proven(v: DagCheckView, mut s: Scratch, plain: UInt32, d: UInt32, stmt: Ref, p: UInt32) raises CheckFail:
    # The statement is K, the canonical closure of the proof row's sequent (Definition Q-3d, Proposition Q-3c), read in
    # the parent's signature; the proof's home is before d; each of its sort hypotheses is witnessed in the parent,
    # which removes it, and any other is refused (Definition Y-13).
    if v.proof_signature(p) != plain:
        raise fail(RefusalKind.MISMATCH, DETAIL_SIGNATURE)
    if not _before_includes(v, s, d, UInt64(v.proof_home(p))):
        raise fail(RefusalKind.SCOPE, DETAIL_HOME)
    s.out_hyps.clear()
    s.out_locals.clear()
    s.out_conclusion = Ref(v.proof_conclusion(p))
    var h = v.proof_hyps(p)
    for i in range(Int(v.hset_count(h))):
        s.out_hyps.append(Ref(v.hset_item(h, UInt32(i))))
    var deps = UInt64(v.proof_deps(p))
    var nd = v.proof_rule(p) >= 0x40
    for i in range(dset_count(v, s, deps)):
        var item = dset_item(v, s, deps, i)
        if nd and (dep_tag(item) == DEP_LOCAL or dep_tag(item) == DEP_HYP):
            # A natural-deduction proof is read as its closed conclusion (Definition LC-21(2)).
            raise fail(RefusalKind.SCOPE, DETAIL_PREMISE)
        if dep_tag(item) == DEP_LOCAL:
            s.out_locals.append(item)
        elif dep_tag(item) == DEP_SORT:
            var mark = len(s.set_words)
            var ok = witness_decls(v, s, UInt64(v.decl_parent(d)), Ref(dep_id(item)))
            s.set_words.shrink(mark)
            if not ok:
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_SORTS)
    if produce_closure(v, s, plain) != stmt:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)


struct _Canon(Movable):
    """The canonical declarations (`AcuOperator`, `LiteralKind`) of each segment, scanned once, in position order."""

    var slot: Dict[Int, Int]
    """Segment → its slot in `scanned` and `found`."""
    var scanned: List[Int]
    """The positions scanned so far, per slot."""
    var found: List[List[UInt32]]
    """The canonical declarations among them, per slot."""

    def __init__(out self):
        """Nothing scanned."""
        self.slot = Dict[Int, Int]()
        self.scanned = List[Int]()
        self.found = List[List[UInt32]]()


def _scan(v: DagCheckView, mut s: Scratch, mut canon: _Canon, seg: Int, k: Int) raises CheckFail -> Int:
    # Scan the segment up to position k, once per position; its slot.
    ref view = v.view
    var at = canon.slot.get(seg)
    var i: Int
    if at:
        i = at.value()
    else:
        i = len(canon.scanned)
        canon.slot[seg] = i
        canon.scanned.append(0)
        canon.found.append(List[UInt32]())
    var scanned = canon.scanned[i]
    while scanned < k:
        scanned += 1
        s.charge(1)
        try:
            var found = view.decl_at(SegId(UInt32(seg)), UInt32(scanned))
            if found:
                var kind = view.decl_kind(found.value())
                if kind == DECL_ACU_OPERATOR or kind == DECL_LITERAL_KIND:
                    canon.found[i].append(found.value().index)
        except e:
            raise _fail(e)
    canon.scanned[i] = scanned
    return i


def _signature_theory(v: DagCheckView, mut s: Scratch, plain: UInt32, t: UInt32, mut canon: _Canon) raises CheckFail -> UInt32:
    # The least theory included in t that contains the root theory and t's canonical declarations (K1.3; TD1.6,
    # "Signature answers"): the join of the root, AFTER(d) for the last canonical declaration d of each segment t
    # counts, and, for a segment with none, its base's signature theory. It must be t or a theory row below it, which
    # the producer interned; otherwise `MISMATCH` (a lookup miss).
    ref view = v.view
    var sig = UInt64(plain)
    for i in range(th_count(v, s, UInt64(t))):
        var e = th_entry(v, s, UInt64(t), i)
        var seg = Int(e >> 32)
        var k = Int(e & 0xFFFF_FFFF)
        var slot = _scan(v, s, canon, seg, k)
        var last = NONE
        for d in canon.found[slot]:
            s.charge(1)
            if Int(v.decl_position(d)) <= k:
                last = d
        if last != NONE:
            sig = th_join(v, s, sig, th_after(v, s, last))
        else:
            var base: TheoryId
            try:
                base = view.segment_base(SegId(UInt32(seg)))
            except e2:
                raise _fail(e2)
            if base.index != NONE:
                var b = v.signature_of(base.index)
                if b == NONE:
                    # A base below the root (inside the logic core's segment) has the root's signature, which `sig`
                    # already joins; any other base is not decided yet.
                    if not th_includes(v, s, UInt64(plain), UInt64(base.index)):
                        raise fail(RefusalKind.UNREADY, DETAIL_SIGNATURE)
                else:
                    sig = th_join(v, s, sig, UInt64(b))
    sig = _closure(v, s, UInt64(t), sig, canon)
    if is_scratch(sig):
        if th_equal(v, s, sig, UInt64(t)):
            return t
        raise fail(RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
    return UInt32(sig)


def _acu_instance(v: DagCheckView, mut s: Scratch, d: UInt32) raises CheckFail -> Ref:
    # The instance c[ρ̄] of an ACU declaration (`D*T;?R;DD?D;`), as a node.
    var c = _op(v, d, 0)
    var h = v.decl_head(c)
    if h == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    var n = Int(_op(v, d, 1))
    var at = len(s.refs)
    for i in range(n):
        s.refs.append(Ref(_op(v, d, 2 + i)))
    return make_node(v, s, h, 0, 0, at)


def signature_theory_of(v: DagCheckView, mut s: Scratch, t: UInt32) raises CheckFail -> UInt32:
    """A theory row's signature theory, as the theory pass computes it (TD1.6, "Signature answers"; Definition Y-15a).

    For a producer, which must enter the signature the pass will find: the
    root's, the theory just after its last canonical declaration, or the
    closure under relevant instance declarations.

    Args:
        v: The producer's view, its signature answers in place.
        s: The scratch.
        t: A theory row.

    Returns:
        Its signature theory.

    Raises:
        CheckFail: `MISMATCH` (a lookup miss) when it is not interned; what the walks raise.
    """
    var canon = _Canon()
    return _signature_theory(v, s, v.core().root, t, canon)


def _acu_carrier(v: DagCheckView, mut s: Scratch, a: UInt32) raises CheckFail -> Int:
    # The position in an ACU declaration's type arguments of its carrier at a class (a whole sorted type variable),
    # or -1 for a declaration at a type headed by a type constructor.
    var n = Int(_op(v, a, 1))
    for i in range(n):
        var x = Ref(_op(v, a, 2 + i))
        if t_class(v, s, x) == K_TVAR and t_arity(v, s, x) > 0:
            return i
    return -1


def _acu_covers(v: DagCheckView, mut s: Scratch, theory: UInt64, a: UInt32, x: Ref) raises CheckFail -> Bool:
    # Whether the ground instance x is an ACU instance of declaration a in a theory: its type arguments unify with
    # a's, sorts ignored, and, for a declaration at a class c[α^S], x's type at the carrier has the sort S there
    # (Definition Y-15; K2.9).
    if not unifiable(v, s, x, _acu_instance(v, s, a)):
        return False
    var p = _acu_carrier(v, s, a)
    if p < 0:
        return True
    var mark = len(s.set_words)
    var holds = has_sort(v, s, theory, t_child(v, s, x, p), sort_node_of(v, s, Ref(_op(v, a, 2 + p))))
    s.set_words.shrink(mark)
    return holds


def _arg_classes(v: DagCheckView, mut s: Scratch, i: UInt32, mut out: List[UInt32]) raises CheckFail:
    # The classes of an instance declaration's argument sorts (`D*T;DD`: κ, the sorts as sort nodes, the class).
    var n = Int(_op(v, i, 1))
    for q in range(n):
        var sn = Ref(_op(v, i, 2 + q))
        for k in range(t_arity(v, s, sn)):
            out.append(atom_class(v, s, t_child(v, s, sn, k)))


def _closure(v: DagCheckView, mut s: Scratch, t: UInt64, j0: UInt64, mut canon: _Canon) raises CheckFail -> UInt64:
    # Definition Y-15a on version vectors (TD1.6): J closed to the least fixed point under t's instance declarations
    # relevant to it. Rel(J): the classes of the sorts of J's class-level ACU declarations, closed under the classes
    # of the argument sorts of every arity of J at a class below one of them; an instance is relevant when its class
    # lies below a class of Rel(J), in J's class order. Without a class-level ACU declaration J is closed as it is.
    var mine = List[UInt32]()
    var relations = List[UInt32]()
    var listed = False
    var j = j0
    var added = False
    while True:
        var rel = List[UInt32]()
        for e_i in range(th_count(v, s, j)):
            var e = th_entry(v, s, j, e_i)
            var seg = Int(e >> 32)
            var k = Int(e & 0xFFFF_FFFF)
            var at = _scan(v, s, canon, seg, k)
            for a in canon.found[at]:
                s.charge(1)
                if Int(v.decl_position(a)) > k or v.decl_kind(a) != DECL_ACU_OPERATOR:
                    continue
                var p = _acu_carrier(v, s, a)
                if p < 0:
                    continue
                var sn = Ref(_op(v, a, 2 + p))
                for q in range(t_arity(v, s, sn)):
                    var c = atom_class(v, s, t_child(v, s, sn, q))
                    if c not in rel:
                        rel.append(c)
        if len(rel) == 0:
            return j
        if not listed:
            # t's instance and class-relation declarations, listed once and only for a signature with a class-level
            # declaration.
            listed = True
            var all = List[UInt32]()
            v.sort_declarations(DECL_INSTANCE, NONE, all)
            s.charge(UInt64(1 + len(all)))
            for i in all:
                s.charge(1)
                if in_theory(v, s, t, i):
                    mine.append(i)
            var rels = List[UInt32]()
            v.sort_declarations(DECL_CLASS_RELATION, NONE, rels)
            s.charge(UInt64(1 + len(rels)))
            for r in rels:
                s.charge(1)
                if in_theory(v, s, t, r):
                    relations.append(r)
        # Every class-relation declaration of t (Definition Y-15a's "every later class-relation declaration of T"; an
        # earlier one is already in J's prefix), before the class order is read: a relation D ≤ C makes an instance
        # at D relevant to a declaration at C.
        var related = False
        for r in relations:
            s.charge(1)
            if not in_theory(v, s, j, r):
                j = th_join(v, s, j, th_after(v, s, r))
                related = True
        if related:
            added = True
        # Close Rel(J) under the argument sorts' classes of every arity of J at a class below one of it.
        var r = 0
        while r < len(rel):
            var d = rel[r]
            r += 1
            for i in mine:
                s.charge(1)
                if not in_theory(v, s, j, i) or not class_below(v, s, j, _op(v, i, 2 + Int(_op(v, i, 1))), d, False):
                    continue
                var cs = List[UInt32]()
                _arg_classes(v, s, i, cs)
                for c in cs:
                    if c not in rel:
                        rel.append(c)
        var changed = False
        for i in mine:
            s.charge(1)
            if in_theory(v, s, j, i):
                continue
            var ci = _op(v, i, 2 + Int(_op(v, i, 1)))
            for d in rel:
                if class_below(v, s, j, ci, d, False):
                    j = th_join(v, s, j, th_after(v, s, i))
                    changed = True
                    added = True
                    break
        if not changed:
            break
    if added:
        # The condition on literal bindings, again (K2.9): an instance a literal kind of J binds to an operation other
        # than ADD and MUL is no ACU instance of a class-level declaration of J.
        for e_i in range(th_count(v, s, j)):
            var e = th_entry(v, s, j, e_i)
            var seg = Int(e >> 32)
            var k = Int(e & 0xFFFF_FFFF)
            var at = _scan(v, s, canon, seg, k)
            for kd in canon.found[at]:
                s.charge(1)
                if Int(v.decl_position(kd)) > k or v.decl_kind(kd) != DECL_LITERAL_KIND:
                    continue
                for op in range(OP_COUNT):
                    var x = v.lit_bind(kd, op)
                    if x == NONE or op == OP_ADD or op == OP_MUL:
                        continue
                    var xc = v.head_decl(t_head(v, s, Ref(x)))
                    for e2_i in range(th_count(v, s, j)):
                        var e2 = th_entry(v, s, j, e2_i)
                        var at2 = _scan(v, s, canon, Int(e2 >> 32), Int(e2 & 0xFFFF_FFFF))
                        for a in canon.found[at2]:
                            s.charge(1)
                            if (Int(v.decl_position(a)) <= Int(e2 & 0xFFFF_FFFF) and v.decl_kind(a) == DECL_ACU_OPERATOR
                                    and _op(v, a, 0) == xc and _acu_carrier(v, s, a) >= 0
                                    and _acu_covers(v, s, j, a, Ref(x))):
                                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
    return j


def _signature_answers(v: DagCheckView, mut s: Scratch, t: UInt32, mut canon: _Canon, mut answers: List[AnswerRow]) raises CheckFail:
    # The complete signature answers of a signature theory t (TD1.6), into the pass's view and the verdict: one
    # ACU_OPERATORS per constant, the DSET of its ACU declarations visible in t, interned by the producer (else
    # MISMATCH, a lookup miss). Two of them from different segments whose instances unify, renamed apart, are refused (K1.3's merge
    # condition; within a segment the declaration's own check has decided it).
    var slot = Dict[Int, Int]()
    var groups = List[List[UInt32]]()
    var order = List[Int]()
    var kinds = List[UInt32]()
    for i in range(th_count(v, s, UInt64(t))):
        var e = th_entry(v, s, UInt64(t), i)
        var seg = Int(e >> 32)
        var k = Int(e & 0xFFFF_FFFF)
        var at = _scan(v, s, canon, seg, k)
        for d in canon.found[at]:
            s.charge(1)
            if Int(v.decl_position(d)) > k:
                continue
            if v.decl_kind(d) != DECL_ACU_OPERATOR:
                kinds.append(d)
                continue
            var c = Int(_op(v, d, 0))
            var g = slot.get(c)
            if not g:
                slot[c] = len(groups)
                groups.append(List[UInt32]())
                order.append(c)
                g = len(groups) - 1
            groups[g.value()].append(d)
    for gi in range(len(order)):
        var c = order[gi]
        ref ds = groups[gi]
        for i in range(len(ds)):
            for j in range(i):
                s.charge(1)
                if v.decl_segment(ds[i]) != v.decl_segment(ds[j]) and unifiable(
                    v, s, _acu_instance(v, s, ds[i]), _acu_instance(v, s, ds[j])
                ):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
        var mark = len(s.set_words)
        for d in ds:
            s.set_words.append((UInt64(1) << 32) | UInt64(d))
        sort_unique_words(s, mark)
        s.wbuf.clear()
        for q in range(mark, len(s.set_words)):
            s.wbuf.append(s.set_words[q])
        s.set_words.shrink(mark)
        var set = v.lookup_dset(s.wbuf, s.below_dset)
        if set == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
        v.pending[].acu[Int((UInt64(t) << 32) | UInt64(c))] = set
        answers.append(AnswerRow(ANSWER_ACU_OPERATORS, t, UInt32(c), NONE, set, 0, 1))
    # The literal kinds: CARRIER per carrier and BINDING per bound instance (EQ is implicit). Across a join (within
    # a segment each declaration's own check decided it): one kind per carrier, one binding per instance, and an
    # instance bound to an operation other than ADD and MUL is no ACU instance (K1.3's merge conditions).
    var carriers = Dict[Int, UInt32]()
    var bound = Dict[Int, UInt32]()
    for d in kinds:
        s.charge(1)
        var carrier = Int(v.decl_operand(d, 2))
        if carrier in carriers:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
        carriers[carrier] = d
        answers.append(AnswerRow(ANSWER_CARRIER, t, UInt32(carrier), NONE, d, 0, 1))
        for op in range(OP_COUNT):
            var x = v.lit_bind(d, op)
            if x == NONE:
                continue
            if Int(x) in bound:
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
            bound[Int(x)] = (d << 4) | UInt32(op)
            if op != OP_ADD and op != OP_MUL:
                var xd = v.head_decl(t_head(v, s, Ref(x)))
                var g = slot.get(Int(xd))
                if g:
                    for a in groups[g.value()]:
                        if _acu_covers(v, s, UInt64(t), a, Ref(x)):
                            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM)
            answers.append(AnswerRow(ANSWER_BINDING, t, x, NONE, (d << 4) | UInt32(op), 0, 1))
    for item in carriers.items():
        v.pending[].carrier[Int((UInt64(t) << 32) | UInt64(item.key))] = item.value
    for item in bound.items():
        v.pending[].binding[Int((UInt64(t) << 32) | UInt64(item.key))] = item.value
    v.pending[].decided[Int(t)] = True


def _law_body(v: DagCheckView, mut s: Scratch, stmt: Ref, n: Int, carrier: Ref, operand: Int) raises CheckFail -> Ref:
    # ∀x₁:C. … ∀xₙ:C. body: the body, each quantifier over the carrier.
    var core = v.core()
    var x = stmt
    for _ in range(n):
        if t_head(v, s, x) != core.forall_ or t_arity(v, s, x) != 2 or t_child(v, s, x, 0) != carrier:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
        var lam = t_child(v, s, x, 1)
        if t_class(v, s, lam) != K_LAMBDA or t_child(v, s, lam, 0) != carrier:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
        x = t_child(v, s, lam, 1)
    return x


def _apply2(v: DagCheckView, mut s: Scratch, sig: UInt32, d: UInt32, a: Ref, b: Ref) raises CheckFail -> Ref:
    # f(a, b) for the ACU declaration's instance f = c[ρ̄], canonical for the parent's signature.
    var c = _op(v, d, 0)
    var n = Int(_op(v, d, 1))
    var at = len(s.refs)
    for i in range(n):
        s.refs.append(Ref(_op(v, d, 2 + i)))
    s.refs.append(a)
    s.refs.append(b)
    return make_spine(v, s, sig, v.decl_head(c), at)


def _eq(v: DagCheckView, mut s: Scratch, sig: UInt32, carrier: Ref, a: Ref, b: Ref) raises CheckFail -> Ref:
    var at = len(s.refs)
    s.refs.append(carrier)
    s.refs.append(a)
    s.refs.append(b)
    return make_spine(v, s, sig, v.core().eq, at)


def _cited_law(v: DagCheckView, mut s: Scratch, sig: UInt32, d: UInt32, operand: Int) raises CheckFail -> Ref:
    # A cited law: a theorem or axiom visible in the parent; its statement, read in the parent's signature (lifted:
    # N_Σ of the stored statement, Corollary C-9a), as K1.3 compares it.
    var w = _op(v, d, operand)
    if w == NONE:
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))
    var kind = v.decl_kind(w)
    if (kind != DECL_PROVEN and kind != DECL_AXIOM) or not th_includes(v, s, UInt64(v.decl_parent(d)), th_after(v, s, w)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(operand))
    return rebuild(v, s, sig, Ref(_op(v, w, 1)))


def _literal_kind(v: DagCheckView, mut s: Scratch, sig: UInt32, d: UInt32) raises CheckFail:
    # K1.3's `LiteralKind` (Definition T-7; C1.4; K2.2), `literal_kinds.check_literal_kind`: here the carrier is a type
    # before d, and the domain and each bound instance closed canonical terms before it.
    var k = KindLayout(v, d)
    _type_before(v, s, sig, d, k.carrier, 2)
    var domain_type = NO_REF
    if k.domain != NO_REF:
        domain_type = _closed_term(v, s, sig, d, k.domain, 4)
    var types = List[Ref](length=OP_COUNT, fill=NO_REF)
    for op in range(OP_COUNT):
        if k.bindings[op] != NO_REF:
            types[op] = _closed_term(v, s, sig, d, k.bindings[op], k.bind_at[op])
    check_literal_kind(v, s, sig, d, k, domain_type, types)


def _acu_operator(v: DagCheckView, mut s: Scratch, sig: UInt32, d: UInt32) raises CheckFail:
    # K1.3's `AcuOperator` (Definition T-6), layout `D*T;?R;DD?D;`: the constant, visible in the parent, neither the
    # logic core's nor a transparent definition; its type arguments, one per type parameter, types before d; the
    # instance f = c[ρ̄] of type C → C → C, C headed by a type constructor or a whole sorted type variable (an ACU
    # declaration at a class, K2.9; any other sorted type variable in ρ̄ is refused); a unit exactly when a unit
    # law, atomic: a literal, or an instance of a constant that is not a transparent definition, of type C; the
    # laws' statements exactly ∀a b c:C. f(f(a,b),c) = f(a,f(b,c)),
    # ∀a b:C. f(a,b) = f(b,a) and ∀a:C. f(e,a) = a, read in the parent's signature; no ACU declaration of the parent's
    # signature for c unifies with this one, renamed apart.
    var core = v.core()
    var parent = UInt64(v.decl_parent(d))
    var c = _op(v, d, 0)
    if c == NONE or _in_core(v, s, c):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    var ck = v.decl_kind(c)
    if ck == DECL_DEFINITION:
        if _op(v, c, 3) != 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    elif ck != DECL_CONSTANT and ck != DECL_OVERLOADED_CONSTANT:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    if not th_includes(v, s, parent, th_after(v, s, c)):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, 0)
    var n = Int(_op(v, d, 1))
    var params = Int(_op(v, c, 2 if ck != DECL_DEFINITION else 4))
    if n != params:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    for i in range(n):
        _type_before(v, s, sig, d, Ref(_op(v, d, 2 + i)), 2 + i)
    var at = 2 + n
    var has_unit = _op(v, d, at)
    if has_unit > 1:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at))
    var unit = NO_REF
    if has_unit == 1:
        unit = Ref(_op(v, d, at + 1))
    var laws = at + 1 + Int(has_unit)
    var has_law = _op(v, d, laws + 2)
    if has_law != has_unit or Int(v.decl_operand_count(d)) != laws + 3 + Int(has_law):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(laws + 2))
    # f's type C → C → C.
    var f = _acu_instance(v, s, d)
    var f_type = term_info(v, s, sig, f).type
    var arrow = core.arrow
    if t_head(v, s, f_type) != arrow or t_head(v, s, t_child(v, s, f_type, 1)) != arrow:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 0)
    var carrier = t_child(v, s, f_type, 0)
    var rest = t_child(v, s, f_type, 1)
    if t_child(v, s, rest, 0) != carrier or t_child(v, s, rest, 1) != carrier:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 0)
    var at_class = t_class(v, s, carrier) == K_TVAR and t_arity(v, s, carrier) > 0
    if not at_class and (t_class(v, s, carrier) != K_TYPE_CONSTRUCTOR or t_head(v, s, carrier) == arrow):
        # C is headed by a type constructor, or is a sorted type variable: a declaration at a class (K2.9).
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    # A sorted type variable occurs in ρ̄ only as the carrier itself, a whole type argument (Definition Y-15: c[α^S],
    # never c[L(α^S)]).
    for i in range(n):
        if at_class and Ref(_op(v, d, 2 + i)) == carrier:
            continue
        var w = len(s.words)
        var m = type_params(v, s, Ref(_op(v, d, 2 + i)))
        for q in range(m):
            if t_arity(v, s, Ref(UInt32(s.words[w + q]))) > 0:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(2 + i))
        s.words.shrink(w)
    # The unit: atomic, of type C.
    if has_unit == 1:
        if _closed_term(v, s, sig, d, unit, at + 1) != carrier:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(at + 1))
        var uc = t_class(v, s, unit)
        var atomic = uc == K_LITERAL
        if uc == K_CONSTANT:
            var ud = v.head_decl(t_head(v, s, unit))
            if ud != NONE:
                var uk = v.decl_kind(ud)
                var rigid = uk == DECL_CONSTANT or uk == DECL_OVERLOADED_CONSTANT or (
                    uk == DECL_DEFINITION and _op(v, ud, 3) == 0)
                atomic = rigid and t_arity(v, s, unit) == type_arity(v, s, t_head(v, s, unit))
        if not atomic:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(at + 1))
    # The laws, read in the parent's signature.
    var x2 = make_bvar(v, s, 2)
    var x1 = make_bvar(v, s, 1)
    var x0 = make_bvar(v, s, 0)
    var assoc = _law_body(v, s, _cited_law(v, s, sig, d, laws), 3, carrier, laws)
    var want = _eq(v, s, sig, carrier, _apply2(v, s, sig, d, _apply2(v, s, sig, d, x2, x1), x0),
                   _apply2(v, s, sig, d, x2, _apply2(v, s, sig, d, x1, x0)))
    if assoc != want:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(laws))
    var comm = _law_body(v, s, _cited_law(v, s, sig, d, laws + 1), 2, carrier, laws + 1)
    if comm != _eq(v, s, sig, carrier, _apply2(v, s, sig, d, x1, x0), _apply2(v, s, sig, d, x0, x1)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(laws + 1))
    if has_law == 1:
        var ul = _law_body(v, s, _cited_law(v, s, sig, d, laws + 3), 1, carrier, laws + 3)
        if ul != _eq(v, s, sig, carrier, _apply2(v, s, sig, d, unit, x0), x0):
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(laws + 3))
    # No ACU declaration of the parent's signature for c unifies with this one, renamed apart (Definition T-6 (5)).
    for i in range(v.sig_acu_count(sig, c)):
        if unifiable(v, s, f, _acu_instance(v, s, v.sig_acu(sig, c, i))):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, 0)
    # No literal kind of the parent binds an instance of c unifying with f to an operation other than ADD or MUL
    # (K1.3's AcuOperator row): the kinds visible in the parent, scanned here (the declaration is rare).
    var canon = _Canon()
    for i in range(th_count(v, s, parent)):
        var e = th_entry(v, s, parent, i)
        var seg = Int(e >> 32)
        var k = Int(e & 0xFFFF_FFFF)
        var at2 = _scan(v, s, canon, seg, k)
        for kd in canon.found[at2]:
            s.charge(1)
            if Int(v.decl_position(kd)) > k or v.decl_kind(kd) != DECL_LITERAL_KIND:
                continue
            for op in range(OP_COUNT):
                var x = v.lit_bind(kd, op)
                if x == NONE or op == OP_ADD or op == OP_MUL:
                    continue
                if v.head_decl(t_head(v, s, Ref(x))) == c and _acu_covers(v, s, parent, d, Ref(x)):
                    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_DECL_FORM, 0)


def check_theory(view: DagView, start: UInt64, end: UInt64, budget: Budget, mut s: Scratch,
                 trusted: Bool = False) -> TheoryVerdict:
    """Decide the declaration and theory rows of `[start, end)`, from the theory mark, in commit order (KC1.11). Never raises.

    Args:
        view: The bank's check view.
        start: The first row: the view's theory mark.
        end: The end of the range, at most the view's top.
        budget: The pass's allowance.
        s: A scratch; reset first.
        trusted: The range is a statement-only import of a library, its whole class layer in the library's commit
            order (ST9.8): instances and class relations are checked as `check_declaration` does with `trusted`.

    Returns:
        The `THEORY` verdict, with a `SIGNATURE` answer for every theory row it decides.
    """
    var answers = List[AnswerRow]()
    if start != view.theory_mark() or end > view.top() or start > end:
        var refusal = Refusal(RefusalKind.UNREADY, start, 0xFFFF, DETAIL_CHUNK, NO_OPERAND)
        return TheoryVerdict(Verdict(view, start, start, start, 0, List[FactRow](), answers^, kind=VERDICT_THEORY), refusal, 0)
    s.reset()
    s.steps = budget.remaining
    var passed = end
    var stop = Optional[Refusal](None)
    var canon = _Canon()
    var parts = PartNames()
    var classes = ClassCache()
    try:
        var cv = DagCheckView(view)
        var plain = cv.core().root
        if plain == NONE:
            raise fail(RefusalKind.UNREADY, DETAIL_CHUNK)
        var v = DagCheckView.producing(view, plain)
        # Signatures are read strictly: a theory with no SIGNATURE answer, pending or published, is not the root's.
        v.strict = True
        for seq in range(start, end):
            var where = v.locate(seq)
            var table = Int(where >> 32)
            var id = UInt32(where & 0xFFFF_FFFF)
            if table != T_DECL and table != T_THEORY:
                continue
            var mark = s.mark()
            # A refused row's answers are dropped: complete answers only for decided signature theories.
            var row_answers = len(answers)
            try:
                s.below_node = v.count(2, seq)
                s.below_pool = v.count(0, seq)
                s.below_theory = v.count(T_THEORY, seq)
                s.below_dset = v.count(T_DSET, seq)
                if table == T_DECL:
                    # Each declaration is read in its parent's signature theory, decided earlier in the pass or
                    # published before it (TD1.6).
                    var parent = v.decl_parent(id)
                    var sig = v.signature_of(parent)
                    if sig == NONE:
                        # Only a theory below the root, in the logic core's own segment, has no SIGNATURE answer; it
                        # is read in the root's (plain) signature. Any other is not decided yet.
                        if not th_includes(v, s, UInt64(plain), UInt64(parent)):
                            raise fail(RefusalKind.UNREADY, DETAIL_SIGNATURE)
                        sig = plain
                    check_declaration(v, s, sig, id, parts, classes, canon, trusted)
                else:
                    for i in range(th_count(v, s, UInt64(id))):
                        var e = th_entry(v, s, UInt64(id), i)
                        var base: TheoryId
                        try:
                            base = view.segment_base(SegId(UInt32(e >> 32)))
                        except e2:
                            raise _fail(e2)
                        if base.index != NONE and not th_includes(v, s, UInt64(id), UInt64(base.index)):
                            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
                    var sig = _signature_theory(v, s, plain, id, canon)
                    _joined(v, s, sig, UInt64(id), parts)
                    check_merge(v, s, id, classes)
                    # The signature answers (TD1.6): SIGNATURE for every theory row, and for a row that is its own
                    # signature theory its complete ACU_OPERATORS answers, which later rows of this pass read from
                    # the view's pending answers and the checker from the published ones.
                    # A theory below the root, inside the logic core's own segment, gets none: no sequent lives there.
                    if th_includes(v, s, UInt64(id), UInt64(plain)):
                        if sig == id:
                            _signature_answers(v, s, id, canon, answers)
                        # The signature theory is a row below this one, decided earlier in the pass (rows are decided
                        # in sequence order, and the first refusal stops the pass) or published before it; checked.
                        var known = Int(sig) in v.pending[].decided or v.theory_published(sig)
                        if sig != id and sig != plain and not known:
                            raise fail(RefusalKind.UNREADY, DETAIL_SIGNATURE)
                        v.pending[].signature[Int(id)] = sig
                        answers.append(AnswerRow(ANSWER_SIGNATURE, id, NONE, NONE, sig, 0, 1))
            except e:
                stop = Refusal(e.kind, seq, 0xFFFF, e.detail, e.operand)
                passed = seq
                answers.shrink(row_answers)
                break
            s.truncate(mark)
    except e:
        stop = Refusal(e.kind, start, 0xFFFF, e.detail, e.operand)
        passed = start
    var code = refusal_code(stop.value()) if stop else UInt32(0)
    var verdict = Verdict(view, start, end, passed, code, List[FactRow](), answers^, kind=VERDICT_THEORY)
    return TheoryVerdict(verdict^, stop, s.charged)
