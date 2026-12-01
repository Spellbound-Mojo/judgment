"""Validate named law bundles and fill the canonical class-library slot mapping over the bank session.

`schemas`, `validate` and `bundle_from_instance` work over a `Session`, whose current signature is
the bundle's theory.
Visibility is the handles' own liveness (G6) and session ownership (`WRONG_KERNEL`). A law's statement is the
session's `use` of the fact at the slot's type arguments (or, for a fact with no authored statement and no type
arguments, its stored statement), compared with the pattern built in the session as one term, canonical for the
current signature. An ACU law slot must hold the declaration that governs the operator slot's instance: the first of
the constant's ACU operator declarations, in declaration order, whose declared instance's type arguments match the
instance's, and its declared unit at those arguments must be the unit slot's constant.
"""
from std.collections import Dict
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS_RELATION, DECL_FACT, DECL_PROVEN, DagView, DeclId, NONE, T_DECL,
)

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState, _DagSyntax, _begin, _fact_key, _rollback, _mark, _start, _undone, _failed
from ._ws_rows import TypeExpr, _SyntaxGraphView, _same, _settle
from ._ws_replay import _ensure_authored, _same_statement
from ._ws_handles import Class, Declaration, Expr, Fact
from .ws_session import Session
from ._dag_bundle_records import BundleSchema, LawBundle, StatementPattern, _charge, _name_cost
from ._dag_bundle_patterns import _dag_schemas
from ._dag_matching import _acu_declarations, _bind_types, _row, _type_node, _unit_at
from ._dag_store import _own_types
from ._dag_views import K_CONSTANT


def _decl_kind(d: Session, decl: UInt32) raises LibError -> UInt8:
    var kind: UInt8
    try:
        kind = d._state[].ws[][].view().decl_kind(DeclId(decl))
    except e:
        raise _kernel_error("reading the declaration: ", e)
    return kind


def _constant_instance(d: Session, e: Expr) raises LibError:
    # A slot's constant: this session's, live, and a constant at its type arguments without term arguments.
    _same(e._state, d._state)
    var r = _row(d, e.node())
    var arity = -1
    if r.cls == K_CONSTANT:
        ref st = d._state[]
        _begin(st)
        try:
            arity = st.engine.instance_arity(UInt64(r.head), st.work)
        except err:
            raise _failed(st, err, String("reading the constant: ", err))
    if arity != r.arity:
        raise LibError(LibErrorKind.SHAPE, "the slot is not a constant at its type arguments")


def _visible_fact(d: Session, f: Fact) raises LibError:
    _same(f._state, d._state)
    _ = f.declaration()


def _visible_declaration(d: Session, a: Declaration) raises LibError:
    _same(a._state, d._state)
    _ = a.declaration()


def _law_slot(b: LawBundle, name: String, mut budget: Budget) raises LibError -> Tuple[Int, Int]:
    # (0 absent | 1 statement law | 2 ACU law, its index); a name filled twice, in either list, is FORMAT.
    var result = (0, -1)
    for i in range(len(b.laws)):
        _charge(budget, _name_cost(name, b.laws[i][0]))
        if name == b.laws[i][0]:
            if result[0] != 0:
                raise LibError(LibErrorKind.FORMAT, String("Duplicate law slot: ", name))
            result = (1, i)
    for i in range(len(b.acu_laws)):
        _charge(budget, _name_cost(name, b.acu_laws[i][0]))
        if name == b.acu_laws[i][0]:
            if result[0] != 0:
                raise LibError(LibErrorKind.FORMAT, String("Duplicate law slot: ", name))
            result = (2, i)
    return result


def _law_types(b: LawBundle, name: String, mut budget: Budget) raises LibError -> List[TypeExpr]:
    for pair in b.law_type_args:
        _charge(budget, _name_cost(name, pair[0]))
        if pair[0] == name:
            _charge(budget, UInt64(len(pair[1])))
            return pair[1].copy()
    return List[TypeExpr]()


def _govern(mut st: _DagState, candidates: List[UInt32], arity: Int,
            children: List[UInt32]) raises LibError -> Tuple[UInt32, UInt32]:
    for a in candidates:
        var decl = DeclId(a)
        var view = st.engine.w[].view()
        if Int(view.decl_operand(decl, 1)) != arity:
            continue
        var bindings = Dict[UInt32, UInt32]()
        var seen = Dict[UInt64, Bool]()
        var matched = True
        for i in range(arity):
            view = st.engine.w[].view()
            if not _bind_types(st, view.decl_operand(decl, 2 + i), children[i], bindings, seen):
                matched = False
                break
        if not matched:
            continue
        view = st.engine.w[].view()
        var unit = view.acu_unit(decl)
        var at = NONE
        if unit != NONE:
            at = _unit_at(st, unit, bindings)
        return (a, at)
    return (NONE, NONE)


def _governing(d: Session, f: Expr, mut budget: Budget) raises LibError -> Tuple[UInt32, UInt32]:
    # The ACU operator declaration governing a constant's instance and its unit at the instance's type arguments:
    # the first of the constant's declarations whose declared type arguments match; (NONE, NONE) for none, and NONE
    # for the unit when it has none or the unit is no atom to instantiate.
    var acu = _acu_declarations(d, budget)
    return _governing_in(d, acu, f.node(), budget)


def _governing_in(d: Session, acu: Dict[UInt32, List[UInt32]], node: UInt32,
                  mut budget: Budget) raises LibError -> Tuple[UInt32, UInt32]:
    # `_governing` of a constant instance's node over the constants' ACU declarations (`_acu_declarations`).
    var r = _row(d, node)
    if r.cls != K_CONSTANT:
        return (NONE, NONE)
    var known = acu.get(r.decl)
    if not known:
        return (NONE, NONE)
    var candidates = known.value().copy()
    _charge(budget, UInt64(len(candidates)) + 1)
    ref st = d._state[]
    var marks = _start(st)
    var found: Tuple[UInt32, UInt32]
    try:
        found = _govern(st, candidates, r.arity, r.children)
        _settle(st)
    except e:
        raise _undone(st, marks, e, String("reading the ACU declarations: ", e))
    return found


def acu_declaration(session: Session, operator: Expr, mut budget: Budget) raises LibError -> Optional[Declaration]:
    """Find the ACU operator declaration for `operator`, if registered.

    It is the first of the constant's ACU operator declarations, in declaration
    order, whose declared instance's type arguments match the operator's; the
    snapshot's and imports' declarations included.

    Args:
        session: Owning session.
        operator: Binary operator expression.
        budget: Work allowance.

    Returns:
        ACU declaration handle, or None.

    Raises:
        LibError: `WRONG_KERNEL` for another session's operator; `KERNEL` for a stale handle or an unreadable bank;
            `LIMIT`.
    """
    _same(operator._state, session._state)
    var g = _governing(session, operator, budget)
    if g[0] == NONE:
        return None
    return Declaration(session._state, session._state[].epoch, g[0])


def _acu_law(d: Session, b: LawBundle, pattern: StatementPattern,
             mut budget: Budget) raises LibError -> Optional[UInt32]:
    # The exact governing declaration, when its unit at the instance is the unit slot's constant.
    if not b._constant_index(pattern.acu_operator, budget) or not b._constant_index(pattern.acu_unit, budget):
        raise LibError(LibErrorKind.FORMAT, "An ACU pattern requires operator and unit slots")
    var function = b.constant(d, pattern.acu_operator, budget)
    var unit = b.constant(d, pattern.acu_unit, budget)
    _constant_instance(d, function)
    _charge(budget)
    var g = _governing(d, function, budget)
    if g[0] != NONE and g[1] != NONE and g[1] == unit.node():
        return g[0]
    return None


struct _SyntaxComparison(Movable):
    # Exact environment identities retain binder shadowing without copying the whole map for every pair.
    var bound: Dict[UInt32, UInt32]
    var scopes: List[Tuple[Int, UInt32, UInt32]]
    var environments: Dict[Tuple[Int, UInt32, UInt32], Int]
    var results: Dict[Tuple[Int, Int, Int], Bool]

    def __init__(out self):
        self.bound = Dict[UInt32, UInt32]()
        self.scopes = [(0, NONE, NONE)]
        self.environments = Dict[Tuple[Int, UInt32, UInt32], Int]()
        self.results = Dict[Tuple[Int, Int, Int], Bool]()


def _same_authored(st: _DagState, a: Int, b: Int, acu: Dict[UInt32, Bool], mut budget: Budget) raises LibError -> Bool:
    # Whether two authored expressions are the same syntax: the same forms and labels, children pairwise, binders
    # matched (bound variables up to renaming, binder types by node), and leaves by node; an application of an ACU
    # operator's governed instance (its node in `acu`) matches as the multiset of its operands, nested applications of
    # it flattened, since a statement authored from a stored or instantiated node has them in canonical order. The
    # canonical node alone would identify a law with anything it evaluates to (`lt(zero, one)` with `True` once a
    # literal kind binds them); validation compares statements as stated.
    var comparison = _SyntaxComparison()
    return _same_rows(st, a, b, acu, comparison, 0, budget)


def _spine(st: _DagState, row: Int, mut args: List[Int], mut budget: Budget) raises LibError -> Int:
    # An application's head and all its arguments, in order: curried applications (`f(a)(b)`) and one application of
    # several arguments (`f(a, b)`) are one spine, as one kernel node is. The head is returned; `args` is filled.
    var chain = List[Int]()
    var at = row
    while at >= 0 and st.syntax[at].form == 1:
        budget.charge(1)
        chain.append(at)
        at = st.syntax[at].function
    for i in range(len(chain) - 1, -1, -1):
        budget.charge(UInt64(len(st.syntax[chain[i]].args)) + 1)
        for a in st.syntax[chain[i]].args:
            args.append(a)
    return at


def _acu_head(st: _DagState, head: Int, acu: Dict[UInt32, Bool]) -> UInt32:
    # The node of a spine's head when it is an atom of a governed ACU instance (`_governed`), else NONE.
    if head < 0 or st.syntax[head].form != 0:
        return NONE
    var node = st.syntax[head].node
    return node if node in acu else NONE


def _acu_operands(st: _DagState, args: List[Int], function: UInt32, acu: Dict[UInt32, Bool], mut out: List[Int],
                  mut budget: Budget) raises LibError:
    # Flatten in authored order, using a stack rather than the input's nesting as the call stack (G2/G3).
    var pending = List[Int]()
    budget.charge(UInt64(len(args)))
    for i in range(len(args) - 1, -1, -1):
        pending.append(args[i])
    while len(pending):
        budget.charge(1)
        var arg = pending.pop()
        var inner = List[Int]()
        if arg >= 0 and st.syntax[arg].form == 1:
            var head = _spine(st, arg, inner, budget)
            if _acu_head(st, head, acu) == function:
                budget.charge(UInt64(len(inner)))
                for i in range(len(inner) - 1, -1, -1):
                    pending.append(inner[i])
                continue
        out.append(arg)


struct _ComparisonTask(Copyable):
    var a: Int
    var b: Int
    var environment: Int
    var inner: Int
    var mode: Int
    var left: List[Int]
    var right: List[Int]
    var used: List[Bool]
    var i: Int
    var j: Int
    var waiting: Bool
    var binding: UInt32
    var outer: Optional[UInt32]

    def __init__(out self, a: Int, b: Int, environment: Int):
        self.a = a
        self.b = b
        self.environment = environment
        self.inner = environment
        self.mode = 0
        self.left = List[Int]()
        self.right = List[Int]()
        self.used = List[Bool]()
        self.i = 0
        self.j = 0
        self.waiting = False
        self.binding = NONE
        self.outer = None


def _comparison_done(mut work: List[_ComparisonTask], mut comparison: _SyntaxComparison, answer: Bool) -> Bool:
    var task = work.pop()
    if task.binding != NONE:
        if task.outer:
            comparison.bound[task.binding] = task.outer.value()
        else:
            _ = comparison.bound.pop(task.binding, NONE)
    comparison.results[(task.a, task.b, task.environment)] = answer
    return answer


def _same_rows(st: _DagState, a: Int, b: Int, acu: Dict[UInt32, Bool],
               mut comparison: _SyntaxComparison, environment: Int, mut budget: Budget) raises LibError -> Bool:
    # Directed authored-row pairs and exact persistent binder environments: canonical nodes erase syntax that the
    # law validator must retain (LG2). Only completed answers enter the memo. Explicit continuations preserve the
    # ordered/greedy ACU comparisons and avoid recursive descent (G1/G2/G3).
    var work: List[_ComparisonTask] = [_ComparisonTask(a, b, environment)]
    var answer = False
    try:
        while len(work):
            _charge(budget)
            var at = len(work) - 1
            if work[at].mode == 0:
                var xrow = work[at].a
                var yrow = work[at].b
                var env = work[at].environment
                var known = comparison.results.get((xrow, yrow, env))
                if known:
                    _ = work.pop()
                    answer = known.value()
                    continue
                if xrow < 0 or yrow < 0:
                    answer = _comparison_done(work, comparison, xrow == yrow)
                    continue
                ref x = st.syntax[xrow]
                ref y = st.syntax[yrow]
                if x.form != y.form:
                    answer = _comparison_done(work, comparison, False)
                    continue
                if x.form == 0:
                    var same = x.node == y.node
                    var partner = comparison.bound.get(x.local) if x.local != NONE else None
                    if partner:
                        same = partner.value() == y.local
                    answer = _comparison_done(work, comparison, same)
                    continue
                if x.label != y.label:
                    answer = _comparison_done(work, comparison, False)
                    continue
                if x.form == 1:
                    var xa = List[Int]()
                    var ya = List[Int]()
                    var xh = _spine(st, xrow, xa, budget)
                    var yh = _spine(st, yrow, ya, budget)
                    var fx = _acu_head(st, xh, acu)
                    if fx != NONE and fx == _acu_head(st, yh, acu):
                        _acu_operands(st, xa, fx, acu, work[at].left, budget)
                        _acu_operands(st, ya, fx, acu, work[at].right, budget)
                        if len(work[at].left) != len(work[at].right):
                            answer = _comparison_done(work, comparison, False)
                            continue
                        budget.charge(UInt64(len(work[at].right)))
                        work[at].used = List[Bool](length=len(work[at].right), fill=False)
                        work[at].mode = 2
                    else:
                        if len(xa) != len(ya):
                            answer = _comparison_done(work, comparison, False)
                            continue
                        budget.charge(UInt64(len(xa)) + 1)
                        work[at].left.append(xh)
                        work[at].right.append(yh)
                        for i in range(len(xa)):
                            work[at].left.append(xa[i])
                            work[at].right.append(ya[i])
                        work[at].mode = 1
                else:
                    if len(x.args) != len(y.args):
                        answer = _comparison_done(work, comparison, False)
                        continue
                    if x.form == 3 or x.form == 4 or x.form == 7:
                        var tx = st.syntax[x.binder].type_id
                        var ty = st.syntax[y.binder].type_id
                        if tx < 0 or ty < 0 or st.types[tx].node != st.types[ty].node:
                            answer = _comparison_done(work, comparison, False)
                            continue
                        var key = (env, st.syntax[x.binder].local, st.syntax[y.binder].local)
                        var inner = comparison.environments.get(key, 0)
                        if inner == 0:
                            if len(comparison.scopes) == Int.MAX:
                                raise LibError(LibErrorKind.LIMIT, "Too many comparison environments")
                            inner = len(comparison.scopes)
                            comparison.scopes.append(key)
                            comparison.environments[key] = inner
                        work[at].inner = inner
                        work[at].binding = key[1]
                        work[at].outer = comparison.bound.get(key[1])
                        comparison.bound[key[1]] = key[2]
                    budget.charge(UInt64(len(x.args)) + 1)
                    work[at].left.append(x.function)
                    work[at].right.append(y.function)
                    for i in range(len(x.args)):
                        work[at].left.append(x.args[i])
                        work[at].right.append(y.args[i])
                    work[at].mode = 1
                continue
            if work[at].waiting:
                work[at].waiting = False
                if work[at].mode == 1:
                    if not answer:
                        answer = _comparison_done(work, comparison, False)
                        continue
                    work[at].i += 1
                elif answer:
                    work[at].used[work[at].j] = True
                    work[at].i += 1
                    work[at].j = 0
                else:
                    work[at].j += 1
            var i = work[at].i
            if i == len(work[at].left):
                answer = _comparison_done(work, comparison, True)
                continue
            var j = i if work[at].mode == 1 else work[at].j
            if j == len(work[at].right):
                answer = _comparison_done(work, comparison, False)
                continue
            if work[at].mode == 2 and work[at].used[j]:
                work[at].j += 1
                continue
            var next = _ComparisonTask(work[at].left[i], work[at].right[j], work[at].inner)
            work[at].waiting = True
            work.append(next^)
        return answer
    finally:
        # Scope undo is prepaid on entry and must also run after LIMIT; never publish an incomplete comparison.
        while len(work):
            var task = work.pop()
            if task.binding != NONE:
                if task.outer:
                    comparison.bound[task.binding] = task.outer.value()
                else:
                    _ = comparison.bound.pop(task.binding, NONE)



def _authored_if_stored(d: Session, fact: Fact) raises LibError:
    # A snapshot's fact authored from its stored statement (`_ensure_authored`); one the session cannot author keeps
    # none, and is compared by its stored node.
    try:
        _ensure_authored(d._state, fact._decl, fact._part)
    except error:
        if error.kind != LibErrorKind.UNSUPPORTED:
            raise error^


struct _FunctionAtomsVisitor[so: ImmOrigin, oo: MutOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var out: Pointer[Dict[UInt32, Bool], Self.oo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        out_map: Pointer[Dict[UInt32, Bool], Self.oo],
        budget: Pointer[Budget, Self.bo],
    ):
        self.syntax = syntax
        self.out = out_map
        self.budget = budget

    @always_inline
    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        self.budget[].charge(1)
        ref row = self.syntax[][r]
        if row.form == 1:
            var f = row.function
            if f >= 0 and self.syntax[][f].form == 0:
                self.out[][self.syntax[][f].node] = True
        return True


def _function_atoms(st: _DagState, row: Int, mut out: Dict[UInt32, Bool], mut scratch: GraphScratch[UInt8],
                    mut budget: Budget) raises LibError:
    # The nodes of the atoms applied as functions in an authored expression, each distinct row visited once.
    if row < 0:
        return
    var graph = _SyntaxGraphView(Pointer(to=st.syntax))
    var visitor = _FunctionAtomsVisitor(Pointer(to=st.syntax), Pointer(to=out), Pointer(to=budget))
    dag_visit_memoized(graph, row, visitor, scratch, keep_memo=True)


def _governed(d: Session, acu: Dict[UInt32, List[UInt32]], a: Int, b: Int,
              mut budget: Budget) raises LibError -> Dict[UInt32, Bool]:
    # The function atoms of two authored expressions that are instances an ACU operator declaration governs, as
    # `acu_declaration` resolves them: a polymorphic constant is ACU at its declared instances only.
    var atoms = Dict[UInt32, Bool]()
    var scratch = GraphScratch[UInt8]()
    try:
        _function_atoms(d._state[], a, atoms, scratch, budget)
        _function_atoms(d._state[], b, atoms, scratch, budget)
    except e:
        raise LibError(LibErrorKind.LIMIT, String("comparing statements: ", e))
    var governed = Dict[UInt32, Bool]()
    for item in atoms.items():
        if _governing_in(d, acu, item.key, budget)[0] != NONE:
            governed[item.key] = True
    return governed^


def _states(d: Session, fact: Fact, types: List[TypeExpr], expected: Expr, acu: Dict[UInt32, List[UInt32]],
            mut budget: Budget) raises LibError -> Bool:
    # Whether the fact, at the type arguments, states the expected proposition as written (`_same_authored`); an
    # operator made ACU after the law was written does not change its authored text. A snapshot's fact is authored
    # first (`_ensure_authored`); a fact with no authored statement (an import's) is compared by its stored node.
    _same(expected._state, d._state)
    _authored_if_stored(d, fact)
    var authored = Bool(d._state[].tables.fact_rows.get(_fact_key(fact._decl, fact._part)))
    if authored or len(types) > 0:
        var actual = d.use(d.root(), fact, type_args=types).statement()
        var governed = _governed(d, acu, actual._row, expected._row, budget)
        var same: Bool
        try:
            same = _same_authored(d._state[], actual._row, expected._row, governed, budget)
        except e:
            raise LibError(LibErrorKind.LIMIT, String("comparing statements: ", e))
        return same
    var node = fact.statement_node()
    _ = expected.node()
    ref st = d._state[]
    var marks = _start(st)
    var same: Bool
    try:
        same = _same_statement(st, expected._row, node)
    except e:
        raise _undone(st, marks, e, String("comparing statements: ", e))
    _rollback(st, marks)
    return same


def schemas() -> List[BundleSchema]:
    """Return the standard algebraic law-bundle schemas.

    Returns:
        Built-in `BundleSchema` definitions.
    """
    return _dag_schemas()


def validate(session: Session, bundle: LawBundle, schema: BundleSchema, mut budget: Budget) raises LibError:
    """Validate that `bundle` satisfies `schema` in `session`.

    Args:
        session: Owning session.
        bundle: Candidate law bundle.
        schema: Expected schema.
        budget: Work allowance.

    Raises:
        LibError: `FORMAT` for duplicate, missing, or unexpected slots; `SHAPE` for a slot that is not a constant
            instance, a law that is not an axiom or theorem (or an ACU declaration in an ACU slot), a wrong type, a
            wrong ACU declaration, or a misstated law; `WRONG_KERNEL` for another session's bundle or handle;
            `KERNEL` for a stale handle or a refused instance; `UNSUPPORTED` for type arguments on a law with no
            authored statement; `LIMIT`. Slot diagnostics identify the failing constant or law. Generic schemas
            check liveness and supplied type arguments without asserting particular law statements.
    """
    _same(bundle._state, session._state)
    _charge(budget, _name_cost(bundle.schema, schema.name))
    # The constants' ACU declarations, read once for every statement slot.
    var acu = _acu_declarations(session, budget)
    if bundle.schema != schema.name:
        raise LibError(LibErrorKind.FORMAT, "Bundle and schema names differ")
    var generic = schema.name == "Generic"
    var constant_names = Dict[String, Bool]()
    var law_names = Dict[String, Bool]()
    for slot in schema.constants:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in constant_names:
            raise LibError(LibErrorKind.FORMAT, String("Duplicate schema constant: ", slot[0]))
        constant_names[slot[0]] = True
    for slot in schema.laws:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in law_names:
            raise LibError(LibErrorKind.FORMAT, String("Duplicate schema law: ", slot[0]))
        law_names[slot[0]] = True
    var filled = Dict[String, Bool]()
    for slot in bundle.constants:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in filled or (not generic and slot[0] not in constant_names):
            raise LibError(LibErrorKind.FORMAT, String("Duplicate or unexpected constant slot: ", slot[0]))
        filled[slot[0]] = True
        try:
            _constant_instance(session, slot[1])
        except error:
            raise error._with_message(String("Constant ", slot[0], ": ", error.message))
    var law_filled = Dict[String, Bool]()
    for slot in bundle.laws:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in law_filled or (not generic and slot[0] not in law_names):
            raise LibError(LibErrorKind.FORMAT, String("Duplicate or unexpected law slot: ", slot[0]))
        law_filled[slot[0]] = True
        try:
            _visible_fact(session, slot[1])
        except error:
            raise error._with_message(String("Law ", slot[0], ": ", error.message))
        var kind = _decl_kind(session, slot[1]._decl)
        if slot[1]._part != 0 or (kind != DECL_AXIOM and kind != DECL_PROVEN and kind != DECL_FACT):
            raise LibError(LibErrorKind.SHAPE, String("Law ", slot[0], " is not a theorem, axiom, or fact"))
    for slot in bundle.acu_laws:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in law_filled or (not generic and slot[0] not in law_names):
            raise LibError(LibErrorKind.FORMAT, String("Duplicate or unexpected law slot: ", slot[0]))
        law_filled[slot[0]] = True
        try:
            _visible_declaration(session, slot[1])
        except error:
            raise error._with_message(String("Law ", slot[0], ": ", error.message))
        if _decl_kind(session, slot[1]._decl) != DECL_ACU_OPERATOR:
            raise LibError(LibErrorKind.SHAPE, String("Law ", slot[0], " is not an ACU declaration"))
    var typed = Dict[String, Bool]()
    for slot in bundle.law_type_args:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[0] in typed or slot[0] not in law_filled:
            raise LibError(LibErrorKind.FORMAT, String("Duplicate or absent law type-argument slot: ", slot[0]))
        typed[slot[0]] = True
        for t in slot[1]:
            _charge(budget)
            _same(t._state, session._state)
            _ = t.node()
    if generic:
        # Generic imposes no statement pattern, but every supplied instance must still be admissible. Unspecified
        # arguments retain the scheme: the fact's own type parameters.
        for slot in bundle.acu_laws:
            _charge(budget)
            if slot[0] in typed:
                raise LibError(LibErrorKind.FORMAT, String("ACU declarations have no law type arguments: ", slot[0]))
        for slot in bundle.laws:
            _charge(budget)
            var types = _law_types(bundle, slot[0], budget)
            if slot[0] not in typed:
                types = _own_types(session, slot[1], budget)
            _charge(budget, UInt64(len(types)) + 1)
            _authored_if_stored(session, slot[1])
            var authored = Bool(session._state[].tables.fact_rows.get(_fact_key(slot[1]._decl, slot[1]._part)))
            if not authored and len(types) == 0:
                continue
            try:
                _ = session.use(session.root(), slot[1], type_args=types)
            except error:
                raise error._with_message(String("Law ", slot[0], ": ", error.message))
    for slot in schema.constants:
        _charge(budget)
        var at = bundle._constant_index(slot[0], budget)
        if not at:
            if slot[1].optional:
                continue
            raise LibError(LibErrorKind.FORMAT, String("Missing constant slot: ", slot[0]))
        var actual = bundle.constant(session, slot[0], budget)
        var expected = slot[1].build(session, bundle, budget)
        _same(expected._state, session._state)
        var memo = Dict[UInt32, UInt32]()
        var correct = _type_node(session, actual, memo) == expected.node()
        if not correct:
            raise LibError(LibErrorKind.SHAPE, String("Wrong type in constant slot: ", slot[0]))
    var domain = Bool(bundle._constant_index("domain", budget))
    for slot in schema.laws:
        _charge(budget)
        var at = _law_slot(bundle, slot[0], budget)
        if slot[1].requires_domain and not domain:
            if at[0] != 0:
                raise LibError(LibErrorKind.FORMAT, String("Domain closure law without a domain: ", slot[0]))
            continue
        if at[0] == 0:
            raise LibError(LibErrorKind.FORMAT, String("Missing law slot: ", slot[0]))
        if generic:
            continue
        if not slot[1].build:
            if at[0] != 2:
                raise LibError(LibErrorKind.SHAPE, String("Wrong ACU declaration in law slot: ", slot[0]))
            var law = _acu_law(session, bundle, slot[1], budget)
            if not law or law.value() != bundle.acu_laws[at[1]][1]._decl:
                raise LibError(LibErrorKind.SHAPE, String("Wrong ACU declaration in law slot: ", slot[0]))
            if len(_law_types(bundle, slot[0], budget)):
                raise LibError(LibErrorKind.FORMAT, String("ACU type arguments come from the operator slot: ", slot[0]))
            continue
        if at[0] != 1:
            raise LibError(LibErrorKind.SHAPE, String("Misstated law slot: ", slot[0], " holds an ACU declaration"))
        var expected = slot[1].build.value()(session, bundle, budget)
        var type_args = _law_types(bundle, slot[0], budget)
        var same: Bool
        try:
            same = _states(session, bundle.laws[at[1]][1], type_args, expected, acu, budget)
        except error:
            raise error._with_message(String("Law ", slot[0], ": ", error.message))
        if not same:
            raise LibError(LibErrorKind.SHAPE, String("Misstated law slot: ", slot[0]))


struct _ClassClosureGraphView[vo: ImmOrigin, ro: ImmOrigin](GraphView, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var relations: Pointer[List[Tuple[UInt32, UInt32]], Self.ro]

    def __init__(out self, view: Pointer[DagView, Self.vo], relations: Pointer[List[Tuple[UInt32, UInt32]], Self.ro]):
        self.view = view
        self.relations = relations

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    def child_count(self, node: UInt32) raises LibError -> Int:
        var supers = Int(self.view[].decl_operand(DeclId(node), 1))
        var rels = 0
        for rel in self.relations[]:
            if rel[0] == node:
                rels += 1
        return supers + rels

    def child(self, node: UInt32, index: Int) raises LibError -> UInt32:
        var supers = Int(self.view[].decl_operand(DeclId(node), 1))
        if index < supers:
            return self.view[].decl_operand(DeclId(node), 2 + index)
        var target = index - supers
        var seen = 0
        for rel in self.relations[]:
            if rel[0] == node:
                if seen == target:
                    return rel[1]
                seen += 1
        return node


struct _ClassClosureVisitor[vo: ImmOrigin, ro: MutOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var result: Pointer[Dict[UInt32, Bool], Self.ro]
    var budget: Pointer[Budget, Self.bo]
    var relation_count: Int
    var exhausted: Bool

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        result: Pointer[Dict[UInt32, Bool], Self.ro],
        budget: Pointer[Budget, Self.bo],
        relation_count: Int,
    ):
        self.view = view
        self.result = result
        self.budget = budget
        self.relation_count = relation_count
        self.exhausted = False

    def visit(mut self, node: UInt32) raises LibError -> Bool:
        if self.exhausted:
            return False
        try:
            self.budget[].charge(1)
        except:
            self.exhausted = True
            return False
        # A class's operands (`S*D;*D;R`): its name, its superclasses, its parameters, its axiom.
        var supers = Int(self.view[].decl_operand(DeclId(node), 1))
        var params = Int(self.view[].decl_operand(DeclId(node), 2 + supers))
        for i in range(params):
            self.result[][self.view[].decl_operand(DeclId(node), 3 + supers + i)] = True
        try:
            self.budget[].charge(UInt64(supers + params + self.relation_count))
        except:
            self.exhausted = True
            return False
        return True


def _closure(st: _DagState, count: Int, classes: List[UInt32], mut result: Dict[UInt32, Bool],
             mut budget: Budget) raises LibError -> Bool:
    # The closure's parameters into `result`, charging each visited class and its operands as it goes; False when the
    # allowance runs out first.
    var view = st.ws[][].view()
    var relations = List[Tuple[UInt32, UInt32]]()
    for i in range(count):
        if view.decl_kind(DeclId(UInt32(i))) == DECL_CLASS_RELATION:
            relations.append((view.decl_operand(DeclId(UInt32(i)), 0), view.decl_operand(DeclId(UInt32(i)), 1)))
    var graph = _ClassClosureGraphView(Pointer(to=view), Pointer(to=relations))
    var visitor = _ClassClosureVisitor(Pointer(to=view), Pointer(to=result), Pointer(to=budget), len(relations))
    var scratch = GraphScratch[UInt8]()
    for c in classes:
        if visitor.exhausted:
            return False
        dag_visit_memoized(graph, c, visitor, scratch, keep_memo=True)
    return not visitor.exhausted


def _class_parameters(d: Session, classes: List[UInt32],
                      mut budget: Budget) raises LibError -> Dict[UInt32, Bool]:
    # The parameters of the classes' superclass closure: declared superclasses and later class relations.
    var count: Int
    try:
        var view = d._state[].ws[][].view()
        count = Int(view.counts_at(view.top())[T_DECL])
    except e:
        raise _kernel_error("reading the declarations: ", e)
    _charge(budget, UInt64(count) + 1)
    var result = Dict[UInt32, Bool]()
    var paid = True
    var failed = False
    var cause = Optional[LibError]()
    try:
        paid = _closure(d._state[], count, classes, result, budget)
    except e:
        failed = True
        cause = _kernel_error("", e)
    if failed:
        raise _kernel_error("reading the classes: ", cause.value())
    if not paid:
        raise LibError(LibErrorKind.LIMIT, "class closure work: the allowance is exhausted")
    return result^


def bundle_from_instance(session: Session, schema: BundleSchema, carrier: TypeExpr,
                         classes: List[Tuple[String, Class]], mut budget: Budget) raises LibError -> LawBundle:
    """Assemble and validate a `LawBundle` from class instances for `carrier`.

    Args:
        session: Owning session.
        schema: Target schema.
        carrier: Carrier type expression.
        classes: Named classes providing instances.
        budget: Work allowance.

    Returns:
        Validated `LawBundle`.

    Raises:
        LibError: `FORMAT` for missing mappings; `SHAPE` for a carrier outside a class, wrong types, or misstated
            laws; `WRONG_KERNEL`, `KERNEL`, or `LIMIT` as `validate`. A refusal leaves the session as it was
            (the membership evidence made on the way is dropped).
    """
    ref st = session._state[]
    # Atomic (G9): the membership evidence and instances made on the way are dropped if any later check refuses.
    var marks = _mark(st)
    try:
        return _bundle_from_instance(session, schema, carrier, classes, budget)
    except error:
        _rollback(st, marks)
        raise error^


def _bundle_from_instance(d: Session, schema: BundleSchema, carrier: TypeExpr,
                          classes: List[Tuple[String, Class]],
                          mut budget: Budget) raises LibError -> LawBundle:
    _same(carrier._state, d._state)
    _ = carrier.node()
    if len(classes) == 0:
        raise LibError(LibErrorKind.FORMAT, "A class bundle needs a library mapping")
    var decls = List[UInt32]()
    for pair in classes:
        _charge(budget, UInt64(pair[0].byte_length()) + 1)
        _same(pair[1]._state, d._state)
        _ = pair[1].name()
        var admissible = True
        try:
            _ = d.of_class(carrier, pair[1])
        except error:
            if error.kind != LibErrorKind.KERNEL:
                raise error^
            admissible = False
        if not admissible:
            raise LibError(LibErrorKind.SHAPE, String("Carrier does not inhabit class mapping: ", pair[0]))
        decls.append(pair[1]._decl)
    var parameters = _class_parameters(d, decls, budget)
    _charge(budget, UInt64(schema.name.byte_length()))
    var result = LawBundle(d, schema.name, [], [])
    for slot in schema.constants:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[1].optional:
            continue
        var found: Optional[Expr] = None
        for pair in classes:
            _charge(budget, _name_cost(pair[0], slot[0]))
            var candidate: Optional[Expr] = None
            try:
                candidate = d.import_symbol(String(pair[0], ".", slot[0]), [carrier])
            except error:
                # An unknown name, or a constant that is not a one-parameter class operation, maps nothing here.
                if error.kind != LibErrorKind.NO_MATCH and error.kind != LibErrorKind.SHAPE:
                    raise error^
            if candidate and _row(d, candidate.value().node()).decl in parameters:
                found = candidate
                break
        if not found:
            raise LibError(LibErrorKind.FORMAT, String("Missing class constant mapping: ", slot[0]))
        result.constants.append((slot[0], found.value()))
    for slot in schema.laws:
        _charge(budget, UInt64(slot[0].byte_length()) + 1)
        if slot[1].requires_domain:
            continue
        if not slot[1].build:
            var law = _acu_law(d, result, slot[1], budget)
            if not law:
                raise LibError(LibErrorKind.FORMAT, String("Missing class law mapping: ", slot[0]))
            result.acu_laws.append((slot[0], Declaration(d._state, d._state[].epoch, law.value())))
            continue
        var found: Optional[Fact] = None
        for pair in classes:
            _charge(budget, _name_cost(pair[0], slot[0]))
            # A fact the session registered, else the snapshot's (`import_fact`).
            try:
                found = d.fact(String(pair[0], ".", slot[0]))
            except error:
                if error.kind != LibErrorKind.NO_MATCH:
                    raise error^
            if not found:
                try:
                    found = d.import_fact(String(pair[0], ".", slot[0]))
                except error:
                    if error.kind != LibErrorKind.NO_MATCH:
                        raise error^
            if found:
                break
        if not found:
            raise LibError(LibErrorKind.FORMAT, String("Missing class law mapping: ", slot[0]))
        result.laws.append((slot[0], found.value()))
        var own = _own_types(d, found.value(), budget)
        var actual = List[TypeExpr]()
        for _ in own:
            _charge(budget)
            actual.append(carrier)
        result.law_type_args.append((slot[0], actual^))
    validate(d, result, schema, budget)
    return result^
