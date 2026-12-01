"""The construction engine, building into scratch (KC1.8; C1.1, C1.2).

The engine reads a view and writes only a scratch. One iterative engine
performs every rebuild, on explicit stacks in the scratch (G2), in one
signature:

- `INSTANTIATE` replaces bound variable `d` (at binder depth `d`) by a
  value lifted by `d`, and lowers the bound variables above it (β);
- `ABSTRACT` replaces a local by bound variable `d`, and raises the others;
- `SHIFT` adds an amount to the bound variables at or above `d`;
- `SUBST_TYPES` replaces type variables in constant instances and binder
  types; `SUBST_LOCALS` replaces locals by bound-closed terms;
  `SUBSTITUTE` does both at once (`inst`, Definition Q-8);
- `REBUILD` rebuilds a term canonically for the signature (LIFT).

Each job rebuilds through the canonical application step (`app_step`),
which flattens applications, schedules a β-step as an `INSTANTIATE` job,
applies the ACU step to an ACU instance's spine, and evaluates literal
operations (Definition C-3). Every node the engine makes goes through
`make_node`, which maps it to the view's id when the view holds it.

Termination: β terminates by strong normalization of
the simply typed λ-calculus on the well-typed inputs the checks pass in
(Theorem C-8), canonical construction by the canonical-form theorems.
No driver checks this; one budget unit per step backstops it (G3).
"""
from std.memory import Pointer

from fp.adt import GraphVisitor, dag_visit_memoized
from termbank import fnv1a64
from apn_mojo import Integer

from .checker_base import (
    CheckFail, NONE, NO_REF, Ref, RefusalKind, fail, is_scratch,
    K_BOUND, K_LOCAL, K_LAMBDA, K_LET, K_APPLY, K_TVAR, K_CONSTANT, K_TYPE_CONSTRUCTOR, K_LITERAL, K_CLASS, K_FOREIGN,
    LOCAL_FLAG, TVAR_FLAG, OP_ZERO, OP_ONE, OP_ADD, OP_MUL, OP_NEG, OP_INV, OP_POW, OP_LT, OP_LE, OP_INDET,
    OP_COEFF, OP_EQ, DETAIL_ILL_FORMED, DETAIL_BROKEN, DETAIL_ANSWER, DETAIL_SCRATCH_ANSWER, DETAIL_ENCODING,
    DETAIL_SCRATCH, DETAIL_BUDGET, TAG_INFO, FACT_CANONICAL, DECL_TYPE_DEFINITION, DECL_SPECIFICATION, DECL_CLASS,
)
from .checker_graph import _RefGraphView, _ref_class
from .checker_view import CheckView
from .checker_scratch import Scratch, SNode, Frame, Job, charge_steps
from .checker_terms import (
    t_head, t_arity, t_child, t_payload, t_loose, t_flags, t_class, t_decl, t_spooled, is_type_ref, make_node, make_leaf,
    local_of, make_bvar, make_pooled_leaf, read_payload_bytes, sort_refs, type_params,
)
from .codec import MAX_LITERAL_BYTES
from .errors import ErrorKind, KernelError
from .limits import Call, Limits
from .literal_values import LiteralImpl, LiteralValue, PolyValue
from .checker_answers import member_decls
from .checker_base import SortAnswer
from .literals import (
    _fold_step, coeff, decode, encode_into, encoded_length, equal, indet, inv, is_one, is_zero, less, less_equal, neg,
    power, unit_value,
)

# ------------------------------------------------------------------- job kinds

comptime J_INSTANTIATE: UInt8 = 0
"""Replace bound variable `d` by the job's value."""
comptime J_ABSTRACT: UInt8 = 1
"""Replace a local by bound variable `d`."""
comptime J_SHIFT: UInt8 = 2
"""Raise the bound variables at or above `d`."""
comptime J_SUBST_TYPES: UInt8 = 3
"""Replace type variables."""
comptime J_SUBST_LOCALS: UInt8 = 4
"""Replace locals by bound-closed terms."""
comptime J_SUBSTITUTE: UInt8 = 5
"""Replace type variables and locals at once."""
comptime J_REBUILD: UInt8 = 6
"""Rebuild canonically for the signature."""
comptime J_TYPES: UInt8 = 7
"""A type substitution on types only (`subst_type`); never on the engine's stack."""

comptime _VISIT: UInt8 = 0
comptime _BUILD: UInt8 = 1
comptime _MEMO: UInt8 = 2
comptime _BETA: UInt8 = 3

comptime TAG_ENGINE: UInt64 = 1 << 56
"""Row-memo keys of the engine's results: `TAG_ENGINE | job << 32 | depth`, node."""
comptime TAG_INST: UInt64 = 2 << 56
"""Row-memo keys of instance information: `TAG_INST | signature`, instance."""
comptime TAG_INST_UNIT: UInt64 = 3 << 56
"""Row-memo keys of an instance's unit."""
comptime TAG_INST_CARRIER: UInt64 = 4 << 56
"""Row-memo keys of an ACU instance's carrier."""
comptime TAG_INST_COST: UInt64 = 7 << 56
"""Row-memo keys of what computing an instance's information charged, replayed on a hit."""
comptime TAG_TYPES: UInt64 = 5 << 56
"""Row-memo keys of type substitutions: `TAG_TYPES | job`, type."""


@fieldwise_init
struct InstInfo(ImplicitlyCopyable, TrivialRegisterPassable):
    """What a constant instance `c[τ̄]` is in a signature (Definitions T-6, T-7; `records.InstanceInfo`)."""

    var acu: UInt32
    """Its ACU operator declaration, or `NONE`."""
    var unit: Ref
    """The ACU operator's unit at the instance, or `NO_REF`."""
    var carrier: Ref
    """The ACU operator's carrier at the instance, or `NO_REF`."""
    var kind: UInt32
    """The literal kind it is bound to, or `NONE`."""
    var op: Int
    """The `LiteralOp` code it is bound to, or -1."""


# ------------------------------------------------------------------- the jobs


def new_job(mut s: Scratch, kind: UInt8, value: Ref = NO_REF, local: UInt64 = 0, amount: UInt32 = 0) -> UInt32:
    """Add a job without a substitution.

    Args:
        s: The scratch.
        kind: The job's kind.
        value: `INSTANTIATE`'s value.
        local: `ABSTRACT`'s local, a `LOCAL` row.
        amount: `SHIFT`'s amount.

    Returns:
        The job.
    """
    s.jobs.append(Job(kind, value, local, amount, 0, 0, 0))
    return UInt32(len(s.jobs) - 1)


def new_map_job(mut s: Scratch, kind: UInt8, map_start: Int, type_pairs: Int, local_pairs: Int) raises CheckFail -> UInt32:
    """Add a substitution job whose pairs the caller pushed on `s.words`, which must keep them while the job runs.

    The pairs are `(type variable, type)` for the first `type_pairs`, then
    `(local, bound-closed term)`.

    Args:
        s: The scratch.
        kind: `SUBST_TYPES`, `SUBST_LOCALS`, `SUBSTITUTE` or `TYPES`.
        map_start: The first pair's first word.
        type_pairs: How many type pairs.
        local_pairs: How many local pairs.

    Returns:
        The job.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`.
    """
    var count = type_pairs + local_pairs
    if UInt64(len(s.jobs)) >= UInt64(UInt32.MAX) or UInt64(map_start) + UInt64(count) * 2 > UInt64(UInt32.MAX):
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    s.charge(UInt64(count))
    s.room(UInt64(count) * 42)
    var id = UInt32(len(s.jobs))
    s.jobs.append(Job(kind, NO_REF, 0, 0, UInt32(map_start), UInt32(count), UInt32(type_pairs)))
    # Reverse insertion preserves the first pair when internal callers repeat a key.
    # The key space separates locals from type variables, even when their numeric ids coincide.
    for i in range(count - 1, -1, -1):
        var tag = UInt64(id) * 2 + UInt64(i >= type_pairs)
        s.map_index.put(tag, s.words[map_start + 2 * i], s.words[map_start + 2 * i + 1])
    s.room()
    return id


def _visit(mut s: Scratch, job: UInt32, node: Ref, depth: UInt32):
    s.frames.append(Frame(_VISIT, job, node, depth, 0))


def _skip[V: CheckView](v: V, s: Scratch, sig: UInt32, job: Job, node: Ref, depth: UInt32) raises CheckFail -> Bool:
    # The nodes each kind of job leaves unchanged.
    var k = job.kind
    if k == J_INSTANTIATE or k == J_SHIFT:
        return t_loose(v, s, node) <= depth
    if k == J_ABSTRACT:
        return t_loose(v, s, node) <= depth and t_flags(v, s, node) & LOCAL_FLAG == 0
    if k == J_SUBST_TYPES:
        return t_flags(v, s, node) & TVAR_FLAG == 0
    if k == J_SUBST_LOCALS:
        return t_flags(v, s, node) & LOCAL_FLAG == 0
    if k == J_SUBSTITUTE:
        return t_flags(v, s, node) & (LOCAL_FLAG | TVAR_FLAG) == 0
    # REBUILD: a type is canonical everywhere, and so is a node already known canonical for the signature.
    if is_type_ref(v, s, node):
        return True
    var known = s.memo.get(TAG_INFO | UInt64(sig), node)
    return known != UInt64.MAX and s.infos[Int(known)].flags & FACT_CANONICAL != 0


def _local_image(s: Scratch, job: UInt32, local: UInt64) -> Ref:
    # The job's exact local mapping, separated from its type-variable mappings.
    var image = s.map_index.get(UInt64(job) * 2 + 1, local)
    return NO_REF if image == UInt64.MAX else image


def run[V: CheckView](v: V, mut s: Scratch, sig: UInt32, base: Int) raises CheckFail:
    """Take steps until the stack is back at `base`; the result is on top of `s.values`.

    Termination: see the module's docstring. One unit per step (G3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        base: The stack height to return to.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `ILL_TYPED` for an ill-formed input; `UNREADY`.
    """
    while len(s.frames) > base:
        s.charge(1)
        var f = s.frames.pop()
        if f.kind == _VISIT:
            _step_visit(v, s, sig, f)
        elif f.kind == _BUILD:
            _step_build(v, s, sig, f)
        elif f.kind == _MEMO:
            var result = s.values[len(s.values) - 1]
            s.memo.put(TAG_ENGINE | (UInt64(f.job) << 32) | UInt64(f.depth), f.node, result)
        elif f.kind == _BETA:
            # The instantiation's result is the function; the arguments that waited are below it.
            var result = s.values.pop()
            _ = app_step(v, s, sig, result, Int(f.count))
        else:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        if len(s.frames) > 1 << 24:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)


def _step_visit[V: CheckView](v: V, mut s: Scratch, sig: UInt32, f: Frame) raises CheckFail:
    var job = s.jobs[Int(f.job)]
    var node = f.node
    if _skip(v, s, sig, job, node, f.depth):
        s.values.append(node)
        return
    var key = TAG_ENGINE | (UInt64(f.job) << 32) | UInt64(f.depth)
    var hit = s.memo.get(key, node)
    if hit != UInt64.MAX:
        s.values.append(hit)
        return
    var kind = job.kind
    if (kind == J_SUBST_TYPES or kind == J_SUBSTITUTE) and is_type_ref(v, s, node):
        # A type has no bound variable: its image is memoized like a rebuilt node's.
        var image = subst_type(v, s, f.job, node)
        s.memo.put(key, node, image)
        s.values.append(image)
        return
    var c = t_class(v, s, node)
    if c == K_BOUND:
        var index = UInt32(t_payload(v, s, node))
        if kind == J_INSTANTIATE:
            if index == f.depth:
                var value = job.value
                if f.depth == 0 or t_loose(v, s, value) == 0:
                    s.values.append(value)
                else:
                    var shift = new_job(s, J_SHIFT, amount=f.depth)
                    s.frames.append(Frame(_MEMO, f.job, node, f.depth, 0))
                    _visit(s, shift, value, 0)
            elif index > f.depth:
                s.values.append(make_bvar(v, s, Int(index) - 1))
            else:
                s.values.append(node)
        elif kind == J_ABSTRACT:
            s.values.append(make_bvar(v, s, Int(index) + 1) if index >= f.depth else node)
        elif kind == J_SHIFT:
            s.values.append(make_bvar(v, s, Int(index) + Int(job.amount)) if index >= f.depth else node)
        else:
            s.values.append(node)
        return
    if c == K_LOCAL:
        var local = t_payload(v, s, node)
        if kind == J_ABSTRACT:
            s.values.append(make_bvar(v, s, Int(f.depth)) if local == job.local else node)
        elif kind == J_SUBST_LOCALS or kind == J_SUBSTITUTE:
            var image = _local_image(s, f.job, local)
            s.values.append(image if image != NO_REF else node)
        else:
            s.values.append(node)
        return
    var count = t_arity(v, s, node)
    if count == 0:
        # An atom: a constant instance without type arguments, or a literal; canonical everywhere.
        s.values.append(node)
        return
    var binder = c == K_LAMBDA or c == K_LET
    s.frames.append(Frame(_MEMO, f.job, node, f.depth, 0))
    s.frames.append(Frame(_BUILD, f.job, node, f.depth, UInt32(count)))
    s.charge(UInt64(count))
    var i = count - 1
    while i >= 0:
        var a = t_child(v, s, node, i)
        _visit(s, f.job, a, f.depth + 1 if binder and i == count - 1 else f.depth)
        i -= 1


def _step_build[V: CheckView](v: V, mut s: Scratch, sig: UInt32, f: Frame) raises CheckFail:
    var node = f.node
    var count = Int(f.count)
    var start = len(s.values) - count
    var changed = False
    for i in range(count):
        if s.values[start + i] != t_child(v, s, node, i):
            changed = True
            break
    var kind = s.jobs[Int(f.job)].kind
    var rebuild = kind == J_REBUILD
    var h = t_head(v, s, node)
    var c = v.head_class(h)
    if c != K_APPLY or (not changed and not rebuild):
        var result = node
        if changed or rebuild:
            if c == K_CONSTANT:
                var decl = v.head_decl(h)
                var arity = type_arity(v, s, h)
                if arity > count:
                    raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
                s.charge(UInt64(count))
                var base = len(s.refs)
                for i in range(arity):
                    s.refs.append(s.values[start + i])
                var instance = make_node(v, s, h, 0, 0, base)
                # The arguments of an ACU spine are operands, whatever the rebuilt instance is (Definition Y-15).
                var operands = False
                if count - arity >= 3 and changed:
                    var same = True
                    for i in range(arity):
                        if s.values[start + i] != t_child(v, s, node, i):
                            same = False
                    if not same:
                        var b2 = len(s.refs)
                        for i in range(arity):
                            s.refs.append(t_child(v, s, node, i))
                        var source = make_node(v, s, h, 0, 0, b2)
                        operands = instance_info(v, s, sig, source).acu != NONE
                # The term arguments go on `s.values` for `const_spine`, replacing the children.
                var n = count - arity
                for i in range(n):
                    s.values[start + i] = s.values[start + arity + i]
                s.values.shrink(start + n)
                result = const_spine(v, s, sig, instance, decl, n, operands)
                s.values.shrink(start)
                s.values.append(result)
                return
            elif changed:
                var base = len(s.refs)
                for i in range(count):
                    s.refs.append(s.values[start + i])
                result = make_node(v, s, h, t_payload(v, s, node), 0, base)
        s.values.shrink(start)
        s.values.append(result)
        return
    # An application: the function leaves the stack, and its arguments stay for the application step.
    var head_fn = s.values[start]
    for i in range(start, len(s.values) - 1):
        s.values[i] = s.values[i + 1]
    _ = s.values.pop()
    _ = app_step(v, s, sig, head_fn, count - 1)


# ------------------------------------------------------- the application step


def app_step[V: CheckView](v: V, mut s: Scratch, sig: UInt32, f0: Ref, n0: Int) raises CheckFail -> Bool:
    """Build `f(ā)` canonically, where `ā` are the top `n` values: flatten, β, then the constant's step.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        f0: The function, canonical.
        n0: How many arguments, canonical, are on top of `s.values`.

    Returns:
        True when the result is pushed on `s.values`; False when a β-step was scheduled, whose result `run` pushes.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `ILL_TYPED` for a type, a class or a foreign head in function position.
    """
    var f = f0
    var n = n0
    while True:
        s.charge(1)
        if n == 0:
            s.values.append(f)
            return True
        var start = len(s.values) - n
        var c = t_class(v, s, f)
        if c == K_APPLY:
            # Flatten: the application's arguments go below `ā`, and its function is the new `f`.
            var prefix = t_arity(v, s, f)
            s.charge(UInt64(prefix + n))
            var base = len(s.refs)
            for i in range(start, len(s.values)):
                s.refs.append(s.values[i])
            s.values.shrink(start)
            for i in range(1, prefix):
                s.values.append(t_child(v, s, f, i))
            for i in range(base, len(s.refs)):
                s.values.append(s.refs[i])
            s.refs.shrink(base)
            f = t_child(v, s, f, 0)
            n = n + prefix - 1
            continue
        if c == K_LAMBDA:
            # β: the first argument is the instantiation's value; the others wait on the stack for its result.
            s.charge(UInt64(n))
            var body = t_child(v, s, f, 1)
            var value = s.values[start]
            for i in range(start, len(s.values) - 1):
                s.values[i] = s.values[i + 1]
            _ = s.values.pop()
            var job = new_job(s, J_INSTANTIATE, value=value)
            s.frames.append(Frame(_BETA, job, f, 0, UInt32(n - 1)))
            _visit(s, job, body, 0)
            return False
        if c == K_CONSTANT:
            var result = const_spine(v, s, sig, f, t_decl(v, s, f), n, False)
            s.values.shrink(start)
            s.values.append(result)
            return True
        if c == K_BOUND or c == K_LOCAL or c == K_LET or c == K_LITERAL:
            # An application node: its function is neither an application, a λ, nor a constant.
            var base = len(s.refs)
            s.refs.append(f)
            for i in range(start, len(s.values)):
                s.refs.append(s.values[i])
            var result = make_node(v, s, v.core().app, 0, 0, base)
            s.values.shrink(start)
            s.values.append(result)
            return True
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)


def const_spine[V: CheckView](v: V, mut s: Scratch, sig: UInt32, f: Ref, decl: UInt32, n: Int, operands: Bool) raises CheckFail -> Ref:
    """Build a constant's spine canonically: the ACU step, literal evaluation, or the plain spine (C1.1, steps 3 to 5).

    The new arguments are the top `n` values; they stay there, and the caller pops them.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        f: The constant's spine or instance, canonical.
        decl: The constant.
        n: How many more arguments, canonical, are on top of `s.values`.
        operands: Whether the spine rebuilds an ACU spine, whose term arguments are operands even where the instance is no longer ACU.

    Returns:
        The canonical node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `UNREADY`; `ILL_TYPED`.
    """
    var arity = type_arity(v, s, t_head(v, s, f))
    var prefix = t_arity(v, s, f)
    if prefix < arity:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    s.charge(UInt64(prefix + n))
    # The spine on `s.refs`: the instance's type arguments, then every term argument.
    var base = len(s.refs)
    for i in range(prefix):
        s.refs.append(t_child(v, s, f, i))
    var vstart = len(s.values) - n
    for i in range(n):
        s.refs.append(s.values[vstart + i])
    var h = t_head(v, s, f)
    var instance = f
    if prefix != arity:
        var b2 = len(s.refs)
        for i in range(arity):
            s.refs.append(s.refs[base + i])
        instance = make_node(v, s, h, 0, 0, b2)
    var inst = instance_info(v, s, sig, instance)
    var terms = prefix + n - arity
    var result: Ref
    if inst.acu != NONE and terms >= 2:
        result = _acu_step(v, s, sig, inst, instance, base, arity)
    elif terms > 2 and (operands or _binary_operator(v, s, decl, base, arity)):
        # A flat spine of an operator that is no longer ACU is read nested to the right (Definition Y-15).
        var last = len(s.refs)
        s.values.append(s.refs[last - 2])
        s.values.append(s.refs[last - 1])
        var r = const_spine(v, s, sig, instance, decl, 2, False)
        s.values.shrink(len(s.values) - 2)
        var i = last - 3
        while i >= base + arity:
            s.values.append(s.refs[i])
            s.values.append(r)
            r = const_spine(v, s, sig, instance, decl, 2, False)
            s.values.shrink(len(s.values) - 2)
            i -= 1
        result = r
    else:
        var evaluated = _evaluate(v, s, sig, inst, decl, instance, base + arity, terms)
        if evaluated != NO_REF:
            result = evaluated
        else:
            result = make_node(v, s, h, 0, 0, base)
    s.refs.shrink(base)
    return result


def _binary_operator[V: CheckView](v: V, mut s: Scratch, decl: UInt32, base: Int, arity: Int) raises CheckFail -> Bool:
    # Whether a constant's instance has type `C → C → C`, `C` not an arrow, so that it takes exactly two arguments.
    var t = v.decl_type(decl)
    if t == NONE or not _binary_carrier(v, s, Ref(t)):
        return False
    # Instantiate the declared type at the instance's type arguments (`s.refs[base:base + arity]`).
    var ms = len(s.words)
    for i in range(arity):
        s.words.append(Ref(v.decl_param(decl, UInt32(i))))
        s.words.append(s.refs[base + i])
    var job = new_map_job(s, J_TYPES, ms, arity, 0)
    var image = subst_type(v, s, job, Ref(t))
    s.words.shrink(ms)
    var carrier = _binary_carrier_of(v, s, image)
    return carrier != NO_REF and t_head(v, s, carrier) != v.core().arrow


def _binary_carrier[V: CheckView](v: V, s: Scratch, t: Ref) raises CheckFail -> Bool:
    return _binary_carrier_of(v, s, t) != NO_REF


def _binary_carrier_of[V: CheckView](v: V, s: Scratch, t: Ref) raises CheckFail -> Ref:
    # `C` of a type `C → C → C`, or `NO_REF`.
    var arrow = v.core().arrow
    if t_head(v, s, t) != arrow:
        return NO_REF
    var c = t_child(v, s, t, 0)
    var rest = t_child(v, s, t, 1)
    if t_head(v, s, rest) != arrow or t_child(v, s, rest, 0) != c or t_child(v, s, rest, 1) != c:
        return NO_REF
    return c


# ------------------------------------------------------------------ the ACU step


def _is_literal_of[V: CheckView](v: V, s: Scratch, kind: UInt32, kind_head: UInt32, x: Ref) raises CheckFail -> Bool:
    if x == Ref(v.lit_bind(kind, OP_ZERO)) or x == Ref(v.lit_bind(kind, OP_ONE)):
        return True
    return t_head(v, s, x) == kind_head


def _acu_step[V: CheckView](v: V, mut s: Scratch, sig: UInt32, inst: InstInfo, instance: Ref, base: Int, n_type: Int) raises CheckFail -> Ref:
    # The ACU step on the spine `s.refs[base:]` (type arguments first) of an ACU instance (C1.1, step 3; Definition C-3).
    s.charge(1)
    var h = t_head(v, s, instance)
    var all_end = len(s.refs)
    # The flattened spine is built after it on `s.refs`: type arguments, then items.
    var items = len(s.refs)
    for i in range(n_type):
        s.refs.append(s.refs[base + i])
    var fold_literals = inst.kind != NONE and (inst.op == OP_ADD or inst.op == OP_MUL)
    # 1. Flatten arguments that are spines of the same instance; drop units unless literals fold.
    for i in range(base + n_type, all_end):
        var a = s.refs[i]
        s.charge(1)
        var same = t_head(v, s, a) == h and t_arity(v, s, a) >= n_type + 2
        if same:
            s.charge(UInt64(n_type))
            for t in range(n_type):
                if t_child(v, s, a, t) != s.refs[base + t]:
                    same = False
                    break
        if same:
            var end = t_arity(v, s, a)
            s.charge(UInt64(end - n_type))
            for k in range(n_type, end):
                s.refs.append(t_child(v, s, a, k))
        elif fold_literals or a != inst.unit:
            s.refs.append(a)
    # 2. Take out the literals of a kind bound to ADD or MUL, and the units.
    if fold_literals:
        var kind_head = v.decl_head(inst.kind)
        var lits = len(s.refs)
        var w = items + n_type
        # Literals are moved after the items; the others are compacted in place.
        for i in range(items + n_type, lits):
            s.charge(1)
            var x = s.refs[i]
            if _is_literal_of(v, s, inst.kind, kind_head, x):
                s.refs.append(x)
            elif x != inst.unit:
                s.refs[w] = x
                w += 1
        if len(s.refs) > lits:
            # Fold the literals in canonical order; the result joins unless it is the unit.
            var lit_start = lits
            sort_refs(v, s, lit_start)
            var folded = _fold(v, s, inst.kind, inst.op == OP_MUL, lit_start)
            s.refs.shrink(lits)
            for i in range(lits - w):
                _ = i
                _ = s.refs.pop()
            if folded != inst.unit:
                s.refs.append(folded)
        else:
            s.refs.shrink(w)
    # 4. Sort, keeping duplicates; 5. build.
    var count = len(s.refs) - items - n_type
    var result: Ref
    if count == 0:
        if inst.unit == NO_REF:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        result = inst.unit
    elif count == 1:
        result = s.refs[items + n_type]
    else:
        sort_refs(v, s, items + n_type)
        return make_node(v, s, h, 0, 0, items)
    s.refs.shrink(items)
    return result


# ---------------------------------------------------------------------- literals


def _call(s: Scratch) -> Call:
    var call = Call(Limits(), 0)
    call.budget.remaining = s.steps
    return call^


def _settle(mut s: Scratch, call: Call):
    var used = s.steps - call.budget.remaining
    s.steps = call.budget.remaining
    s.charged += used


def _kernel_fail(mut s: Scratch, e: KernelError) -> CheckFail:
    if e.kind == ErrorKind.LIMIT:
        s.charged += s.steps
        s.steps = 0
        return fail(RefusalKind.LIMIT, DETAIL_BUDGET)
    if e.kind == ErrorKind.CAPACITY:
        return fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    if e.kind == ErrorKind.ENCODING:
        return fail(RefusalKind.MISMATCH, DETAIL_ENCODING)
    return fail(RefusalKind.INTERNAL, DETAIL_BROKEN)


def _impl[V: CheckView](v: V, kind: UInt32) raises CheckFail -> LiteralImpl:
    return LiteralImpl(v.lit_impl(kind))


def _prepare[V: CheckView](v: V, mut s: Scratch, kind: UInt32, x: Ref, mut value: LiteralValue, mut length: Int) raises CheckFail -> Bool:
    # Read a literal of a kind: its `ZERO` or `ONE` instance, or an atom of its head.
    var impl = _impl(v, kind)
    if x == Ref(v.lit_bind(kind, OP_ZERO)):
        value = unit_value(impl, False)
        length = 1
        return True
    if x == Ref(v.lit_bind(kind, OP_ONE)):
        value = unit_value(impl, True)
        length = 1
        return True
    if t_head(v, s, x) != v.decl_head(kind):
        return False
    read_payload_bytes(v, s, x)
    length = len(s.lit)
    if length > MAX_LITERAL_BYTES:
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    s.charge(UInt64(length // 8 + 1))
    try:
        value = decode(impl, Span(s.lit))
    except e:
        raise _kernel_fail(s, e)
    if is_zero(value) or is_one(value):
        raise fail(RefusalKind.MISMATCH, DETAIL_ENCODING)
    return True


def read_literal[V: CheckView](v: V, mut s: Scratch, kind: UInt32, x: Ref, mut value: LiteralValue) raises CheckFail -> Bool:
    """Read a node as a literal of a kind, as the checker's own evaluation reads it (`_prepare`; K2.3's DAG form).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch, charged for the decoding.
        kind: The literal kind.
        x: The node: an atom of the kind's head, or its `ZERO` or `ONE` instance.
        value: Set to the value when it is one.

    Returns:
        Whether the node is a literal of the kind.

    Raises:
        CheckFail: `MISMATCH` for a non-canonical encoding or an atom of 0 or 1; `CAPACITY` past the size ceiling.
    """
    var length = 0
    return _prepare(v, s, kind, x, value, length)


def _literal_node[V: CheckView](v: V, mut s: Scratch, kind: UInt32, value: LiteralValue) raises CheckFail -> Ref:
    # The literal of a kind that represents a value.
    if is_zero(value):
        return Ref(v.lit_bind(kind, OP_ZERO))
    if is_one(value):
        return Ref(v.lit_bind(kind, OP_ONE))
    var impl = _impl(v, kind)
    var length: Int
    try:
        length = encoded_length(impl, value)
    except e:
        raise _kernel_fail(s, e)
    if length > MAX_LITERAL_BYTES:
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    s.charge(UInt64(length // 8 + 1))
    s.lit.clear()
    try:
        encode_into(impl, value, s.lit)
    except e:
        raise _kernel_fail(s, e)
    return make_pooled_leaf(v, s, v.decl_head(kind))


def _fold[V: CheckView](v: V, mut s: Scratch, kind: UInt32, multiply: Bool, start: Int) raises CheckFail -> Ref:
    # Fold the literals `s.refs[start:]`, in canonical order (`acu_step`, step 2).
    var impl = _impl(v, kind)
    var acc = unit_value(impl, multiply)
    var acc_len = 1
    var spare = PolyValue()
    var value = unit_value(impl, False)
    var length = 0
    for i in range(start, len(s.refs)):
        s.charge(1)
        if not _prepare(v, s, kind, s.refs[i], value, length):
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        var call = _call(s)
        try:
            acc_len = _fold_step(impl, multiply, acc, value, acc_len, length, spare, call)
        except e:
            _settle(s, call)
            raise _kernel_fail(s, e)
        _settle(s, call)
    return _literal_node(v, s, kind, acc)


def _evaluate[V: CheckView](v: V, mut s: Scratch, sig: UInt32, inst: InstInfo, decl: UInt32, instance: Ref, args: Int, n: Int) raises CheckFail -> Ref:
    # Evaluate a literal operation on the literals `s.refs[args:args + n]` (C1.1, step 4), or decline with `NO_REF`.
    var kind = inst.kind
    var op = inst.op
    if decl == v.core().eq_decl:
        var carrier = t_child(v, s, instance, 0)
        if is_scratch(carrier):
            return NO_REF
        kind = v.sig_carrier(sig, UInt32(carrier))
        op = OP_EQ
    if kind == NONE:
        return NO_REF
    var arity: Int
    if op == OP_NEG or op == OP_INV or op == OP_INDET or op == OP_COEFF:
        arity = 1
    elif op == OP_POW or op == OP_LT or op == OP_LE or op == OP_EQ:
        arity = 2
    else:
        return NO_REF
    if arity != n:
        return NO_REF
    var impl = _impl(v, kind)
    var base = v.lit_base(kind)
    var a = unit_value(impl, False)
    var a_len = 0
    var b = unit_value(impl, False)
    var b_len = 0
    var a_kind = base if op == OP_INDET or op == OP_COEFF else kind
    if not _prepare(v, s, a_kind, s.refs[args], a, a_len):
        return NO_REF
    if arity == 2:
        var b_kind = (base if base != NONE else kind) if op == OP_POW else kind
        if not _prepare(v, s, b_kind, s.refs[args + 1], b, b_len):
            return NO_REF
    var call = _call(s)
    var result = Optional[LiteralValue](None)
    var truth = -1
    try:
        if op == OP_NEG:
            result = Optional(neg(impl, a, a_len, call))
        elif op == OP_INV:
            result = inv(impl, a, a_len, call)
        elif op == OP_INDET:
            result = indet(a, a_len, call)
        elif op == OP_COEFF:
            result = Optional(coeff(a, a_len, call))
        elif op == OP_POW:
            result = power(impl, a, b, a_len, call)
        elif op == OP_LT:
            truth = 1 if less(impl, a, b, a_len, b_len, call) else 0
        elif op == OP_LE:
            truth = 1 if less_equal(impl, a, b, a_len, b_len, call) else 0
        else:
            # EQ: a polynomial kind's evaluates only on equal literals, since distinct ones may be equal in a model.
            var same = equal(impl, a, b, a_len, b_len, call)
            truth = 1 if same else (2 if impl == LiteralImpl.FORMAL_POLYNOMIAL else 0)
    except e:
        _settle(s, call)
        raise _kernel_fail(s, e)
    _settle(s, call)
    if truth == 2:
        return NO_REF
    if truth >= 0:
        return Ref(v.core().true_ if truth == 1 else v.core().false_)
    if not result:
        return NO_REF
    return _literal_node(v, s, kind, result.value())


# ------------------------------------------------------------ instance information


def instance_info[V: CheckView](v: V, mut s: Scratch, sig: UInt32, instance: Ref) raises CheckFail -> InstInfo:
    """Find what a constant instance `c[τ̄]` is in a signature (Definitions T-6, T-7; `signature.instance_info`).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        instance: A constant's head with its type arguments only.

    Returns:
        Its ACU declaration and unit, and its literal binding.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `UNREADY` when the snapshot cannot answer.
    """
    var key = TAG_INST | UInt64(sig)
    var hit = s.memo.get(key, instance)
    if hit != UInt64.MAX:
        # A hit charges what computing the answer charged, so charges do not depend on the memo (KC1.10).
        s.charge(s.memo.get(TAG_INST_COST | UInt64(sig), instance))
        var unit = s.memo.get(TAG_INST_UNIT | UInt64(sig), instance)
        var carrier = s.memo.get(TAG_INST_CARRIER | UInt64(sig), instance)
        var acu = UInt32(hit & 0xFFFF_FFFF) - 1
        var bound = UInt32(hit >> 32) - 1
        if bound == NONE:
            return InstInfo(acu, unit, carrier, NONE, -1)
        return InstInfo(acu, unit, carrier, bound >> 4, Int(bound & 15))
    var charged = s.charged
    var result = InstInfo(NONE, NO_REF, NO_REF, NONE, -1)
    var decl = t_decl(v, s, instance)
    if decl != NONE:
        var candidates = v.sig_acu_count(sig, decl)
        var n_type = t_arity(v, s, instance)
        for i in range(candidates):
            s.charge(1)
            var a = v.sig_acu(sig, decl, UInt32(i))
            if Int(v.acu_targs(a)) != n_type:
                continue
            var ms = len(s.words)
            if not _match_types(v, s, a, instance, n_type) or not _admissible(v, s, sig, ms):
                s.words.shrink(ms)
                continue
            var pairs = (len(s.words) - ms) // 2
            # The carrier: `C` of the instance's type `C → C → C`.
            var carrier = _binary_carrier_of(v, s, constant_type(v, s, decl, instance))
            if carrier == NO_REF:
                s.words.shrink(ms)
                break
            if t_head(v, s, carrier) == v.core().arrow:
                # At a function type, application stays curried: a spine of `c` there is never ACU (Definition Y-15).
                s.words.shrink(ms)
                break
            result.acu = a
            result.carrier = carrier
            var unit = v.acu_unit(a)
            if unit != NONE:
                result.unit = subst_term_types(v, s, sig, Ref(unit), ms, pairs)
            s.words.shrink(ms)
            break
        if not is_scratch(instance):
            var b = v.sig_binding(sig, UInt32(instance))
            if b != NONE:
                result.kind = b >> 4
                result.op = Int(b & 15)
    var bound = NONE if result.kind == NONE else (result.kind << 4) | UInt32(result.op)
    # Each part plus one, so that `NONE` is 0 and no value is `UInt64.MAX`.
    s.memo.put(key, instance, (UInt64(bound + 1) << 32) | UInt64(result.acu + 1))
    s.memo.put(TAG_INST_UNIT | UInt64(sig), instance, result.unit)
    s.memo.put(TAG_INST_CARRIER | UInt64(sig), instance, result.carrier)
    s.memo.put(TAG_INST_COST | UInt64(sig), instance, s.charged - charged)
    return result


def _match_types[V: CheckView](v: V, mut s: Scratch, a: UInt32, instance: Ref, n_type: Int) raises CheckFail -> Bool:
    # One-way matching of an ACU operator's type-argument patterns against an instance's (`acu_applies`); the
    # bindings are pushed on `s.words` as (variable, value) pairs, in first-occurrence order.
    var ms = len(s.words)
    var tvar = v.core().tvar
    var rs = len(s.refs)
    var i = n_type - 1
    while i >= 0:
        s.refs.append(Ref(v.acu_targ(a, UInt32(i))))
        s.refs.append(t_child(v, s, instance, i))
        i -= 1
    while len(s.refs) > rs:
        s.charge(1)
        var t = s.refs.pop()
        var p = s.refs.pop()
        if t_head(v, s, p) == tvar:
            var bound = False
            for k in range(ms, len(s.words), 2):
                if s.words[k] == p:
                    if s.words[k + 1] != t:
                        s.refs.shrink(rs)
                        return False
                    bound = True
                    break
            if not bound:
                s.words.append(p)
                s.words.append(t)
            continue
        if p == t:
            continue
        if t_head(v, s, p) != t_head(v, s, t) or t_arity(v, s, p) != t_arity(v, s, t):
            s.refs.shrink(rs)
            return False
        var k = t_arity(v, s, p) - 1
        while k >= 0:
            s.refs.append(t_child(v, s, p, k))
            s.refs.append(t_child(v, s, t, k))
            k -= 1
    return True


def sort_node_of[V: CheckView](v: V, mut s: Scratch, tvar: Ref) raises CheckFail -> Ref:
    """Find the sort node of a type variable's sort: the `tvar` node with the empty name over its atoms.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        tvar: A type variable.

    Returns:
        The sort node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var base = len(s.refs)
    for i in range(t_arity(v, s, tvar)):
        s.refs.append(t_child(v, s, tvar, i))
    return make_sort_node(v, s, base)


def make_sort_node[V: CheckView](v: V, mut s: Scratch, start: Int) raises CheckFail -> Ref:
    """Build a sort node: the `tvar` node with the empty name over the atoms `s.refs[start:]`, which are popped.

    The empty name is a pool row when the view has one; otherwise a
    scratch payload, so the node is in scratch.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        start: Where the atoms start on `s.refs`.

    Returns:
        The node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    s.lit.clear()
    var empty = v.lookup_bytes(s.lit, s.below_pool)
    if empty != NONE:
        return make_node(v, s, v.core().tvar, UInt64(empty), 0, start)
    return make_node(v, s, v.core().tvar, s.add_span(fnv1a64(Span(s.lit))), 1, start)


def member_answer[V: CheckView](v: V, mut s: Scratch, theory: UInt32, type: Ref, tvar: Ref) raises CheckFail -> UInt64:
    """Decide whether a type has a type variable's sort in a theory (Definition Y-11).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        theory: The theory.
        type: A type.
        tvar: A type variable.

    Returns:
        The snapshot's `member` answer: bit 32 when the type has the sort, the low 32 bits a `DSET` of the declarations used; `UInt32.MAX` as the set for the empty sort.

    Raises:
        CheckFail: What computing the answer raises.
    """
    if t_arity(v, s, tvar) == 0:
        return (UInt64(1) << 32) | UInt64(NONE)
    var sort = sort_node_of(v, s, tvar)
    var answer = Optional[SortAnswer](None)
    if not is_scratch(sort) and not is_scratch(type):
        answer = v.member(theory, UInt32(type), UInt32(sort))
    if not answer:
        # A per-type answer the snapshot does not hold yet: computed from the theory entries, as a proof check computes
        # it (KC1.11 item 6; by Theorem LC-10 the value the theory pass would give), and logged by `member_decls`.
        var mark = len(s.set_words)
        var holds = member_decls(v, s, theory, type, sort)
        s.set_words.shrink(mark)
        return (UInt64(1 if holds else 0) << 32) | UInt64(NONE)
    var a = answer.value()
    s.charge(a.weight)
    return (UInt64(1 if a.holds else 0) << 32) | UInt64(a.value)


def _admissible[V: CheckView](v: V, mut s: Scratch, sig: UInt32, ms: Int) raises CheckFail -> Bool:
    # Each binding's value has its variable's sort in the signature (`arities.admissible`).
    for k in range(ms, len(s.words), 2):
        var answer = member_answer(v, s, sig, s.words[k + 1], s.words[k])
        if answer & (UInt64(1) << 32) == 0:
            return False
    return True


# ------------------------------------------------------------- type substitution


def constant_type[V: CheckView](v: V, mut s: Scratch, decl: UInt32, instance: Ref) raises CheckFail -> Ref:
    """Instantiate a constant's declared type at an instance's type arguments (Definition S-3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        decl: The constant.
        instance: Its instance `c[τ̄]`, or a spine whose first children are the type arguments.

    Returns:
        The type.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `ILL_TYPED` for a declaration without a type.
    """
    var part = v.head_part(t_head(v, s, instance))
    if part != 0:
        return _part_type(v, s, decl, part, instance)
    var arity = Int(v.decl_params(decl))
    var t = v.decl_type(decl)
    if t == NONE:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    if arity == 0:
        return Ref(t)
    var ms = len(s.words)
    for i in range(arity):
        s.words.append(Ref(v.decl_param(decl, UInt32(i))))
        s.words.append(t_child(v, s, instance, i))
    var job = new_map_job(s, J_TYPES, ms, arity, 0)
    var image = subst_type(v, s, job, Ref(t))
    s.words.shrink(ms)
    return image



def _decl_op[V: CheckView](v: V, d: UInt32, i: Int) raises CheckFail -> UInt32:
    if i < 0 or i >= Int(v.decl_operand_count(d)):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    return v.decl_operand(d, UInt32(i))


def _predicate_domain[V: CheckView](v: V, mut s: Scratch, pred: Ref) raises CheckFail -> Ref:
    # σ for a type definition's predicate P : σ → Prop, which the theory pass found well typed: a λ's binder type, or
    # the domain of the type of a spine of a constant, a local or an application, its term arguments peeled off.
    if t_class(v, s, pred) == K_LAMBDA:
        return t_child(v, s, pred, 0)
    var t = _head_type(v, s, pred)
    if t_head(v, s, t) != v.core().arrow:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    return t_child(v, s, t, 0)


def _head_type[V: CheckView](v: V, mut s: Scratch, x: Ref) raises CheckFail -> Ref:
    # The type of a well-typed closed-head term: a local's type, or a constant instance's or an application's
    # function type with one arrow peeled per term argument. Every descent step and arrow peel is charged (G3).
    var cur = x
    var peel = 0
    var t: Ref
    while True:
        var c = t_class(v, s, cur)
        var n = t_arity(v, s, cur)
        if c == K_LOCAL:
            var l = local_of(s, t_payload(v, s, cur))
            if l == NONE:
                raise fail(RefusalKind.SCOPE, DETAIL_ILL_FORMED)
            t = Ref(v.local_type(l))
            break
        elif c == K_CONSTANT:
            var h = t_head(v, s, cur)
            var first = type_arity(v, s, h)
            if n < first:
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            t = constant_type(v, s, v.head_decl(h), cur)
            peel += n - first
            break
        elif c == K_APPLY:
            if n < 2:
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            s.charge(1)
            peel += n - 1
            cur = t_child(v, s, cur, 0)
        else:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    for _ in range(peel):
        s.charge(1)
        if t_head(v, s, t) != v.core().arrow:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
        t = t_child(v, s, t, 1)
    return t


def type_arity[V: CheckView](v: V, mut s: Scratch, head: UInt32) raises CheckFail -> Int:
    """Count a constant's type arguments: its declaration's parameters, or for a part its type's variables (S-3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        head: A constant's head.

    Returns:
        The count.

    Raises:
        CheckFail: `ILL_TYPED` for a part the engine does not know; `STORAGE`.
    """
    var decl = v.head_decl(head)
    var part = v.head_part(head)
    if part == 0:
        return Int(v.decl_params(decl))
    var kind = v.decl_kind(decl)
    if kind == DECL_TYPE_DEFINITION and (part == 1 or part == 2):
        return Int(_decl_op(v, decl, 3))
    if kind == DECL_CLASS and part == 1:
        return 1
    if kind == DECL_SPECIFICATION:
        var at = len(s.words)
        var n = type_params(v, s, _specified_type(v, s, decl, part))
        s.words.shrink(at)
        return n
    raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)


def _specified_type[V: CheckView](v: V, mut s: Scratch, decl: UInt32, part: UInt32) raises CheckFail -> Ref:
    # τ_i of a specification's constant c_i: the type of its witness's i-th quantifier.
    var k = Int(_decl_op(v, decl, 0))
    if part < 1 or Int(part) > k:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var w = _decl_op(v, decl, 1 + k)
    var x = Ref(_decl_op(v, w, 1))
    for _ in range(1, Int(part)):
        if t_arity(v, s, x) != 2:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
        var lam = t_child(v, s, x, 1)
        if t_class(v, s, lam) != K_LAMBDA:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
        x = t_child(v, s, lam, 1)
    if t_head(v, s, x) != v.core().forall_ or t_arity(v, s, x) != 2:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    return t_child(v, s, x, 0)


def part_generic_type[V: CheckView](v: V, mut s: Scratch, decl: UInt32, part: UInt32) raises CheckFail -> Ref:
    """Give the declared type of a constant that names a part of a type definition or a specification (Definition I-1).

    A type definition's abs : σ → κ(ᾱ) (part 1) and rep : κ(ᾱ) → σ (part
    2); a specification's constant c_i : τ_i (part i), the type of the
    witness's i-th quantifier. The constant's parameters are this type's
    variables in first-occurrence order (Definition S-3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        decl: The declaration.
        part: The part.

    Returns:
        The type, at the declaration's own type variables.

    Raises:
        CheckFail: `ILL_TYPED` for another declaration or part; `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var kind = v.decl_kind(decl)
    if kind == DECL_SPECIFICATION:
        return _specified_type(v, s, decl, part)
    if kind != DECL_TYPE_DEFINITION or (part != 1 and part != 2):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var n = Int(_decl_op(v, decl, 3))
    var sigma = _predicate_domain(v, s, Ref(_decl_op(v, decl, 4 + n)))
    var kappa = v.part_head(decl, 0)
    if kappa == NONE:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var at = len(s.refs)
    for i in range(n):
        s.refs.append(Ref(_decl_op(v, decl, 4 + i)))
    var kt = make_node(v, s, kappa, 0, 0, at)
    at = len(s.refs)
    s.refs.append(sigma if part == 1 else kt)
    s.refs.append(kt if part == 1 else sigma)
    return make_node(v, s, v.core().arrow, 0, 0, at)


def _part_type[V: CheckView](v: V, mut s: Scratch, decl: UInt32, part: UInt32, instance: Ref) raises CheckFail -> Ref:
    # The type of a constant that names a part of its declaration (Definition I-1), at the instance's type arguments:
    # a type definition's abs : σ → κ(ᾱ) (1) and rep : κ(ᾱ) → σ (2); a specification's constant c_i : τ_i (i), the
    # type of the witness's i-th quantifier. Its parameters are its type's variables in first-occurrence order (S-3).
    var kind = v.decl_kind(decl)
    var t: Ref
    if kind != DECL_CLASS:
        t = part_generic_type(v, s, decl, part)
    elif part == 1:
        # of_class_c : itself(τ) → Prop at its one type argument τ, itself(τ) being the type of TYPE[τ] (Y-7).
        var tau = t_child(v, s, instance, 0)
        var type_h = v.core().type_
        if type_h == NONE:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
        var at = len(s.refs)
        s.refs.append(tau)
        var type_tau = make_node(v, s, type_h, 0, 0, at)
        at = len(s.refs)
        s.refs.append(constant_type(v, s, v.head_decl(type_h), type_tau))
        s.refs.append(Ref(v.core().prop))
        return make_node(v, s, v.core().arrow, 0, 0, at)
    else:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var tw = len(s.words)
    var m = type_params(v, s, t)
    if m == 0:
        return t
    var ms = len(s.words)
    for i in range(m):
        s.words.append(s.words[tw + i])
        s.words.append(t_child(v, s, instance, i))
    var job = new_map_job(s, J_TYPES, ms, m, 0)
    var image = subst_type(v, s, job, t)
    s.words.shrink(tw)
    return image


def subst_type[V: CheckView](v: V, mut s: Scratch, job: UInt32, t: Ref) raises CheckFail -> Ref:
    """Replace the type variables of a type by the job's type pairs, memoized per job (`types.subst_type_nodes`).

    Termination: a post-order walk of the type's DAG; each node is rebuilt
    once per job (memo). One unit per node visit (G3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        job: A job with type pairs.
        t: A type.

    Returns:
        The image.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var j = s.jobs[Int(job)]
    if j.type_pairs == 0 or t_flags(v, s, t) & TVAR_FLAG == 0:
        return t
    var key = TAG_TYPES | UInt64(job)
    var tvar = v.core().tvar
    # A task stack of (node, phase) on `s.refs` pairs; results on `s.values`.
    var rs = len(s.refs)
    var vs = len(s.values)
    s.refs.append(t)
    s.refs.append(0)
    while len(s.refs) > rs:
        s.charge(1)
        var phase = s.refs.pop()
        var x = s.refs.pop()
        if phase == 0:
            var hit = s.memo.get(key, x)
            if hit != UInt64.MAX:
                s.values.append(hit)
                continue
            if t_flags(v, s, x) & TVAR_FLAG == 0:
                s.values.append(x)
                continue
            if t_head(v, s, x) == tvar:
                var mapped = s.map_index.get(UInt64(job) * 2, x)
                var image = x if mapped == UInt64.MAX else mapped
                s.values.append(image)
                continue
            s.refs.append(x)
            s.refs.append(1)
            var k = t_arity(v, s, x) - 1
            while k >= 0:
                s.refs.append(t_child(v, s, x, k))
                s.refs.append(0)
                k -= 1
            continue
        var count = t_arity(v, s, x)
        var start = len(s.values) - count
        var base = len(s.refs)
        for i in range(count):
            s.refs.append(s.values[start + i])
        var image = make_node(v, s, t_head(v, s, x), t_payload(v, s, x), 0, base)
        s.values.shrink(start)
        s.memo.put(key, x, image)
        s.values.append(image)
    var result = s.values.pop()
    if len(s.values) != vs:
        raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
    return result


# ---------------------------------------------------------------- public entries


def run_job[V: CheckView](v: V, mut s: Scratch, sig: UInt32, job: UInt32, node: Ref) raises CheckFail -> Ref:
    """Run one job on a node at depth 0.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        job: The job.
        node: The node.

    Returns:
        The rebuilt, canonical node.

    Raises:
        CheckFail: What `run` raises.
    """
    var base = len(s.frames)
    var values = len(s.values)
    _visit(s, job, node, 0)
    run(v, s, sig, base)
    var result = s.values.pop()
    if len(s.values) != values:
        raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
    return result


def canonical_app[V: CheckView](v: V, mut s: Scratch, sig: UInt32, f: Ref, start: Int) raises CheckFail -> Ref:
    """Build `f(args)` canonically from parts canonical for the signature and well typed (C1.1); the arguments are `s.refs[start:]`, popped.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        f: The function.
        start: Where the arguments start on `s.refs`.

    Returns:
        The canonical application.

    Raises:
        CheckFail: What `run` raises.
    """
    var n = len(s.refs) - start
    s.charge(UInt64(n))
    var base = len(s.frames)
    var values = len(s.values)
    for i in range(start, len(s.refs)):
        s.values.append(s.refs[i])
    s.refs.shrink(start)
    if not app_step(v, s, sig, f, n):
        run(v, s, sig, base)
    var result = s.values.pop()
    if len(s.values) != values:
        raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
    return result


def make_spine[V: CheckView](v: V, mut s: Scratch, sig: UInt32, head: UInt32, start: Int) raises CheckFail -> Ref:
    """Build a constant's spine `c[τ̄](ā)` canonically: `s.refs[start:]` holds the type arguments, then the term arguments, and is popped.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        head: The constant's head.
        start: Where the spine starts on `s.refs`.

    Returns:
        The canonical spine.

    Raises:
        CheckFail: What `run` raises.
    """
    var arity = type_arity(v, s, head)
    var count = len(s.refs) - start
    if arity > count:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    # The instance from the type arguments; the term arguments stay for the application step.
    var b2 = len(s.refs)
    for i in range(arity):
        s.refs.append(s.refs[start + i])
    var instance = make_node(v, s, head, 0, 0, b2)
    for i in range(count - arity):
        s.refs[start + i] = s.refs[start + arity + i]
    s.refs.shrink(start + count - arity)
    return canonical_app(v, s, sig, instance, start)


def of_class_spine[V: CheckView](v: V, mut s: Scratch, sig: UInt32, pred: UInt32, tau: Ref) raises CheckFail -> Ref:
    """Build a class predicate at a type, `of_class_c(TYPE[τ])`, canonically (Definitions Y-7, Y-8).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        pred: The head of the class's predicate `of_class_c` (part 1); the core's `TYPE` head must exist.
        tau: The type τ, canonical for the signature.

    Returns:
        The canonical spine.

    Raises:
        CheckFail: What `make_spine` raises.
    """
    var at = len(s.refs)
    s.refs.append(tau)
    var type_tau = make_spine(v, s, sig, v.core().type_, at)
    at = len(s.refs)
    s.refs.append(tau)
    s.refs.append(type_tau)
    return make_spine(v, s, sig, pred, at)


def instantiate[V: CheckView](v: V, mut s: Scratch, sig: UInt32, body: Ref, value: Ref) raises CheckFail -> Ref:
    """Replace bound variable 0 by a value and lower the others: `body{0 := value}`, canonical.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        body: A node canonical for the signature.
        value: A node canonical for the signature.

    Returns:
        The canonical result.

    Raises:
        CheckFail: What `run` raises.
    """
    return run_job(v, s, sig, new_job(s, J_INSTANTIATE, value=value), body)


def abstract[V: CheckView](v: V, mut s: Scratch, sig: UInt32, term: Ref, local: UInt64) raises CheckFail -> Ref:
    """Replace a local by bound variable 0 and raise the others: `abs⁰_ℓ t`, canonical.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        term: A node canonical for the signature.
        local: The local, a `LOCAL` row.

    Returns:
        The canonical result.

    Raises:
        CheckFail: What `run` raises.
    """
    return run_job(v, s, sig, new_job(s, J_ABSTRACT, local=local), term)


def rebuild[V: CheckView](v: V, mut s: Scratch, sig: UInt32, term: Ref) raises CheckFail -> Ref:
    """Rebuild a well-typed term canonically for a signature: `N_Σ(t)` (LIFT, Corollary C-9a).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        term: A well-typed node, canonical for some signature included in it.

    Returns:
        Its canonical form for the signature.

    Raises:
        CheckFail: What `run` raises.
    """
    return run_job(v, s, sig, new_job(s, J_REBUILD), term)


def subst_term_types[V: CheckView](v: V, mut s: Scratch, sig: UInt32, term: Ref, map_start: Int, pairs: Int) raises CheckFail -> Ref:
    """Replace type variables in a term by the type pairs at `s.words[map_start:]`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        term: A node canonical for the signature.
        map_start: The first pair's first word.
        pairs: How many pairs.

    Returns:
        The canonical result: a new ACU instance may apply (Lemma C-9(3)).

    Raises:
        CheckFail: What `run` raises.
    """
    if pairs == 0:
        return term
    return run_job(v, s, sig, new_map_job(s, J_SUBST_TYPES, map_start, pairs, 0), term)


def substitute[V: CheckView](v: V, mut s: Scratch, sig: UInt32, term: Ref, map_start: Int, type_pairs: Int, local_pairs: Int) raises CheckFail -> Ref:
    """Replace type variables and locals at once: `t[θ; μ]` of Definition Q-8, canonical.

    The pairs at `s.words[map_start:]` are `(type variable, type)` for the
    first `type_pairs`, then `(local, bound-closed term)`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        term: A node canonical for the signature.
        map_start: The first pair's first word.
        type_pairs: How many type pairs.
        local_pairs: How many local pairs.

    Returns:
        The canonical image.

    Raises:
        CheckFail: What `run` raises.
    """
    if type_pairs == 0 and local_pairs == 0:
        return term
    var kind = J_SUBSTITUTE
    if type_pairs == 0:
        kind = J_SUBST_LOCALS
    elif local_pairs == 0:
        kind = J_SUBST_TYPES
    return run_job(v, s, sig, new_map_job(s, kind, map_start, type_pairs, local_pairs), term)


comptime TAG_UNFOLD: UInt64 = 17 << 56
"""Row-memo keys of an unfolding's results: `TAG_UNFOLD | call`, node; the value is the unfolded node."""
comptime TAG_UNFOLD_BODY: UInt64 = 18 << 56
"""Row-memo keys of an unfolding's pending δ steps: `TAG_UNFOLD_BODY | call`, node; the value is the instance body."""


def _in_unfold_set(s: Scratch, d: UInt32, u_start: Int, u_count: Int) -> Bool:
    for i in range(u_count):
        if UInt32(s.words[u_start + i]) == d:
            return True
    return False


struct _HoldsLetVisitor[V: CheckView, vo: ImmOrigin, no: ImmOrigin, so: MutOrigin, co: MutOrigin](GraphVisitor):
    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[Self.V, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var steps: Pointer[UInt64, Self.so]
    var charged: Pointer[UInt64, Self.co]
    var visited: UInt64
    var max_visits: UInt64
    var found: Bool

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: Self.V,
        ref [Self.no] nodes: List[SNode],
        ref [Self.so] steps: UInt64,
        ref [Self.co] charged: UInt64,
        max_visits: UInt64,
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.steps = Pointer(to=steps)
        self.charged = Pointer(to=charged)
        self.visited = 0
        self.max_visits = max_visits
        self.found = False

    @always_inline
    def should_stop(self) -> Bool:
        return self.found

    @always_inline
    def visit(mut self, node: Ref) raises CheckFail -> Bool:
        self.visited += 1
        if self.visited > self.max_visits:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        charge_steps(self.steps[], self.charged[], 1)
        var cls = _ref_class(self.v[], self.nodes[], node)
        if cls == K_TVAR or cls == K_TYPE_CONSTRUCTOR:
            return False
        if cls == K_LET:
            self.found = True
            return False
        return True


def _holds_let[V: CheckView](v: V, mut s: Scratch, t: Ref) raises CheckFail -> Bool:
    # Whether a term node holds a `let` anywhere (types hold none): one unit per distinct node visited.
    var max_visits = s.graph_visit_budget()
    var graph = _RefGraphView(v, s.nodes, s.ops)
    var visitor = _HoldsLetVisitor(v, s.nodes, s.steps, s.charged, max_visits)
    try:
        dag_visit_memoized(graph, t, visitor, s.graph_visit_scratch)
        s.room()
    finally:
        s.graph_visit_scratch.clear()
    return visitor.found


def unfold[V: CheckView](v: V, mut s: Scratch, sig: UInt32, t: Ref, u_start: Int, u_count: Int) raises CheckFail -> Ref:
    """Compute D_U(t) = N(unfold_U(t)) for the transparent definitions U at `s.words[u_start:][:u_count]` (C-8a).

    Post-order over the term, iteratively: a spine of a constant of U is
    replaced by its body at the instance's type arguments, itself unfolded,
    applied to the unfolded term arguments with β; every other node is
    rebuilt canonically from its unfolded children; types are left as they
    are, since they mention no constant. A definition's body mentions only
    definitions of smaller height, so the unfolding ends (C1.5). One unit is
    charged per node visited.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        t: A node canonical for the signature.
        u_start: The first definition of U on `s.words`.
        u_count: How many.

    Returns:
        D_U(t).

    Raises:
        CheckFail: `ILL_TYPED` for a malformed definition; `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    # With no definition to unfold, the walk only performs ζ: skipped for a term that holds no `let` (C1.5 expands
    # every `let` whatever U is, as the reference kernel's `defeq` does). The check costs one extra unit per distinct
    # node when U is empty.
    if u_count == 0 and not _holds_let(v, s, t):
        return t
    s.comp += 1
    var done = TAG_UNFOLD | (s.comp & 0xFFFF_FFFF)
    var pending = TAG_UNFOLD_BODY | (s.comp & 0xFFFF_FFFF)
    var rs = len(s.refs)
    s.refs.append(t)
    while len(s.refs) > rs:
        var n = s.refs[len(s.refs) - 1]
        if s.memo.get(done, n) != UInt64.MAX:
            _ = s.refs.pop()
            continue
        if is_type_ref(v, s, n):
            s.charge(1)
            s.memo.put(done, n, n)
            _ = s.refs.pop()
            continue
        var count = t_arity(v, s, n)
        s.charge(UInt64(1 + count))
        var waiting = False
        for i in range(count):
            var c = t_child(v, s, n, i)
            if s.memo.get(done, c) == UInt64.MAX:
                s.refs.append(c)
                waiting = True
        if waiting:
            continue
        var h = t_head(v, s, n)
        var c = v.head_class(h)
        var d = v.head_decl(h) if c == K_CONSTANT else NONE
        if d != NONE and v.head_part(h) == 0 and _in_unfold_set(s, d, u_start, u_count):
            # δ: the body at the type arguments, unfolded in turn, then applied to the term arguments.
            var arity = type_arity(v, s, h)
            var body = s.memo.get(pending, n)
            if body == UInt64.MAX:
                # Layout `STRN*T;`: the body is operand 2, the parameters follow their count at operand 4.
                if Int(_decl_op(v, d, 4)) != arity:
                    raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
                var ms = len(s.words)
                for i in range(arity):
                    s.words.append(Ref(_decl_op(v, d, 5 + i)))
                    s.words.append(t_child(v, s, n, i))
                var b = Ref(_decl_op(v, d, 2))
                # The body is canonical for its own signature: rebuilt for the row's (C1.5).
                var inst = rebuild(v, s, sig, b if arity == 0 else subst_term_types(v, s, sig, b, ms, arity))
                s.words.shrink(ms)
                s.memo.put(pending, n, inst)
                if s.memo.get(done, inst) == UInt64.MAX:
                    s.refs.append(inst)
                    continue
                body = inst
            var f = Ref(s.memo.get(done, body))
            var at = len(s.refs)
            for i in range(arity, count):
                s.refs.append(Ref(s.memo.get(done, t_child(v, s, n, i))))
            var out = f if at == len(s.refs) else canonical_app(v, s, sig, f, at)
            s.memo.put(done, n, out)
            _ = s.refs.pop()
            continue
        if c == K_LET:
            # ζ: the unfolded body with the unfolded value for its bound variable (Theorem C-8).
            var value = Ref(s.memo.get(done, t_child(v, s, n, count - 2)))
            var out_let = instantiate(v, s, sig, Ref(s.memo.get(done, t_child(v, s, n, count - 1))), value)
            s.memo.put(done, n, out_let)
            _ = s.refs.pop()
            continue
        var changed = False
        for i in range(count):
            var ch = t_child(v, s, n, i)
            if Ref(s.memo.get(done, ch)) != ch:
                changed = True
        if not changed:
            s.memo.put(done, n, n)
            _ = s.refs.pop()
            continue
        var at = len(s.refs)
        for i in range(count):
            s.refs.append(Ref(s.memo.get(done, t_child(v, s, n, i))))
        var out: Ref
        if c == K_CONSTANT:
            out = make_spine(v, s, sig, h, at)
        elif c == K_APPLY:
            var f = s.refs[at]
            for i in range(count - 1):
                s.refs[at + i] = s.refs[at + 1 + i]
            s.refs.shrink(at + count - 1)
            out = canonical_app(v, s, sig, f, at)
        else:
            out = make_node(v, s, h, t_payload(v, s, n), t_spooled(s, n), at)
        s.memo.put(done, n, out)
        _ = s.refs.pop()
    return Ref(s.memo.get(done, t))
