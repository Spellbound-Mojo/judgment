"""Verified facts about (term, signature) pairs, theory vectors and sets (KC1.4, Requirement Q-R1, K1.6).

A fact gives a bound-closed node's type, its home theory for the
signature, whether it is canonical there, its scope, its locals and its
sorted type variables. `term_info` reads a fact from the row memo, the
chunk memo or the view, or establishes it:

- the type by iterative inference with binder environments, checking
  every bound variable against the environment and caching the type of an
  open node only with its environment (A07);
- the home as the join of the root theory and of the theory just after
  each declaration whose symbol occurs, ACU declarations of spines of
  three or more arguments included, and the declarations of its locals'
  types (K1.6);
- the scope as the innermost frame that fixes one of its locals, which
  must all lie on one chain (`SCOPE` otherwise);
- canonicity by rebuilding the term for the signature and comparing ids.

**Charges.** A fact is always established by a
standalone computation, which uses no other fact and keeps its memo
entries under its own name (`Scratch.comp`). Its charge is therefore a
function of the term and the signature only. The fact records that
charge as `weight`, and every read of a cached fact charges it again, so a
row is charged as if no fact were cached. Cached facts only make the work
faster (KC1.10).

Theories are version vectors (TD1.7): a theory includes another when
each of the other's entries is at most its own, and the join of two is
their entrywise maximum (Lemma T-8). This needs complete vectors: K1.3
keeps one vector per theory, listing every segment it includes with a
nonzero count, and termbank enforces that at commit. The theory just after a declaration
is its parent with the declaration's segment counted up to it. A theory
built in scratch is mapped to the view's row by one lookup, as nodes are.
"""
from std.memory import Pointer

from fp.adt import GraphFoldHandler, dag_fold

from .checker_base import (
    CheckFail, Fact, FactKey, Info, NONE, NO_REF, Ref, RefusalKind, SCRATCH_BIT, fail, is_scratch,
    K_BOUND, K_LOCAL, K_LAMBDA, K_LET, K_APPLY, K_TVAR, K_CONSTANT, K_TYPE_CONSTRUCTOR, K_LITERAL, K_CLASS,
    DEP_DECL, DEP_LOCAL, DEP_TVAR, dep_item, dep_tag, dep_id, FACT_CANONICAL, FACT_TYPE, FACT_PROP,
    DETAIL_ILL_FORMED, DETAIL_TYPE, DETAIL_OPEN, DETAIL_BROKEN, DETAIL_SCRATCH, DETAIL_SCRATCH_ANSWER, DETAIL_CONTEXT, TAG_INFO,
    add_weight,
)
from .checker_graph import _RefGraphView, _ref_loose
from .checker_view import CheckView
from .checker_scratch import MemoTable, SNode, Scratch
from .checker_terms import t_head, t_arity, t_child, t_payload, t_loose, t_class, t_decl, is_type_ref, local_of, make_node
from .checker_sets import dset_count, dset_item, th_count, th_entry
from .checker_engine import instance_info, new_map_job, subst_type, rebuild, J_TYPES, _prepare, constant_type, type_arity
from .checker_sorts import atom_class, check_sort_atoms
from .literal_values import LiteralValue
from .literals import unit_value

comptime TAG_SEEN_OPEN: UInt64 = 13 << 56
"""Row-memo keys of the open nodes whose closed parts have facts."""
comptime TAG_WEIGHT: UInt64 = 12 << 56
"""Row-memo keys of the weights of open nodes: `TAG_WEIGHT`, node."""
comptime TAG_TYPEOF: UInt64 = 9 << 56
"""Row-memo keys of inferred types: `TAG_TYPEOF | computation << 24 | environment`, node."""
comptime TAG_ENV: UInt64 = 10 << 56
"""Row-memo keys of environments: `TAG_ENV | environment`, binder type."""
comptime TAG_SEEN: UInt64 = 11 << 56
"""Row-memo keys of the nodes a computation's walk has seen: `TAG_SEEN | computation`, node."""

comptime _ENTER: UInt64 = 0
comptime _EXIT: UInt64 = 1


# ------------------------------------------------------------------ theories


def _seal_theory[V: CheckView](v: V, mut s: Scratch, start: Int) raises CheckFail -> UInt64:
    # The vector `s.set_words[start:]` as the view's row, or as a scratch vector.
    s.charge(1)
    s.ids.clear()
    for i in range(start, len(s.set_words)):
        s.ids.append(UInt32(s.set_words[i] >> 32))
        s.ids.append(UInt32(s.set_words[i] & 0xFFFF_FFFF))
    var found = v.lookup_theory(s.ids, s.below_theory)
    if found != NONE:
        s.set_words.shrink(start)
        return UInt64(found)
    return s.add_set(start) | SCRATCH_BIT


def th_after[V: CheckView](v: V, mut s: Scratch, d: UInt32) raises CheckFail -> UInt64:
    """Give the theory just after a declaration: its parent with the declaration's segment counted up to it.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        d: A declaration.

    Returns:
        The theory reference.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var parent = UInt64(v.decl_parent(d))
    var seg = UInt64(v.decl_segment(d))
    var pos = UInt64(v.decl_position(d))
    var start = len(s.set_words)
    var placed = False
    var n = th_count(v, s, parent)
    s.charge(UInt64(n))
    for i in range(n):
        var e = th_entry(v, s, parent, i)
        var es = e >> 32
        if not placed and es >= seg:
            if es == seg:
                s.set_words.append((seg << 32) | max(e & 0xFFFF_FFFF, pos))
                placed = True
                continue
            s.set_words.append((seg << 32) | pos)
            placed = True
        s.set_words.append(e)
    if not placed:
        s.set_words.append((seg << 32) | pos)
    return _seal_theory(v, s, start)


def th_join[V: CheckView](v: V, mut s: Scratch, a: UInt64, b: UInt64) raises CheckFail -> UInt64:
    """Join two theories: the entrywise maximum of their vectors (Lemma T-8).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A theory reference.
        b: Another.

    Returns:
        The join's reference.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    if a == b:
        return a
    var na = th_count(v, s, a)
    var nb = th_count(v, s, b)
    s.charge(UInt64(na + nb))
    var start = len(s.set_words)
    var i = 0
    var j = 0
    while i < na or j < nb:
        if j >= nb:
            s.set_words.append(th_entry(v, s, a, i))
            i += 1
        elif i >= na:
            s.set_words.append(th_entry(v, s, b, j))
            j += 1
        else:
            var x = th_entry(v, s, a, i)
            var y = th_entry(v, s, b, j)
            if x >> 32 == y >> 32:
                s.set_words.append(max(x, y))
                i += 1
                j += 1
            elif x >> 32 < y >> 32:
                s.set_words.append(x)
                i += 1
            else:
                s.set_words.append(y)
                j += 1
    return _seal_theory(v, s, start)


def th_includes[V: CheckView](v: V, mut s: Scratch, a: UInt64, b: UInt64) raises CheckFail -> Bool:
    """Decide whether theory `a` includes theory `b`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A theory reference.
        b: Another.

    Returns:
        True when every entry of `b` is at most `a`'s for its segment.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`.
    """
    if a == b:
        return True
    var na = th_count(v, s, a)
    var nb = th_count(v, s, b)
    s.charge(UInt64(na + nb))
    var i = 0
    for j in range(nb):
        var y = th_entry(v, s, b, j)
        while i < na and th_entry(v, s, a, i) >> 32 < y >> 32:
            i += 1
        if i >= na:
            return False
        var x = th_entry(v, s, a, i)
        if x >> 32 != y >> 32 or x & 0xFFFF_FFFF < y & 0xFFFF_FFFF:
            return False
    return True


def th_equal[V: CheckView](v: V, mut s: Scratch, a: UInt64, b: UInt64) raises CheckFail -> Bool:
    """Decide whether two theory references are the same theory.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A theory reference.
        b: Another.

    Returns:
        True when their vectors are equal.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`.
    """
    if a == b:
        return True
    if not is_scratch(a) and not is_scratch(b):
        return False
    return th_includes(v, s, a, b) and th_includes(v, s, b, a)


# ---------------------------------------------------------------------- sets


def sort_unique_words(mut s: Scratch, start: Int) raises CheckFail:
    """Sort the suffix in O(n log n) time and remove repetitions.

    Args:
        s: The scratch.
        start: The first item.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`.
    """
    var end = len(s.set_words)
    var ordered = True
    s.charge(UInt64(end - start) * 2)
    for i in range(start + 1, end):
        if s.set_words[i] < s.set_words[i - 1]:
            ordered = False
            break
    if not ordered:
        var n = end - start
        s.sort_buffer.clear()
        s.room(UInt64(n) * 8)
        var width = 1
        while width < n:
            s.sort_buffer.clear()
            # At most n comparisons, n output writes and n copy-back writes.
            s.charge(UInt64(n) * 3)
            var lo = start
            while lo < end:
                var mid = min(lo + width, end)
                var hi = min(mid + width, end)
                var i = lo
                var j = mid
                for _ in range(lo, hi):
                    if j == hi or (i < mid and s.set_words[i] <= s.set_words[j]):
                        s.sort_buffer.append(s.set_words[i])
                        i += 1
                    else:
                        s.sort_buffer.append(s.set_words[j])
                        j += 1
                lo = hi
            s.room()
            for i in range(n):
                s.set_words[start + i] = s.sort_buffer[i]
            width *= 2
        s.sort_buffer.clear()
    var w = start
    for i in range(start, end):
        if w == start or s.set_words[i] != s.set_words[w - 1]:
            s.set_words[w] = s.set_words[i]
            w += 1
    s.set_words.shrink(w)


def seal_dset[V: CheckView](v: V, mut s: Scratch, start: Int) raises CheckFail -> UInt64:
    """Seal the sorted items `s.set_words[start:]` as the view's `DSET` row, or as a scratch set.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        start: The first item.

    Returns:
        The set reference.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    s.charge(1)
    s.wbuf.clear()
    for i in range(start, len(s.set_words)):
        s.wbuf.append(s.set_words[i])
    var found = v.lookup_dset(s.wbuf, s.below_dset)
    if found != NONE:
        s.set_words.shrink(start)
        return UInt64(found)
    return s.add_set(start) | SCRATCH_BIT


# ------------------------------------------------------------------ contexts


def is_ancestor[V: CheckView](v: V, mut s: Scratch, a: UInt32, b: UInt32) raises CheckFail -> Bool:
    """Decide whether frame `a` is `b` or an ancestor of it, by jump pointers.

    Depth falls by one along every parent link, so `b`'s chain holds exactly one frame at each depth up to
    `b`'s: `a` lies on it iff `depth(a) <= depth(b)` and that frame at `depth(a)` is `a`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A frame.
        b: Another.

    Returns:
        True when `a` lies on `b`'s chain.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`.
    """
    if a == b:
        return True
    var da = v.ctx_depth(a)
    if v.ctx_depth(b) < da:
        return False
    # One unit per link followed, as a walk charging each link takes; charged at once, it refuses exactly when that
    # walk would, and leaves the same remainder.
    var steps: UInt64 = 0
    var x = v.ctx_ancestor(b, da, steps)
    s.charge(steps)
    return x == a


# ------------------------------------------------------------------- typing


def _env_push(mut s: Scratch, env: Int, type: Ref) raises CheckFail -> Int:
    var hit = s.memo.get(TAG_ENV | UInt64(env), type)
    if hit != UInt64.MAX:
        return Int(hit)
    # _type_key reserves 24 bits for the environment, including the empty one.
    if len(s.envs) // 4 >= 0xFF_FFFF:
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    var length = _env_length(s, env)
    # TD1.7's persistent level-ancestor scheme: coalesce two equal jumps,
    # otherwise jump to the parent. One extra word, constant construction work.
    var jump = env
    if env != 0:
        var q = Int(s.envs[4 * (env - 1) + 3])
        var qq = 0 if q == 0 else Int(s.envs[4 * (q - 1) + 3])
        if length - _env_length(s, q) == _env_length(s, q) - _env_length(s, qq):
            jump = qq
    s.room(32 + 42)
    s.envs.append(UInt64(env))
    s.envs.append(type)
    s.envs.append(UInt64(length + 1))
    s.envs.append(UInt64(jump))
    var e = len(s.envs) // 4
    s.memo.put(TAG_ENV | UInt64(env), type, UInt64(e))
    return e


def _env_length(s: Scratch, env: Int) -> Int:
    return 0 if env == 0 else Int(s.envs[4 * (env - 1) + 2])


def _env_lookup(mut s: Scratch, env: Int, i: Int) raises CheckFail -> Ref:
    s.charge(UInt64(i))
    var e = env
    var target = _env_length(s, env) - i
    # Each link decreases depth; jumps give logarithmic lookup. Preserve the
    # logical parent-walk charge, including when the same fact is cached.
    while _env_length(s, e) > target:
        var jump = Int(s.envs[4 * (e - 1) + 3])
        e = jump if _env_length(s, jump) >= target else Int(s.envs[4 * (e - 1)])
    return s.envs[4 * (e - 1) + 1]


def _type_key(comp: UInt64, env: Int) -> UInt64:
    return TAG_TYPEOF | ((comp & 0xFFFF_FFFF) << 24) | UInt64(env & 0xFF_FFFF)


def _type_at[V: CheckView](v: V, s: Scratch, comp: UInt64, node: Ref, env: Int) raises CheckFail -> Ref:
    var e = 0 if t_loose(v, s, node) == 0 else env
    var t = s.memo.get(_type_key(comp, e), node)
    if t == UInt64.MAX:
        raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
    return t


def apply_type[V: CheckView](v: V, mut s: Scratch, function_type: Ref, start: Int) raises CheckFail -> Ref:
    """Apply a function type to the argument types `s.refs[start:]` in turn.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        function_type: The function's type.
        start: Where the argument types start.

    Returns:
        The result type.

    Raises:
        CheckFail: `ILL_TYPED`; `LIMIT`; `STORAGE`.
    """
    var t = function_type
    var arrow = v.core().arrow
    for i in range(start, len(s.refs)):
        s.charge(1)
        if t_head(v, s, t) != arrow or t_child(v, s, t, 0) != s.refs[i]:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
        t = t_child(v, s, t, 1)
    return t


def spine_type[V: CheckView](v: V, mut s: Scratch, sig: UInt32, instance: Ref, decl: UInt32, start: Int) raises CheckFail -> Ref:
    """Type a constant's spine from its term arguments' types `s.refs[start:]`: by rule ACU for an ACU instance with two or more, else by rule App (Definition T-4).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        instance: The instance `c[τ̄]`.
        decl: The constant.
        start: Where the argument types start.

    Returns:
        The spine's type.

    Raises:
        CheckFail: `ILL_TYPED`; `LIMIT`; `CAPACITY`; `STORAGE`; `UNREADY`.
    """
    if len(s.refs) - start >= 2:
        var inst = instance_info(v, s, sig, instance)
        if inst.acu != NONE:
            for i in range(start, len(s.refs)):
                if s.refs[i] != inst.carrier:
                    raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
            return inst.carrier
    return apply_type(v, s, constant_type(v, s, decl, instance), start)


def infer_type[V: CheckView](v: V, mut s: Scratch, sig: UInt32, comp: UInt64, root: Ref) raises CheckFail -> Ref:
    """Check a bound-closed term and infer its type, with environments of binder types (K1.6, A07).

    Termination: a post-order task machine over the term's DAG; a node's
    type is computed once per environment and memoized under the
    computation's name. One unit per task, including memo hits, and per
    child scheduled (G3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        comp: The computation's name.
        root: A bound-closed node.

    Returns:
        Its type.

    Raises:
        CheckFail: `ILL_TYPED`; `SCOPE` for a local the view does not hold; `LIMIT`; `CAPACITY`; `STORAGE`; `UNREADY`.
    """
    var base = len(s.words)
    s.words.append(root)
    s.words.append(0)
    s.words.append(_ENTER)
    while len(s.words) > base:
        s.charge(1)
        var phase = s.words.pop()
        var env = Int(s.words.pop())
        var n = s.words.pop()
        if t_loose(v, s, n) == 0:
            env = 0
        var key = _type_key(comp, env)
        if phase == _ENTER and s.memo.get(key, n) != UInt64.MAX:
            continue
        if phase == _ENTER and n != root and env == 0:
            # A closed node with a known fact: its type is the fact's.
            var known = _known(v, s, sig, n)
            if known >= 0:
                s.memo.put(key, n, s.infos[known].type)
                continue
        var c = t_class(v, s, n)
        var count = t_arity(v, s, n)
        s.charge(UInt64(count))
        if c == K_BOUND:
            var i = Int(t_payload(v, s, n))
            if i >= _env_length(s, env):
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            s.memo.put(key, n, _env_lookup(s, env, i))
        elif c == K_LOCAL:
            var l = local_of(s, t_payload(v, s, n))
            if l == NONE:
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
            s.memo.put(key, n, Ref(v.local_type(l)))
        elif c == K_LAMBDA or c == K_LET:
            var binder = t_child(v, s, n, 0)
            var body = t_child(v, s, n, count - 1)
            if not is_type_ref(v, s, binder):
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            var body_env = _env_push(s, env, binder)
            if phase == _ENTER:
                s.words.append(n)
                s.words.append(UInt64(env))
                s.words.append(_EXIT)
                s.words.append(body)
                s.words.append(UInt64(body_env))
                s.words.append(_ENTER)
                if c == K_LET:
                    s.words.append(t_child(v, s, n, 1))
                    s.words.append(UInt64(env))
                    s.words.append(_ENTER)
                continue
            var body_type = _type_at(v, s, comp, body, body_env)
            if c == K_LET:
                if _type_at(v, s, comp, t_child(v, s, n, 1), env) != binder:
                    raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
                s.memo.put(key, n, body_type)
            else:
                var b2 = len(s.refs)
                s.refs.append(binder)
                s.refs.append(body_type)
                s.memo.put(key, n, make_node(v, s, v.core().arrow, 0, 0, b2))
        elif c == K_APPLY or c == K_CONSTANT:
            var decl = t_decl(v, s, n) if c == K_CONSTANT else NONE
            var first = type_arity(v, s, t_head(v, s, n)) if c == K_CONSTANT else 0
            if c == K_CONSTANT:
                if first > count:
                    raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
                for i in range(first):
                    if not is_type_ref(v, s, t_child(v, s, n, i)):
                        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            if phase == _ENTER:
                s.words.append(n)
                s.words.append(UInt64(env))
                s.words.append(_EXIT)
                for i in range(first, count):
                    s.words.append(t_child(v, s, n, i))
                    s.words.append(UInt64(env))
                    s.words.append(_ENTER)
                continue
            var b2 = len(s.refs)
            if c == K_CONSTANT:
                for i in range(first, count):
                    s.refs.append(_type_at(v, s, comp, t_child(v, s, n, i), env))
                var instance = n
                if first != count:
                    var b3 = len(s.refs)
                    for i in range(first):
                        s.refs.append(t_child(v, s, n, i))
                    instance = make_node(v, s, t_head(v, s, n), 0, 0, b3)
                var t = spine_type(v, s, sig, instance, decl, b2)
                s.refs.shrink(b2)
                s.memo.put(key, n, t)
                continue
            var f = t_child(v, s, n, 0)
            for i in range(1, count):
                s.refs.append(_type_at(v, s, comp, t_child(v, s, n, i), env))
            var t: Ref
            var fd = t_decl(v, s, f) if t_class(v, s, f) == K_CONSTANT else NONE
            if fd != NONE and t_arity(v, s, f) == Int(v.decl_params(fd)):
                # A bare constant instance applied: type the spine, by rule ACU when it applies (Definition T-4).
                t = spine_type(v, s, sig, f, fd, b2)
            else:
                t = apply_type(v, s, _type_at(v, s, comp, f, env), b2)
            s.refs.shrink(b2)
            s.memo.put(key, n, t)
        elif c == K_LITERAL:
            # A literal atom: a canonical encoding of a value other than 0 and 1 (C1.4).
            var kind = t_decl(v, s, n)
            var value = unit_value(_impl_of(v, kind), False)
            var length = 0
            _ = _prepare(v, s, kind, n, value, length)
            s.memo.put(key, n, Ref(v.decl_type(kind)))
        else:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var result = s.memo.get(_type_key(comp, 0), root)
    if result == UInt64.MAX:
        raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
    return result


def _impl_of[V: CheckView](v: V, kind: UInt32) raises CheckFail -> LiteralImpl:
    return LiteralImpl(v.lit_impl(kind))


from .literal_values import LiteralImpl


# ---------------------------------------------------------------------- facts


def _aggregate[V: CheckView](v: V, mut s: Scratch, sig: UInt32, comp: UInt64, root: Ref, start: Int) raises CheckFail -> Bool:
    # Collect, as sorted tagged items on `s.set_words[start:]`, the declarations of the term's symbols (ACU declarations of
    # spines of three or more arguments included), its locals, and its sorted type variables, walking its DAG and its
    # locals' types once each (K1.6, Requirement Q-R1). A closed node below the root with a known fact is not entered:
    # its home is pushed on `s.words` and its locals and sorted type variables join the items. Returns True when the walk
    # met a β-redex or a known non-canonical closed node, so the term is not canonical without rebuilding it.
    var seen = TAG_SEEN | (comp & 0xFFFF_FFFF)
    var not_canonical = False
    var rs = len(s.refs)
    s.refs.append(root)
    while len(s.refs) > rs:
        s.charge(1)
        var n = s.refs.pop()
        if s.memo.get(seen, n) != UInt64.MAX:
            continue
        s.memo.put(seen, n, 1)
        if n != root and t_loose(v, s, n) == 0:
            # A closed node with a known fact contributes its home, its locals and its sorted type variables.
            var known = _known(v, s, sig, n)
            if known >= 0:
                var info = s.infos[known]
                if info.flags & FACT_CANONICAL == 0:
                    not_canonical = True
                s.words.append(info.home)
                for i in range(dset_count(v, s, info.locals)):
                    s.set_words.append(dset_item(v, s, info.locals, i))
                for i in range(dset_count(v, s, info.sorts)):
                    s.set_words.append(dset_item(v, s, info.sorts, i))
                continue
        var c = t_class(v, s, n)
        var count = t_arity(v, s, n)
        s.charge(UInt64(count))
        if c == K_LOCAL:
            var l = local_of(s, t_payload(v, s, n))
            if l == NONE:
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
            s.set_words.append(dep_item(DEP_LOCAL, l))
            s.refs.append(Ref(v.local_type(l)))
            continue
        if c == K_TVAR:
            if count > 0:
                if is_scratch(n):
                    raise fail(RefusalKind.UNREADY, DETAIL_SCRATCH_ANSWER)
                # A sorted type variable α^S: S normalized (`check_sort_atoms`), and its classes count as the
                # term's declarations, as a type constructor's does (Definition Y-11).
                check_sort_atoms(v, s, n)
                for i in range(count):
                    s.set_words.append(dep_item(DEP_DECL, atom_class(v, s, t_child(v, s, n, i))))
                s.set_words.append(dep_item(DEP_TVAR, UInt32(n)))
            continue
        if c == K_CONSTANT or c == K_TYPE_CONSTRUCTOR or c == K_LITERAL:
            var d = t_decl(v, s, n)
            s.set_words.append(dep_item(DEP_DECL, d))
            # A constant's type arguments: its declaration's parameters, or for a part its type's variables (S-3).
            var arity = type_arity(v, s, t_head(v, s, n)) if c == K_CONSTANT else Int(v.decl_params(d))
            if c == K_TYPE_CONSTRUCTOR and count != arity:
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
            if c == K_CONSTANT and count - arity >= 3:
                var b2 = len(s.refs)
                for i in range(arity):
                    s.refs.append(t_child(v, s, n, i))
                var instance = make_node(v, s, t_head(v, s, n), 0, 0, b2)
                var inst = instance_info(v, s, sig, instance)
                if inst.acu != NONE:
                    s.set_words.append(dep_item(DEP_DECL, inst.acu))
        elif c == K_CLASS:
            continue
        elif c == K_APPLY and t_class(v, s, t_child(v, s, n, 0)) == K_LAMBDA:
            not_canonical = True
        for i in range(count):
            s.refs.append(t_child(v, s, n, i))
    sort_unique_words(s, start)
    return not_canonical


def _known[V: CheckView](v: V, mut s: Scratch, sig: UInt32, t: Ref) raises CheckFail -> Int:
    # The index in `s.infos` of what is known of a node for the signature: from the row memo, the chunk memo or a
    # published fact; -1 when nothing is. Charges nothing.
    var hit = s.memo.get(TAG_INFO | UInt64(sig), t)
    if hit != UInt64.MAX:
        return Int(hit)
    if is_scratch(t):
        return -1
    var logged = s.chunk.get(UInt64(t), UInt64(sig))
    if logged != UInt64.MAX:
        _ = _remember(s, sig, t, _info_of(s.facts[Int(logged)]))
        return len(s.infos) - 1
    var published = v.fact(UInt32(t), sig)
    if published:
        _ = _remember(s, sig, t, _info_of(published.value()))
        return len(s.infos) - 1
    return -1


def term_info[V: CheckView](v: V, mut s: Scratch, sig: UInt32, t: Ref) raises CheckFail -> Info:
    """Read or establish what a bound-closed node is for a signature (KC1.7, item 6).

    The fact is read from the row memo, the chunk memo or the view, or
    derived from its children's facts, deriving theirs first. Whichever
    route gives it, the check is charged the fact's weight: a function of
    the term and the signature only (Definition LC-18), so a cached fact
    only makes the work faster. Derivation itself is not charged.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        t: A node.

    Returns:
        Its info.

    Raises:
        CheckFail: `ILL_TYPED` for a term that is open or ill typed; `SCOPE`; `LIMIT`; `CAPACITY`; `STORAGE`; `UNREADY`.
    """
    var known = _known(v, s, sig, t)
    if known < 0:
        if t_loose(v, s, t) != 0:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_OPEN)
        # Derivation is charged by the weight, not by its steps, which depend on what was cached.
        var steps = s.steps
        var charged = s.charged
        s.steps = UInt64.MAX
        try:
            _derive_all(v, s, sig, t)
        except e:
            s.steps = steps
            s.charged = charged
            raise e
        s.steps = steps
        s.charged = charged
        known = Int(s.memo.get(TAG_INFO | UInt64(sig), t))
    var info = s.infos[known]
    s.charge(info.weight)
    return info


def _derive_all[V: CheckView](v: V, mut s: Scratch, sig: UInt32, t: Ref) raises CheckFail:
    # Derive the facts of the closed nodes below `t` that lack one, children first (G2: an explicit stack; each node
    # is derived once, so the walk ends with the DAG).
    var base = len(s.refs)
    s.refs.append(t)
    while len(s.refs) > base:
        var n = s.refs[len(s.refs) - 1]
        var closed = t_loose(v, s, n) == 0
        if (closed and _known(v, s, sig, n) >= 0) or (not closed and s.memo.get(TAG_SEEN_OPEN, n) != UInt64.MAX):
            _ = s.refs.pop()
            continue
        var pushed = False
        var c = t_class(v, s, n)
        if c == K_LOCAL:
            var l = local_of(s, t_payload(v, s, n))
            if l != NONE and _known(v, s, sig, Ref(v.local_type(l))) < 0:
                s.refs.append(Ref(v.local_type(l)))
                pushed = True
        elif c != K_TVAR and c != K_CLASS:
            for i in range(t_arity(v, s, n)):
                var child = t_child(v, s, n, i)
                if t_loose(v, s, child) == 0:
                    if _known(v, s, sig, child) < 0:
                        s.refs.append(child)
                        pushed = True
                elif s.memo.get(TAG_SEEN_OPEN, child) == UInt64.MAX:
                    # An open part: walked for the closed nodes inside it, which get facts of their own.
                    s.refs.append(child)
                    pushed = True
        if pushed:
            continue
        _ = s.refs.pop()
        if closed:
            _derive_one(v, s, sig, n)
        else:
            s.memo.put(TAG_SEEN_OPEN, n, 1)


struct _WeightFold[
    V: CheckView,
    vo: ImmOrigin,
    no: ImmOrigin,
    co: ImmOrigin,
    fo: ImmOrigin,
    io: MutOrigin,
    mo: MutOrigin,
](GraphFoldHandler):
    comptime Node = Ref
    comptime Result = UInt64
    comptime Error = CheckFail

    var v: Pointer[Self.V, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var chunk: Pointer[MemoTable, Self.co]
    var facts: Pointer[List[Fact], Self.fo]
    var infos: Pointer[List[Info], Self.io]
    var memo: Pointer[MemoTable, Self.mo]
    var sig: UInt32

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: Self.V,
        ref [Self.no] nodes: List[SNode],
        ref [Self.co] chunk: MemoTable,
        ref [Self.fo] facts: List[Fact],
        ref [Self.io] infos: List[Info],
        ref [Self.mo] memo: MemoTable,
        sig: UInt32,
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.chunk = Pointer(to=chunk)
        self.facts = Pointer(to=facts)
        self.infos = Pointer(to=infos)
        self.memo = Pointer(to=memo)
        self.sig = sig

    @always_inline
    def enter(mut self, node: Ref, state: NoneType) raises CheckFail -> Optional[UInt64]:
        var hit = self.memo[].get(TAG_WEIGHT, node)
        if hit != UInt64.MAX:
            return Optional(hit)
        if _ref_loose(self.v[], self.nodes[], node) == 0:
            var info_key = TAG_INFO | UInt64(self.sig)
            var known = self.memo[].get(info_key, node)
            if known != UInt64.MAX:
                return Optional(self.infos[][Int(known)].weight)
            if not is_scratch(node):
                var logged = self.chunk[].get(UInt64(node), UInt64(self.sig))
                if logged != UInt64.MAX:
                    var info = _info_of(self.facts[][Int(logged)])
                    self.infos[].append(info)
                    self.memo[].put(info_key, node, UInt64(len(self.infos[]) - 1))
                    return Optional(info.weight)
                var published = self.v[].fact(UInt32(node), self.sig)
                if published:
                    var info = _info_of(published.value())
                    self.infos[].append(info)
                    self.memo[].put(info_key, node, UInt64(len(self.infos[]) - 1))
                    return Optional(info.weight)
        return None

    @always_inline
    def fold(mut self, node: Ref, state: NoneType, children: Span[UInt64, _]) raises CheckFail -> UInt64:
        var w = UInt64(1 + len(children))
        for cw in children:
            w = add_weight(w, cw)
        var clamped = min(w, UInt64.MAX - 1)
        self.memo[].put(TAG_WEIGHT, node, clamped)
        return clamped


def _weight_of[V: CheckView](v: V, mut s: Scratch, sig: UInt32, n: Ref) raises CheckFail -> UInt64:
    # w(n) = 1 + arity + Σ w(child), saturating: a closed child's from its fact, an open one's by a memoized walk.
    if t_loose(v, s, n) == 0:
        var known = _known(v, s, sig, n)
        if known >= 0:
            return s.infos[known].weight
    var hit = s.memo.get(TAG_WEIGHT, n)
    if hit != UInt64.MAX:
        return hit
    var graph = _RefGraphView(v, s.nodes, s.ops)
    var handler = _WeightFold(v, s.nodes, s.chunk, s.facts, s.infos, s.memo, sig)
    return dag_fold(graph, n, handler)


def _derive_one[V: CheckView](v: V, mut s: Scratch, sig: UInt32, t: Ref) raises CheckFail:
    # A node's fact, from its closed children's facts and a walk of its open parts (the bodies of its binders).
    s.comp += 1
    var comp = s.comp
    var type_node = is_type_ref(v, s, t)
    var type = NO_REF
    if not type_node:
        type = infer_type(v, s, sig, comp, t)
    var start = len(s.set_words)
    var homes = len(s.words)
    var redex = _aggregate(v, s, sig, comp, t, start)
    var end = len(s.set_words)
    # The home: the root theory joined with the theory just after each declaration and the homes of known children.
    var home = UInt64(v.core().root)
    for i in range(homes, len(s.words)):
        home = th_join(v, s, home, s.words[i])
    s.words.shrink(homes)
    var scope = NONE
    for i in range(start, end):
        var item = s.set_words[i]
        if dep_tag(item) == DEP_DECL:
            home = th_join(v, s, home, th_after(v, s, dep_id(item)))
        elif dep_tag(item) == DEP_LOCAL:
            var frame = v.local_frame(dep_id(item))
            if frame == NONE:
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
            if scope == NONE or v.ctx_depth(frame) > v.ctx_depth(scope):
                scope = frame
    # Every local's frame lies on the innermost one's chain.
    for i in range(start, end):
        var item = s.set_words[i]
        if dep_tag(item) == DEP_LOCAL and not is_ancestor(v, s, v.local_frame(dep_id(item)), scope):
            raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
    # The locals and the sorted type variables, as sets of their own.
    var locals_start = len(s.set_words)
    for i in range(start, end):
        if dep_tag(s.set_words[i]) == DEP_LOCAL:
            s.set_words.append(s.set_words[i])
    var locals = seal_dset(v, s, locals_start)
    var sorts_start = len(s.set_words)
    for i in range(start, end):
        if dep_tag(s.set_words[i]) == DEP_TVAR:
            s.set_words.append(s.set_words[i])
    var sorts = seal_dset(v, s, sorts_start)
    s.set_words.shrink(start)
    var flags: UInt8 = 0
    if type_node:
        flags |= FACT_TYPE | FACT_CANONICAL
    else:
        # A redex, or a non-canonical part, makes the term non-canonical without a rebuild, so a rebuild never
        # performs β here; otherwise known-canonical children are skipped, and it costs the node's own step.
        if not redex and rebuild(v, s, sig, t) == t:
            flags |= FACT_CANONICAL
        if type == Ref(v.core().prop):
            flags |= FACT_PROP
    # The weight: one, the arity, and the children's weights; a local adds its type's.
    var w = UInt64(1 + t_arity(v, s, t))
    var c = t_class(v, s, t)
    if c == K_LOCAL:
        var l = local_of(s, t_payload(v, s, t))
        w = add_weight(w, s.infos[_known(v, s, sig, Ref(v.local_type(l)))].weight)
    elif c != K_TVAR and c != K_CLASS:
        for i in range(t_arity(v, s, t)):
            w = add_weight(w, _weight_of(v, s, sig, t_child(v, s, t, i)))
    var info = _remember(s, sig, t, Info(type, home, scope, sorts, locals, flags, w))
    publish_fact(s, sig, t, info)


def _remember(mut s: Scratch, sig: UInt32, t: Ref, info: Info) -> Info:
    s.infos.append(info)
    s.memo.put(TAG_INFO | UInt64(sig), t, UInt64(len(s.infos) - 1))
    return info


def _info_of(f: Fact) -> Info:
    return Info(
        NO_REF if f.type == NONE else Ref(f.type), UInt64(f.home), f.scope, UInt64(f.sorts), UInt64(f.locals), f.flags,
        f.weight,
    )


def publish_fact(mut s: Scratch, sig: UInt32, t: Ref, info: Info):
    """Log an info as a verified fact when every part of it is a row of the view (KC1.4, item 3).

    Args:
        s: The scratch.
        sig: The signature theory.
        t: The node.
        info: Its info.
    """
    if is_scratch(t) or (info.type != NO_REF and is_scratch(info.type)) or is_scratch(info.home):
        return
    if is_scratch(info.sorts) or is_scratch(info.locals):
        return
    s.facts.append(
        Fact(
            FactKey(UInt32(t), sig), s.row, UInt32(info.type) if info.type != NO_REF else NONE, UInt32(info.home),
            info.scope, UInt32(info.sorts), UInt32(info.locals), info.flags, info.weight,
        )
    )
