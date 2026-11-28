"""Statement keys: a statement up to a sort-preserving renaming of its type variables (Definitions I-1 and I-5).

A statement's key is its canonical form after its type variables are
renamed to `?0, ?1, …`, each keeping its sort. With at most `PERMUTED`
type variables the key is the least such renaming in the structural
order (T1.6), so two statements share a key exactly when one is the
other renamed. With more, the variables are renamed in their order of
first occurrence (Definition S-3). The key's order lists the statement's
own variables by canonical position. The renaming is built on the
checker's scratch.
"""
from termbank import fnv1a64

from .checker_base import CheckFail, NONE, Ref
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_terms import compare_refs, make_node, t_arity, t_child, t_head, type_params
from .checker_engine import subst_term_types

comptime PERMUTED = 6
"""Type variables up to which every renaming is compared."""



@fieldwise_init
struct StatementKey(ImplicitlyCopyable, TrivialRegisterPassable):
    """A statement's key (Definition I-5)."""

    var node: Ref
    """The canonical renamed statement: a view node or a scratch node, equal for statements equal up to renaming."""
    var order_start: Int
    """The statement's own type variables, by canonical position, are `s.words[order_start:order_start + count]`."""
    var count: Int
    """How many type variables the statement has."""


def key_variable[V: CheckView](v: V, mut s: Scratch, tvar: Ref, position: Int) raises CheckFail -> Ref:
    """Make the key's variable `?position` with the sort of a type variable (Definition I-5).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        tvar: The variable it renames; its arguments are its sort's atoms.
        position: Its canonical position.

    Returns:
        `?position`, in decimal, with `tvar`'s sort atoms.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    s.lit.clear()
    s.lit.append(UInt8(ord("?")))
    var digits = 1
    var k = position
    while k >= 10:
        digits += 1
        k //= 10
    for _ in range(digits):
        s.lit.append(0)
    k = position
    for i in range(digits):
        s.lit[digits - i] = UInt8(ord("0") + k % 10)
        k //= 10
    var start = len(s.refs)
    for i in range(t_arity(v, s, tvar)):
        s.refs.append(t_child(v, s, tvar, i))
    var p = v.lookup_bytes(s.lit, s.below_pool)
    if p != NONE:
        return make_node(v, s, t_head(v, s, tvar), UInt64(p), 0, start)
    var span = s.add_span(fnv1a64(Span(s.lit)))
    return make_node(v, s, t_head(v, s, tvar), span, 1, start)


def _renamed[V: CheckView](v: V, mut s: Scratch, sig: UInt32, statement: Ref, order: Int, n: Int) raises CheckFail -> Ref:
    # The statement with `s.words[order + i]` renamed `?i`, for each i, canonical for the signature.
    var map_start = len(s.words)
    for i in range(n):
        var from_ = Ref(s.words[order + i])
        s.words.append(from_)
        s.words.append(key_variable(v, s, from_, i))
    var out = subst_term_types(v, s, sig, statement, map_start, n)
    s.words.shrink(map_start)
    return out


def _next_permutation(mut s: Scratch, start: Int, n: Int) -> Bool:
    # The next permutation of `s.words[start:start + n]` in lexicographic order; False after the last.
    var i = n - 2
    while i >= 0 and s.words[start + i] >= s.words[start + i + 1]:
        i -= 1
    if i < 0:
        return False
    var j = n - 1
    while s.words[start + j] <= s.words[start + i]:
        j -= 1
    var t = s.words[start + i]
    s.words[start + i] = s.words[start + j]
    s.words[start + j] = t
    var lo = i + 1
    var hi = n - 1
    while lo < hi:
        t = s.words[start + lo]
        s.words[start + lo] = s.words[start + hi]
        s.words[start + hi] = t
        lo += 1
        hi -= 1
    return True


def statement_key[V: CheckView](v: V, mut s: Scratch, sig: UInt32, statement: Ref) raises CheckFail -> StatementKey:
    """Key a closed statement canonical for a signature, up to renaming its type variables (Definition I-5).

    The candidates are the renamings `order[i] ↦ ?i` for every order of
    the statement's type variables when there are at most `PERMUTED`,
    else for the first-occurrence order alone; the key is the least
    candidate in the structural order, the first in lexicographic order
    of positions among equals. `?i` keeps the sort of `order[i]`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch; the key's order is left on `s.words`.
        sig: The signature theory.
        statement: A closed statement, canonical for `sig`.

    Returns:
        The key: the statement itself, with an empty order, when it has no type variables.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; what the substitution raises.
    """
    var order = len(s.words)
    var n = type_params(v, s, statement)
    if n == 0:
        return StatementKey(statement, order, 0)
    s.charge(UInt64(1 + n))
    var best = _renamed(v, s, sig, statement, order, n)
    if n > 1 and n <= PERMUTED:
        # Permute positions 0..n-1 on `s.words[perm:]`; the variables stay at `s.words[order:]`.
        var perm = len(s.words)
        for i in range(n):
            s.words.append(UInt64(i))
        var best_perm = len(s.words)
        for i in range(n):
            s.words.append(UInt64(i))
        var candidate_order = len(s.words)
        for _ in range(n):
            s.words.append(0)
        while _next_permutation(s, perm, n):
            s.charge(UInt64(1 + n))
            for i in range(n):
                s.words[candidate_order + i] = s.words[order + Int(s.words[perm + i])]
            var candidate = _renamed(v, s, sig, statement, candidate_order, n)
            if candidate != best and compare_refs(v, s, candidate, best) < 0:
                best = candidate
                for i in range(n):
                    s.words[best_perm + i] = s.words[perm + i]
        # The order the best candidate renamed, in place of the first-occurrence order.
        for i in range(n):
            s.words[candidate_order + i] = s.words[order + Int(s.words[best_perm + i])]
        for i in range(n):
            s.words[order + i] = s.words[candidate_order + i]
        s.words.shrink(perm)
    return StatementKey(best, order, n)
