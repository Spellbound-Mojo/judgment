"""Sorts over the DAG: class atoms, the initial class order, and normalized sorted type variables.

Trusted (KC1.6). A *sort* is a finite set of classes (Definition Y-9),
stored as the children of a `tvar` node: a sort node, with the empty
name, or a sorted type variable `α^S`, with its name. Each child is a
class atom, a leaf whose head is a class's part 0 (`K_CLASS`).

Type-variable identity uses the *structural* sort: the classes are
normalized to the minimal ones under the initial class order, the
superclass edges of the class declarations only, and listed in the
structural order (`precedes`); class relations (Definition Y-10a) are
semantic and never change a variable's identity (the classes page,
"Structural and semantic sorts"). `check_sort_atoms` decides that form,
and the fact walk (`checker_facts._aggregate`) applies it to every sorted
type variable, counting each class as a declaration of the term
(Definition Y-11), so that its home includes the classes.

Searches use `s.words` as their work list above a mark and restore it,
charging one step per class visited.

**Answers in a theory** are in `checker_answers`.
"""
from std.collections import Dict
from .checker_base import (
    CheckFail, NONE, Ref, RefusalKind, fail, K_CLASS, DETAIL_ILL_FORMED,
)
from termbank.dag import DECL_CLASS
from .checker_view import CheckView
from .checker_scratch import Scratch
from .checker_terms import t_head, t_arity, t_child, precedes


def atom_class[V: CheckView](v: V, mut s: Scratch, atom: Ref) raises CheckFail -> UInt32:
    """Read the class a class atom names.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        atom: A child of a sort node or a sorted type variable.

    Returns:
        The class declaration.

    Raises:
        CheckFail: `ILL_TYPED` (`ILL_FORMED`) when the node is not a class's atom; `STORAGE`.
    """
    var h = t_head(v, s, atom)
    if v.head_class(h) != K_CLASS or v.head_part(h) != 0 or t_arity(v, s, atom) != 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var c = v.head_decl(h)
    if c == NONE or v.decl_kind(c) != DECL_CLASS:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    return c


def superclass_count[V: CheckView](v: V, c: UInt32) raises CheckFail -> Int:
    """Count a class's direct superclasses (K2.8, `S*D;*D;R`), which are its operands 2 onward.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        c: A class.

    Returns:
        The count.

    Raises:
        CheckFail: `ILL_TYPED` (`ILL_FORMED`) for a declaration that is not a well-formed class; `STORAGE`.
    """
    var n = Int(v.decl_operand_count(c))
    if n < 2 or v.decl_kind(c) != DECL_CLASS:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    var nsup = Int(v.decl_operand(c, 1))
    if 2 + nsup > n:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    return nsup


def initially_below[V: CheckView](v: V, mut s: Scratch, c: UInt32, d: UInt32) raises CheckFail -> Bool:
    """Decide `c ≤ d` in the initial class order: `d` is `c` or, transitively, a superclass of it (Definition Y-9).

    The order is acyclic: a class's superclasses are declared before it.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        c: A class.
        d: Another.

    Returns:
        Whether `c ≤ d` by superclass edges alone.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    if c == d:
        return True
    var base = len(s.words)
    var reserved = s.temporary_bytes
    try:
        var visited = Dict[UInt32, Bool]()
        s.reserve_temporary(32)
        s.room(8)
        visited[c] = True
        s.words.append(UInt64(c))
        var next = base
        var found = False
        while next < len(s.words) and not found:
            s.charge(1)
            var x = UInt32(s.words[next])
            next += 1
            var nsup = superclass_count(v, x)
            for i in range(nsup):
                var y = v.decl_operand(x, UInt32(2 + i))
                if y == d:
                    found = True
                    break
                if y not in visited:
                    s.reserve_temporary(32)
                    s.room(8)
                    visited[y] = True
                    s.words.append(UInt64(y))
        return found
    finally:
        s.words.shrink(base)
        s.temporary_bytes = reserved


def check_sort_atoms[V: CheckView](v: V, mut s: Scratch, n: Ref) raises CheckFail:
    """Decide that a `tvar` node's children form a normalized structural sort (Definition Y-9).

    Each child is a class atom; they are strictly increasing in the
    structural order, and no class is below another in the initial class
    order, so each sort has one representation.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        n: A sort node or a sorted type variable.

    Raises:
        CheckFail: `ILL_TYPED` (`ILL_FORMED`) otherwise; `LIMIT`; `STORAGE`.
    """
    var k = t_arity(v, s, n)
    var reserved = s.temporary_bytes
    try:
        s.reserve_temporary(UInt64(k) * 4)
        var classes = List[UInt32](capacity=k)
        for i in range(k):
            var a = t_child(v, s, n, i)
            classes.append(atom_class(v, s, a))
            if i > 0 and (t_child(v, s, n, i - 1) == a or not precedes(v, s, t_child(v, s, n, i - 1), a)):
                raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
        # Y-9: a strictly ordered sort is normalized iff every seed is minimal.
        # The charged multisource walk visits each strict ancestor once (G2/G3).
        _minimal_classes(v, s, classes)
        if len(classes) != k:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_ILL_FORMED)
    finally:
        s.temporary_bytes = reserved



def _minimal_classes[V: CheckView](v: V, mut s: Scratch, mut classes: List[UInt32]) raises CheckFail:
    # Y-9: retain the minimal classes in first-occurrence order, using superclass edges only.
    if len(classes) <= 1:
        s.charge(UInt64(len(classes)))
        return
    # Y-9's initial graph is acyclic. Visit each strict ancestor once, charging
    # each input, vertex and edge. Seeds are not visited until reached by an edge:
    # duplicates alone cannot dominate themselves, but another seed can.
    var reserved = s.temporary_bytes
    try:
        var selected = Dict[UInt32, Bool]()
        var reached = Dict[UInt32, Bool]()
        var work = List[UInt32]()
        for c in classes:
            s.charge(1)
            if c not in selected:
                s.reserve_temporary(40)
                selected[c] = True
                work.append(c)
        if len(selected) == 1:
            classes.shrink(1)
            return
        var next = 0
        while next < len(work):
            s.charge(1)
            var c = work[next]
            next += 1
            var count = superclass_count(v, c)
            s.charge(UInt64(count))
            for i in range(count):
                var p = v.decl_operand(c, UInt32(2 + i))
                if p not in reached:
                    s.reserve_temporary(40)
                    reached[p] = True
                    # Every seed is already queued, even if not processed yet.
                    if p not in selected:
                        work.append(p)
        var out = List[UInt32]()
        for c in classes:
            s.charge(1)
            if c not in reached and selected.get(c, False):
                s.reserve_temporary(4)
                selected[c] = False
                out.append(c)
        classes = out^
    finally:
        s.temporary_bytes = reserved

