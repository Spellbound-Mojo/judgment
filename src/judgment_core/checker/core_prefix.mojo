"""The core prefix of a `termbank.dag` bank: the logic core of K1.4 as committed rows (TD1.1, item 5).

`core_prefix` commits, in one fixed order, the structural heads with
their head classes, the root theory's segment and declarations with
their heads, the root theory, and the empty frame (context row 0), then
records the core ids with `DagWriter.set_core`. A library's references
and theory rows rely on identical core prefixes across banks, so the
order and every row's content are part of the format: changing either is
a format change.

The declarations and their bodies are K1.4's, in its order, except that
the arrow is declared second:
a head names its declaration, and every type after `Prop` needs the
arrow's head.

This module is the bootstrap, not part of the check path: the checker
checks the rows it commits like any others.
"""
from termbank import BankError, Budget
from termbank.dag import (
    CoreIds, CtxId, DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_TYPE_CONSTRUCTOR, DagWriter, DeclId, HeadId,
    NONE, NodeId, PoolId, SegId, TheoryId,
)

from ..checker_base import (
    K_APPLY, K_BOUND, K_CONSTANT, K_LAMBDA, K_LET, K_LOCAL, K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG, TVAR_FLAG,
    PAYLOAD_IMMEDIATE, PAYLOAD_NONE, PAYLOAD_POOLED,
)


def _name(mut w: DagWriter, text: StaticString, mut budget: Budget) raises BankError -> PoolId:
    return w.intern_bytes(text.as_bytes(), budget)


def _node(mut w: DagWriter, head: HeadId, children: List[NodeId], mut budget: Budget) raises BankError -> NodeId:
    return w.intern_node(head, 0, Span(children), budget)


def _type_constructor(mut w: DagWriter, g: SegId, parent: TheoryId, name: StaticString, head_name: StaticString,
                      arity: UInt32, mut budget: Budget) raises BankError -> HeadId:
    var ops = [_name(w, name, budget).index, arity]
    var d = w.declare(DECL_TYPE_CONSTRUCTOR, g, parent, Span(ops))
    return w.register_head(head_name.as_bytes(), arity, False, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_TYPE_CONSTRUCTOR)


def _constant(mut w: DagWriter, g: SegId, parent: TheoryId, name: StaticString, head_name: StaticString, type: NodeId,
              params: List[NodeId], mut budget: Budget) raises BankError -> HeadId:
    return _constant_decl(w, g, parent, name, head_name, type, params, budget)[1]


def _constant_decl(mut w: DagWriter, g: SegId, parent: TheoryId, name: StaticString, head_name: StaticString, type: NodeId,
                   params: List[NodeId], mut budget: Budget) raises BankError -> Tuple[DeclId, HeadId]:
    var ops: List[UInt32] = [_name(w, name, budget).index, type.index, UInt32(len(params))]
    for p in params:
        ops.append(p.index)
    var d = w.declare(DECL_CONSTANT, g, parent, Span(ops))
    var h = w.register_head(head_name.as_bytes(), UInt32(len(params)), True, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_CONSTANT)
    return (d, h)


def _definition(mut w: DagWriter, g: SegId, parent: TheoryId, name: StaticString, head_name: StaticString, type: NodeId,
                body: NodeId, params: List[NodeId], mut budget: Budget) raises BankError -> HeadId:
    # Layout `STRN*T;`: name, type, body, transparent, parameters.
    var ops: List[UInt32] = [_name(w, name, budget).index, type.index, body.index, UInt32(1), UInt32(len(params))]
    for p in params:
        ops.append(p.index)
    var d = w.declare(DECL_DEFINITION, g, parent, Span(ops))
    return w.register_head(head_name.as_bytes(), UInt32(len(params)), True, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_CONSTANT)


def core_prefix(mut w: DagWriter, mut budget: Budget) raises BankError -> CoreIds:
    """Commit the core prefix to an empty bank and record its ids (TD1.1, item 5; K1.4).

    Args:
        w: The bank's writer; nothing may have been committed yet.
        budget: Charged for every row.

    Returns:
        The core ids, as `set_core` recorded them.

    Raises:
        BankError: What the writer raises; `WORKSPACE` when the core is already recorded.
    """
    var none = DeclId(NONE)
    # The structural heads.
    var bvar = w.register_head(String("bvar").as_bytes(), 0, False, PAYLOAD_IMMEDIATE, 0, True, 0, none, budget, kind=K_BOUND)
    var local = w.register_head(
        String("local").as_bytes(), 0, False, PAYLOAD_IMMEDIATE, 0, False, LOCAL_FLAG, none, budget, kind=K_LOCAL, local=True
    )
    # A type variable's arguments are the atoms of its sort's classes; none for the empty sort (K2.8).
    var tvar = w.register_head(String("tvar").as_bytes(), 0, True, PAYLOAD_POOLED, 0, False, TVAR_FLAG, none, budget, kind=K_TVAR)
    var app = w.register_head(String("app").as_bytes(), 2, True, PAYLOAD_NONE, 0, False, 0, none, budget, kind=K_APPLY)
    var lam = w.register_head(String("lam").as_bytes(), 2, False, PAYLOAD_NONE, 1, False, 0, none, budget, kind=K_LAMBDA)
    var let_ = w.register_head(String("let").as_bytes(), 3, False, PAYLOAD_NONE, 1, False, 0, none, budget, kind=K_LET)
    # The root theory's segment, over the empty theory.
    var empty = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), budget)
    var g = w.new_segment(empty)
    # Prop and the arrow.
    var prop_h = _type_constructor(w, g, empty, "core.Prop", "type:core.Prop", 0, budget)
    var arrow = _type_constructor(w, g, empty, "core.arrow", "arrow", 2, budget)
    var prop = _node(w, prop_h, List[NodeId](), budget)
    var p_p = _node(w, arrow, [prop, prop], budget)
    var p_p_p = _node(w, arrow, [prop, p_p], budget)
    var alpha = w.intern_node(tvar, UInt64(_name(w, "a", budget).index), Span(List[NodeId]()), budget)
    var a_p = _node(w, arrow, [alpha, prop], budget)
    var forall_type = _node(w, arrow, [a_p, prop], budget)
    var eq_type = _node(w, arrow, [alpha, a_p], budget)
    var no_params = List[NodeId]()
    var alpha_only: List[NodeId] = [alpha]
    # The constants.
    var true_h = _constant(w, g, empty, "core.True", "const:core.True", prop, no_params, budget)
    var false_h = _constant(w, g, empty, "core.False", "const:core.False", prop, no_params, budget)
    var and_h = _constant(w, g, empty, "core.and", "const:core.and", p_p_p, no_params, budget)
    var or_h = _constant(w, g, empty, "core.or", "const:core.or", p_p_p, no_params, budget)
    var imp = _constant(w, g, empty, "core.imp", "const:core.imp", p_p_p, no_params, budget)
    var forall_ = _constant(w, g, empty, "core.forall", "const:core.forall", forall_type, alpha_only, budget)
    var eq_dh = _constant_decl(w, g, empty, "core.eq", "const:core.eq", eq_type, alpha_only, budget)
    var eq = eq_dh[1]
    var true_n = _node(w, true_h, List[NodeId](), budget)
    var false_n = _node(w, false_h, List[NodeId](), budget)
    # The definitions and the axiom of K1.4, as canonical nodes with bound variables.
    var b0 = w.intern_node(bvar, 0, Span(List[NodeId]()), budget)
    var b1 = w.intern_node(bvar, 1, Span(List[NodeId]()), budget)
    var b2 = w.intern_node(bvar, 2, Span(List[NodeId]()), budget)
    var not_body = _node(w, lam, [prop, _node(w, imp, [b0, false_n], budget)], budget)
    var iff_inner = _node(w, and_h, [_node(w, imp, [b1, b0], budget), _node(w, imp, [b0, b1], budget)], budget)
    var iff_body = _node(w, lam, [prop, _node(w, lam, [prop, iff_inner], budget)], budget)
    var p_x = _node(w, app, [b2, b0], budget)
    var all_x = _node(w, forall_, [alpha, _node(w, lam, [alpha, _node(w, imp, [p_x, b1], budget)], budget)], budget)
    var all_q = _node(w, forall_, [prop, _node(w, lam, [prop, _node(w, imp, [all_x, b0], budget)], budget)], budget)
    var exists_body = _node(w, lam, [a_p, all_q], budget)
    var ext = _node(
        w, imp, [_node(w, imp, [b1, b0], budget), _node(w, imp, [_node(w, imp, [b0, b1], budget), _node(w, eq, [prop, b1, b0], budget)], budget)],
        budget,
    )
    var all_pq = _node(
        w, forall_, [prop, _node(w, lam, [prop, _node(w, forall_, [prop, _node(w, lam, [prop, ext], budget)], budget)], budget)], budget
    )
    _ = _definition(w, g, empty, "core.not", "const:core.not", p_p, not_body, no_params, budget)
    _ = _definition(w, g, empty, "core.iff", "const:core.iff", p_p_p, iff_body, no_params, budget)
    _ = _definition(w, g, empty, "core.exists", "const:core.exists", forall_type, exists_body, alpha_only, budget)
    var px_ops = [_name(w, "core.propext", budget).index, all_pq.index, UInt32(0)]
    var propext = w.declare(DECL_AXIOM, g, empty, Span(px_ops))
    # The type `itself` and the constant `TYPE[α]` (Definition Y-7, K2.8).
    var itself_h = _type_constructor(w, g, empty, "core.itself", "type:core.itself", 1, budget)
    var itself_a = _node(w, itself_h, [alpha], budget)
    var type_h = _constant(w, g, empty, "core.TYPE", "const:core.TYPE", itself_a, alpha_only, budget)
    # The root theory, the empty frame over it, and the recorded ids.
    var vec = [g.index, UInt32(15)]
    var root = w.intern_theory(Span(vec), 0, TheoryId.none(), budget)
    var no_sorts = w.intern_dset(Span(List[UInt64]()), budget)
    _ = w.intern_context(CtxId(NONE), root, no_sorts)
    var ids = CoreIds(
        bvar.index, local.index, tvar.index, app.index, lam.index, let_.index, arrow.index, eq.index, imp.index,
        forall_.index, eq_dh[0].index, propext.index, prop.index, true_n.index, false_n.index, root.index, type_h.index,
        and_h.index, or_h.index,
    )
    w.set_core(ids)
    return ids
