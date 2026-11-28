"""Matching an article statement against a declared statement on a proof DAG: the proposal step.

A declaration states `∀x₁ … xₙ. φ` at its type parameters. An article
axiom states an open proposition ψ. `_match_statement` strips the
statement's leading universal quantifiers and matches φ against ψ by
structure, binding each type parameter to a type and each stripped bound
variable to a closed subterm of ψ. It only proposes the instance: the
caller derives `use` at the types followed by one ∀-elimination per binder,
and compares the derived conclusion with ψ exactly, so every match is
confirmed by `use` and an exact comparison.

Matching reads rows only. Attempt-local node/depth memoization preserves sharing;
parameter setup, distinct pairs and their edges consume the work allowance.
"""
from termbank import BankError, Budget
from termbank.dag import DagView, HeadId, NodeId

comptime _UNBOUND: UInt64 = UInt64.MAX


struct _Instance(Movable):
    """A proposed instance: each type parameter's type and each stripped binder's term, outermost first."""

    var types: List[UInt64]
    """Per type parameter, its value; `_UNBOUND` when the statement leaves it free."""
    var terms: List[UInt64]
    """Per stripped binder, outermost first, its value."""
    var work: List[UInt64]
    """Pending (pattern, target, depth) triples."""

    def __init__(out self):
        self.types = List[UInt64]()
        self.terms = List[UInt64]()
        self.work = List[UInt64]()

    def reset(mut self, params: Int, binders: Int):
        """Clear for a statement with `params` type parameters and `binders` stripped binders."""
        self.types.clear()
        self.terms.clear()
        self.work.clear()
        for _ in range(params):
            self.types.append(_UNBOUND)
        for _ in range(binders):
            self.terms.append(_UNBOUND)


def _is_forall(view: DagView, n: UInt64) raises BankError -> Bool:
    """Whether `n` is `∀[τ](λx:τ. b)`: the core's `forall` spine, its type argument then an abstraction."""
    var c = view.core()
    var row = view.node(NodeId(UInt32(n)))
    if row.head.index != c.forall_ or row.arity != 2:
        return False
    return view.node(view.child(NodeId(UInt32(n)), 1)).head.index == c.lam


def _foralls(view: DagView, statement: UInt64, mut budget: Budget) raises BankError -> Int:
    """How many universal quantifiers lead the statement."""
    var n = 0
    var s = statement
    while _is_forall(view, s):
        budget.charge(1)
        n += 1
        s = UInt64(view.child(view.child(NodeId(UInt32(s)), 1), 1).index)
    return n


def _strip(view: DagView, statement: UInt64, binders: Int) raises BankError -> UInt64:
    """The body under the statement's first `binders` quantifiers (which `_foralls` counted)."""
    var s = statement
    for _ in range(binders):
        s = UInt64(view.child(view.child(NodeId(UInt32(s)), 1), 1).index)
    return s


def _bind(mut slot: UInt64, value: UInt64) -> Bool:
    if slot == _UNBOUND:
        slot = value
        return True
    return slot == value


def _match_statement(view: DagView, params: Span[UInt64, _], statement: UInt64, binders: Int, target: UInt64,
                     mut m: _Instance, mut budget: Budget) raises BankError -> Bool:
    """Propose the instance making the statement's body under `binders` quantifiers the target.

    Args:
        view: The bank.
        params: The declaration's type parameters' nodes.
        statement: Its statement.
        binders: How many leading quantifiers to strip, at most `_foralls(statement)`.
        target: The open proposition.
        m: Receives the instance.
        budget: Work allowance for distinct node/depth pairs, edges, and parameter lookup setup.

    Returns:
        Whether the structures agree. A type parameter that occurs only in a stripped binder's type stays
        `_UNBOUND`.

    Raises:
        BankError: When a read fails or the budget runs out.
    """
    m.reset(len(params), binders)
    # One attempt fixes the stripped binders and parameters; substitutions only gain consistent bindings.
    var seen = Dict[Tuple[UInt64, UInt64, UInt64], Bool]()
    var parameters = Dict[UInt64, Int]()
    for i in range(len(params)):
        budget.charge(1)
        if params[i] not in parameters:
            parameters[params[i]] = i
    var c = view.core()
    m.work.append(_strip(view, statement, binders))
    m.work.append(target)
    m.work.append(0)
    while len(m.work) > 0:
        budget.charge(1)
        var depth = m.work.pop()
        var t = m.work.pop()
        var p = m.work.pop()
        var pair = (p, t, depth)
        if pair in seen:
            continue
        seen[pair] = True
        var param = parameters.get(p)
        if param:
            if not _bind(m.types[param.value()], t):
                return False
            continue
        var rp = view.node(NodeId(UInt32(p)))
        if rp.head.index == c.bvar and rp.payload >= depth:
            # A stripped binder: index `depth` is the innermost one, `binders - 1` levels below the outermost.
            var k = Int(rp.payload - depth)
            if k >= binders or view.node(NodeId(UInt32(t))).loose != 0:
                return False
            if not _bind(m.terms[binders - 1 - k], t):
                return False
            continue
        if p == t and UInt64(rp.loose) <= depth:
            # Equal and free of stripped binders; a type parameter inside is the caller's exact comparison's.
            continue
        var rt = view.node(NodeId(UInt32(t)))
        if rp.head != rt.head or rp.payload != rt.payload or rp.arity != rt.arity:
            return False
        var binder = UInt64(view.head(rp.head).binder)
        for i in range(Int(rp.arity)):
            budget.charge(1)
            m.work.append(UInt64(view.child(NodeId(UInt32(p)), i).index))
            m.work.append(UInt64(view.child(NodeId(UInt32(t)), i).index))
            m.work.append(depth + (binder if i == Int(rp.arity) - 1 else 0))
    for v in m.terms:
        if v == _UNBOUND:
            return False
    return True
