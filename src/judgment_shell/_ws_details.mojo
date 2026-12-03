"""Dependencies, labels and details of a `Session`'s facts and steps, and the `Dependency` record.
"""
from .errors import LibErrorKind
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    CtxId, DagView, DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_DEFINITION, DECL_FACT,
    DECL_INSTANCE, DECL_INSTANCE_DEFINITION, decl_layout, DECL_LITERAL_KIND, DECL_PROVEN, DECL_SPECIFICATION,
    DECL_TYPE_DEFINITION, DeclId, DSetId, LITERAL_LAWS, NONE, ProofId, T_DECL, TheoryId,
)
from termbank.dag import DEP_HYP, operand_tables
from judgment_core import DagCheckView
from ._authored_format import format_syntax
from .errors import _charge, _kernel_error, LibError
from .dependency_class import DependencyClass
from ._ws_state import _DagState, _fact_key, _pool_string
from ._ws_rows import _settle
from ._ws_replay import _decl_deps, _ensure_authored, _evidence_signature


@fieldwise_init
struct Dependency(Copyable, Movable):
    """A declaration evidence rests on: its id, class and registered source."""

    var declaration: UInt32
    """The declaration, in the session's workspace."""
    var cls: DependencyClass
    """Its class: CORE for propext, a registered provenance's, or the structural class of its kind."""
    var source: String
    """Its registered source (`library|version|identity` for an imported statement); empty for none."""

    def declaration_id(self) -> UInt32:
        """The dependency's declaration row in the session's workspace.

        Returns:
            The declaration row id.
        """
        return self.declaration

    def dependency_class(self) -> DependencyClass:
        """The dependency's category (`DependencyClass`).

        Returns:
            The dependency category.
        """
        return self.cls

    def source_text(self) -> String:
        """The dependency's registered source (`library|version|identity`); empty for none.

        Returns:
            The source string.
        """
        return self.source.copy()


def _labels(mut st: _DagState, roots: List[UInt32], own: UInt32, signature: UInt32 = NONE) raises LibError -> Tuple[String, String]:
    # The labels for evidence citing `roots`: the axioms it assumes, through the session's theorems'
    # proofs, in declaration order; the core's declarations are the logic, not assumptions. `own` is the fact's own
    # declaration, labelled `[axiom]` when it is one.
    return _labels_tail(st, _axiom_ids(st, roots, signature), own)


def _axiom_ids(mut st: _DagState, roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> List[UInt32]:
    # The axioms evidence citing `roots` assumes, in declaration order; the core's declarations are the logic, not
    # assumptions.
    var view = st.ws[][].view()
    var core_decls = view.counts_at(st.core_end)[T_DECL]
    var axioms = List[UInt32]()
    for d in _dependency_ids(st, roots, signature):
        if d >= core_decls and view.decl_kind(DeclId(d)) == DECL_AXIOM:
            axioms.append(d)
    return axioms^


def _theory_signature(mut st: _DagState, theory: TheoryId) raises LibError -> UInt32:
    var view = st.ws[][].verified_view()
    return _evidence_signature(DagCheckView(view), theory)


def _context_signature(mut st: _DagState, context: UInt32) raises LibError -> UInt32:
    var view = st.ws[][].verified_view()
    return _evidence_signature(DagCheckView(view), view.context(CtxId(context)).theory)


def _dependency_ids(mut st: _DagState, roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> List[UInt32]:
    """Read K1.12's proof/signature evidence closure, sorted in declaration order.

    Finite checked declaration, summary and signature rows are each expanded
    once. Signature tips recurse through earlier declaration parents, using the
    position and instance indexes; no ambient declaration scan or proof replay.
    Every visit, edge, list copy and sort consumes the session work allowance.
    Generated facts already name their defining owner via Fact._decl/_part.
    """
    var view = st.ws[][].verified_view()
    st.fmt_charge(UInt64(len(roots)) + 1)
    var checked = DagCheckView(view)
    var pending = roots.copy()
    var signatures = List[UInt32]()
    if signature != NONE:
        signatures.append(signature)
    else:
        # A fact captures the signature at publication, not at this later read.
        for d in roots:
            st.fmt_charge(1)
            signatures.append(_evidence_signature(checked, view.decl(DeclId(d)).parent))
    var seen = Dict[UInt32, Bool]()
    var seen_signatures = Dict[UInt32, Bool]()
    var seen_summaries = Dict[UInt32, Bool]()
    var class_declarations = List[DeclId]()
    var class_declarations_loaded = False
    var out = List[UInt32]()
    while len(pending) or len(signatures):
        st.fmt_charge(1)
        if len(signatures):
            var sig = signatures.pop()
            if sig in seen_signatures:
                continue
            seen_signatures[sig] = True
            if sig == view.core().root:
                continue
            var theory = TheoryId(sig)
            var n = view.theory_count(theory)
            st.fmt_charge(UInt64(n))
            for i in range(n):
                var entry = view.theory_entry(theory, i)
                var tip = view.decl_at(entry[0], entry[1])
                if not tip:
                    raise LibError(LibErrorKind.KERNEL, "a checked signature has no declaration at its tip")
                var row = view.decl(tip.value())
                if row.kind == DECL_ACU_OPERATOR or row.kind == DECL_LITERAL_KIND or row.kind == DECL_CLASS_RELATION:
                    pending.append(tip.value().index)
                signatures.append(_evidence_signature(checked, row.parent))
            if n:
                # A prefix ending at an ACU or literal may also contain earlier class relations.
                if not class_declarations_loaded:
                    view.all_instances(class_declarations, st.budget)
                    view.all_relations(class_declarations, st.budget)
                    class_declarations_loaded = True
                for declaration in class_declarations:
                    st.fmt_charge(UInt64(_log2(n) + 2))
                    if view.visible(theory, declaration):
                        pending.append(declaration.index)
            continue
        var d = pending.pop()
        if d in seen:
            continue
        seen[d] = True
        out.append(d)
        var id = DeclId(d)
        var declaration = view.decl(id)
        var kind = declaration.kind
        if kind == DECL_PROVEN:
            # Use the original proof, not the declaration-time discharged closure.
            var proof = view.proof(ProofId(view.decl_operand(id, Int(declaration.ops_count) - 1)))
            signatures.append(proof.signature.index)
            if proof.deps.index not in seen_summaries:
                seen_summaries[proof.deps.index] = True
                st.fmt_charge(UInt64(view.dset_count(proof.deps)))
                pending.extend(_decl_deps(view, proof.deps))
        elif kind == DECL_ACU_OPERATOR:
            var start = Int(declaration.ntargs) + 3 + Int((declaration.flags & 2) != 0)
            st.fmt_charge(3)
            pending.append(view.decl_operand(id, start))
            pending.append(view.decl_operand(id, start + 1))
            if declaration.flags & 4:
                pending.append(view.decl_operand(id, start + 3))
        elif kind == DECL_LITERAL_KIND:
            st.fmt_charge(LITERAL_LAWS + 1)
            for law in range(LITERAL_LAWS):
                var cited = view.literal_law(id, law)
                if cited != NONE:
                    pending.append(cited)
            var base = view.literal(id).base
            if base != NONE:
                pending.append(base)
        elif (kind == DECL_INSTANCE or kind == DECL_CLASS_RELATION or kind == DECL_SPECIFICATION
              or kind == DECL_TYPE_DEFINITION):
            st.fmt_charge(1)
            pending.append(view.decl_operand(id, Int(declaration.ops_count) - 1))
    # The sort's n log n comparisons are charged first.
    st.fmt_charge(UInt64(len(out)) * UInt64(_log2(len(out)) + 1))
    sort(out)
    return out^


def _class_of(mut st: _DagState, d: UInt32) raises LibError -> DependencyClass:
    # A declaration's class (the API's contract): propext is
    # CORE; a registered provenance (an imported statement, a profile axiom) refines an axiom; otherwise the
    # structural class of its kind, the core's other declarations included (¬, ↔, ∃ are definitions).
    var view = st.ws[][].view()
    if d == view.core().propext:
        return DependencyClass.CORE
    if Int(d) in st.tables.provenance:
        return st.tables.provenance[Int(d)].cls
    var kind = view.decl_kind(DeclId(d))
    if kind == DECL_PROVEN:
        return DependencyClass.THEOREM
    if kind == DECL_ACU_OPERATOR:
        return DependencyClass.ACU
    if kind == DECL_LITERAL_KIND:
        return DependencyClass.LITERAL_KIND
    if kind == DECL_INSTANCE or kind == DECL_CLASS_RELATION:
        return DependencyClass.INSTANCE
    if (kind == DECL_DEFINITION or kind == DECL_TYPE_DEFINITION or kind == DECL_SPECIFICATION or kind == DECL_FACT
            or kind == DECL_INSTANCE_DEFINITION or kind == DECL_CLASS):
        return DependencyClass.DEFINITION
    return DependencyClass.UNCLASSIFIED


def _dependencies(mut st: _DagState, roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> List[Dependency]:
    # Each declaration evidence citing `roots` rests on, in declaration order, with its class and registered source.
    var out = List[Dependency]()
    for d in _dependency_ids(st, roots, signature):
        var source = String()
        if Int(d) in st.tables.provenance:
            var bytes = st.tables.provenance[Int(d)].source.byte_length()
            st.fmt_charge(UInt64(bytes) + 1)
            source = st.tables.provenance[Int(d)].source.copy()
        else:
            st.fmt_charge(1)
        out.append(Dependency(d, _class_of(st, d), source^))
    return out^


def _axiom_names(mut st: _DagState, roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> List[String]:
    # The global axioms evidence citing `roots` assumes, by name, in declaration order (as `Fact.axioms`).
    # Includes labeled admissions per `docs/content/library/spec/authoring.md`.
    var out = List[String]()
    var view = st.ws[][].view()
    for a in _axiom_ids(st, roots, signature):
        var pool = view.decl(DeclId(a)).name
        # Invalid UTF-8 expands fourfold; admit input, escaped bytes and the resulting string before copying.
        st.fmt_charge(9 * UInt64(view.pool_length(pool)) + 1)
        var name = _pool_string(view, pool)
        out.append(name^)
    return out^


def _admission_names(mut st: _DagState, roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> List[String]:
    # The labeled admissions evidence citing `roots` assumes, as `"name: reason"`, in declaration order.
    var out = List[String]()
    var view = st.ws[][].view()
    for a in _axiom_ids(st, roots, signature):
        var reason = st.tables.admitted.get(Int(a))
        if not reason:
            continue
        var pool = view.decl(DeclId(a)).name
        st.fmt_charge(9 * UInt64(view.pool_length(pool)) + UInt64(reason.value().byte_length()) + 3)
        var name = _pool_string(view, pool)
        out.append(String(name, ": ", reason.value()))
    return out^


def _indent_lines(mut st: _DagState, text: String, spaces: Int) raises LibError -> String:
    st.fmt_charge((UInt64(text.byte_length()) + 1) * UInt64(spaces + 2))
    var bytes = List[UInt8]()
    bytes.append(10)
    for _ in range(spaces):
        bytes.append(32)
    for b in text.as_bytes():
        bytes.append(b)
        if b == 10:
            for _ in range(spaces):
                bytes.append(32)
    return String(unsafe_from_utf8=bytes)


def _fact_details(state: ArcPointer[_DagState], roots: List[UInt32], signature: UInt32 = NONE) raises LibError -> String:
    ref st = state[]
    var all_axioms = _axiom_ids(st, roots, signature)
    var out = String()
    for admitted_pass in [False, True]:
        var count = 0
        for a in all_axioms:
            st.fmt_charge(1)
            if (Int(a) in st.tables.admitted) == admitted_pass:
                count += 1
        if count == 0:
            continue
        st.fmt_charge(48)
        out += String("\nAdmissions (" if admitted_pass else "\nGlobal axioms (", count, "):")
        for a in all_axioms:
            st.fmt_charge(1)
            if (Int(a) in st.tables.admitted) != admitted_pass:
                continue
            var view = st.ws[][].view()
            var pool = view.decl(DeclId(a)).name
            st.fmt_charge(9 * UInt64(view.pool_length(pool)) + 2)
            var name = _pool_string(view, pool)
            _ensure_authored(state, a, 0)
            var row = st.tables.fact_rows.get(_fact_key(a, 0))
            var stmt = format_syntax(st, row.value()) if row else String("…")
            st.fmt_charge(UInt64(name.byte_length()) + UInt64(stmt.byte_length()) + 2)
            out += _indent_lines(st, String(name, ": ", stmt), 2)
            if admitted_pass:
                var reason = st.tables.admitted.get(Int(a)).value()
                st.fmt_charge(UInt64(reason.byte_length()) + 8)
                out += _indent_lines(st, String("reason: ", reason), 4)
    return out^


def _labels_tail(mut st: _DagState, axioms: List[UInt32], own: UInt32) raises LibError -> Tuple[String, String]:
    var view = st.ws[][].view()
    var imported = 0
    var ordinary = List[UInt32]()
    var admissions = List[UInt32]()
    for a in axioms:
        if Int(a) in st.tables.import_version:
            imported += 1
        if Int(a) in st.tables.admitted:
            admissions.append(a)
        else:
            ordinary.append(a)
    var head = String()
    if imported:
        head += "[imported] "
    if len(admissions):
        head += String("[admitted ", len(admissions), "] ") if len(admissions) > 1 else String("[admitted] ")
    if own != NONE and view.decl_kind(DeclId(own)) == DECL_AXIOM and Int(own) not in st.tables.admitted:
        head += "[axiom] "
    elif len(ordinary):
        head += String("[assuming ", len(ordinary), " axiom] " if len(ordinary) == 1 else " axioms] ")
    var summary = String()
    if len(ordinary):
        summary += _name_list(st, view, "\n  axioms: ", ordinary)
    if len(admissions):
        summary += _name_list(st, view, "\n  admissions: ", admissions)
    return (head^, summary^)


def _name_list(mut st: _DagState, view: DagView, label: StaticString, decls: List[UInt32]) raises LibError -> String:
    # The label, then the first four declarations' names and how many more there are; each name read is charged.
    var text = String(label)
    var shown = 0
    for a in decls:
        var pool = view.decl(DeclId(a)).name
        st.fmt_charge(13 * UInt64(view.pool_length(pool)) + 2)
        var name = _pool_string(view, pool)
        if shown:
            text += ", "
        text += name
        shown += 1
        if shown == 4:
            break
    if len(decls) > shown:
        text += String(", … (+", len(decls) - shown, " more)")
    return text^


def _step_frames(mut st: _DagState, proof: UInt32) raises LibError -> List[UInt32]:
    var budget = Budget(UInt64.MAX)
    return _step_frames(st, proof, budget)


def _step_frames(mut st: _DagState, proof: UInt32, mut budget: Budget) raises LibError -> List[UInt32]:
    # The assume frames a natural-deduction row rests on: the tag-4 items of its D-set, in frame order (DSET).
    var view = st.ws[][].view()
    var deps: DSetId
    var n: Int
    try:
        deps = view.proof(ProofId(proof)).deps
        n = view.dset_count(deps)
    except e:
        raise _kernel_error("reading proof dependencies: ", e)
    _charge(budget, UInt64(n))
    st.fmt_charge(UInt64(n))
    var out = List[UInt32]()
    try:
        for i in range(n):
            var item = view.dset_item(deps, i)
            if item >> 32 == DEP_HYP:
                out.append(UInt32(item & 0xFFFF_FFFF))
    except e:
        raise _kernel_error("reading proof dependencies: ", e)
    return out^


def _step_roots(mut st: _DagState, proof: UInt32) raises LibError -> List[UInt32]:
    var view = st.ws[][].view()
    var deps = view.proof(ProofId(proof)).deps
    st.fmt_charge(UInt64(view.dset_count(deps)))
    return _decl_deps(view, deps)


struct _DeclUsesGraphView[co: ImmOrigin, vo: ImmOrigin](GraphView, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var checked: Pointer[DagView, Self.co]
    var raw: Pointer[DagView, Self.vo]

    def __init__(out self, checked: Pointer[DagView, Self.co], raw: Pointer[DagView, Self.vo]):
        self.checked = checked
        self.raw = raw

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    def _decl_edges(self, id: DeclId) raises LibError -> List[UInt32]:
        var row = self.checked[].decl(id)
        if row.kind == DECL_PROVEN:
            var origin = self.checked[].decl_operand(id, Int(row.ops_count) - 1)
            var deps = self.raw[].proof(ProofId(origin)).deps
            return _decl_deps(self.raw[], deps)
        if row.kind == DECL_AXIOM or row.kind == DECL_FACT:
            return List[UInt32]()
        var ops = List[UInt32](capacity=Int(row.ops_count))
        for i in range(Int(row.ops_count)):
            ops.append(self.checked[].decl_operand(id, i))
        var tables = operand_tables(decl_layout(row.kind), ops)
        var out = List[UInt32]()
        for i in range(len(ops)):
            if tables[i] == T_DECL:
                out.append(ops[i])
        return out^

    def child_count(self, node: UInt32) raises LibError -> Int:
        return len(self._decl_edges(DeclId(node)))

    def child(self, node: UInt32, index: Int) raises LibError -> UInt32:
        return self._decl_edges(DeclId(node))[index]


struct _DeclUsesVisitor[co: ImmOrigin, vo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var checked: Pointer[DagView, Self.co]
    var raw: Pointer[DagView, Self.vo]
    var budget: Pointer[Budget, Self.bo]
    var constructor: UInt32
    var found: Bool

    def __init__(
        out self,
        checked: Pointer[DagView, Self.co],
        raw: Pointer[DagView, Self.vo],
        budget: Pointer[Budget, Self.bo],
        constructor: UInt32,
    ):
        self.checked = checked
        self.raw = raw
        self.budget = budget
        self.constructor = constructor
        self.found = False

    def visit(mut self, node: UInt32) raises LibError -> Bool:
        if self.found:
            return False
        self.budget[].charge(1)
        var id = DeclId(node)
        var row = self.checked[].decl(id)
        if row.kind == DECL_INSTANCE and row.target == self.constructor:
            self.found = True
            return False
        if row.kind == DECL_PROVEN:
            var origin = self.checked[].decl_operand(id, Int(row.ops_count) - 1)
            var deps = self.raw[].proof(ProofId(origin)).deps
            try:
                self.budget[].charge(UInt64(self.raw[].dset_count(deps)))
            except e:
                raise LibError(LibErrorKind.LIMIT, String(e))
            return True
        if row.kind == DECL_AXIOM or row.kind == DECL_FACT:
            return False
        self.budget[].charge(UInt64(row.ops_count))
        return True


def _uses_instance(mut st: _DagState, proof: UInt32, constructor: UInt32) raises LibError -> Bool:
    # Proof D-sets already include their premises' dependencies. Named citations and declaration witnesses
    # add a further edge. Follow the checked declaration operands even when a proof predates this session.
    st.budget.charge(1)
    var roots = _step_roots(st, proof)
    var checked = st.ws[][].verified_view()
    var raw = st.ws[][].view()
    var graph = _DeclUsesGraphView(Pointer(to=checked), Pointer(to=raw))
    var visitor = _DeclUsesVisitor(Pointer(to=checked), Pointer(to=raw), Pointer(to=st.budget), constructor)
    var scratch = GraphScratch[UInt8]()
    for root in roots:
        if visitor.found:
            return True
        dag_visit_memoized(graph, root, visitor, scratch, keep_memo=True)
    return visitor.found


def _step_axiom_names(mut st: _DagState, proof: UInt32) raises LibError -> List[String]:
    var view = st.ws[][].view()
    var deps = view.proof(ProofId(proof)).deps
    st.fmt_charge(UInt64(view.dset_count(deps)))
    return _axiom_names(st, _decl_deps(view, deps), view.proof_signature(ProofId(proof)).index)


def _step_admission_names(mut st: _DagState, proof: UInt32) raises LibError -> List[String]:
    var view = st.ws[][].view()
    var deps = view.proof(ProofId(proof)).deps
    st.fmt_charge(UInt64(view.dset_count(deps)))
    return _admission_names(st, _decl_deps(view, deps), view.proof_signature(ProofId(proof)).index)


def _step_details(state: ArcPointer[_DagState], proof: UInt32) raises LibError -> String:
    ref st = state[]
    var view = st.ws[][].view()
    var deps = view.proof(ProofId(proof)).deps
    st.fmt_charge(UInt64(view.dset_count(deps)))
    return _fact_details(state, _decl_deps(view, deps), view.proof_signature(ProofId(proof)).index)


def _step_labels(mut st: _DagState, proof: UInt32) raises LibError -> Tuple[String, String]:
    var view = st.ws[][].view()
    var deps = view.proof(ProofId(proof)).deps
    st.fmt_charge(UInt64(view.dset_count(deps)))
    return _labels(st, _decl_deps(view, deps), NONE, view.proof_signature(ProofId(proof)).index)


def _log2(n: Int) -> Int:
    var k = 0
    var m = n
    while m > 1:
        m >>= 1
        k += 1
    return k


def _base_context_at(mut st: _DagState, theory: UInt32) raises LibError -> UInt32:
    # The empty frame rebased onto an existing theory (for reading/opening earlier-signature declarations).
    if st.engine.w[].view().context(CtxId(0)).theory.index == theory:
        return 0
    var c = st.engine.w[].intern_context(CtxId(0), TheoryId(theory), DSetId(st.engine.no_sorts))
    _settle(st)
    return c.index
