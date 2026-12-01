"""The producer's `_Construction` over `judgment_core.checker.Constructor`.

`_DagConstruction` adapts the checker's construction engine to the
producer's trait. The engine and the producer's sink share the bank's one
writer (`_DagWriterSink(ArcPointer[DagWriter])`), inside one `_Producer`
on one thread. Its choices of V, β, the signature theory and homes, its
reading of names, and what it does not produce are the engine's,
documented on `Constructor`. Every failure is a Store error: `LIBRARY`,
or `LIMIT` when the budget runs out.
"""
from std.collections import Dict
from std.memory import ArcPointer, Pointer

from fp.adt import GraphScratch, GraphVisitor, dag_visit_memoized
from fp.data import Err, Ok
from termbank import BankError, Budget
from termbank.dag import (
    DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_INSTANCE, DECL_PROVEN, DEP_LOCAL, DagView, DagWriter, DeclId,
    HeadId, NodeId, PoolId, ProofId, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM, RULE_AXIOM,
    RULE_DEFINE_CONST, RULE_EQ_ABSTRACT, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM,
    RULE_IMP_INTRO, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_THM, RULE_TRANS, RULE_TRUTH,
)
from ._construction_types import Constructor, Derivations
from ._dag_graph import _SuperclassGraph
from judgment_core import CheckFail, KernelError, DagCheckView, Scratch, ScratchLimits, UNKNOWN
from fp.effects.async_runtime import BlockingPool, IORuntimeConfig, Profile
from ._codec_workers import _codec_width
from ._conclusions import _Conclusion, _ConclusionJob
from ._worker_host import _run_owned_workers
from .errors import StoreError, StoreErrorKind, _context, _construction_error
from ._foundation_match import _Instance, _UNBOUND, _foralls, _match_statement
from ._producer import (
    _Cited, _Construction, _Declared, _HOIST_COREGULARITY, _HOIST_CYCLE, _HOIST_HOLDS, _HOIST_STATEMENT, _HOIST_UNDECLARED,
    _NONE, _NOT_HOISTED, _RESOLVED, _Step,
)


struct _UniversalTargetsVisitor[to: MutOrigin](GraphVisitor):
    comptime Node = UInt32
    comptime Error = CheckFail

    var view: DagCheckView
    var root: UInt32
    var targets: Pointer[List[UInt32], Self.to]

    @always_inline
    def __init__(out self, view: DagCheckView, root: UInt32, ref [Self.to] targets: List[UInt32]):
        self.view = view.copy()
        self.root = root
        self.targets = Pointer(to=targets)

    @always_inline
    def visit(mut self, node: UInt32) raises CheckFail -> Bool:
        if node != self.root and _universal(self.view, node):
            self.targets[].append(node)
        return True


def _article_variable_name(mut w: DagWriter, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
    """An article variable's stored name (D10): a name that begins with `·` (U+00B7), the mark of the engine's and the
    shell's reserved names, is stored with one more `·` in front; the OpenTheory writer removes it. So article names,
    reserved names and escaped article names are three disjoint sets."""
    var bytes = List[UInt8]()
    w.view().append_bytes(PoolId(UInt32(name)), bytes)
    if len(bytes) < 2 or bytes[0] != 0xC2 or bytes[1] != 0xB7:
        return name
    var escaped: List[UInt8] = [0xC2, 0xB7]
    escaped.extend(bytes[:])
    return UInt64(w.intern_bytes(Span(escaped), budget).index)


def _store(e: KernelError) -> StoreError:
    return _construction_error(e)


def _store(e: CheckFail) -> StoreError:
    return _construction_error(KernelError(e))


def _store(e: BankError) -> StoreError:
    return StoreError(e)


def _store(e: StoreError) -> StoreError:
    return e.copy()


def _bank(e: BankError) -> StoreError:
    return StoreError(e)


def _ancestors(v: DagCheckView, c: UInt32) raises CheckFail -> List[UInt32]:
    # c and every class above it by superclass edges and class relations (any in the bank: more edges only make
    # `hoist_relation` decline more often).
    var out: List[UInt32] = [c]
    var i = 0
    var rels = List[UInt32]()
    while i < len(out):
        var x = out[i]
        i += 1
        var nsup = Int(v.decl_operand(x, 1))
        for k in range(nsup):
            var y = v.decl_operand(x, UInt32(2 + k))
            if y not in out:
                out.append(y)
        rels.clear()
        v.sort_declarations(DECL_CLASS_RELATION, x, rels)
        for r in rels:
            var y = v.decl_operand(r, 1)
            if y not in out:
                out.append(y)
    return out^


def _relation_declared(v: DagCheckView, c: UInt32, d: UInt32) raises CheckFail -> Bool:
    # Whether a class relation `c ≤ d` is declared in the bank (termbank's class summary, `relations_from`): one this
    # run derived (`class_parents`), hoisted or took from the article, or one of a base library. A producer's theories
    # form one chain, so every declared one is visible. A second would have the same bytes when its witness is the
    # first's (a witness reuses its statement's provider), and so the same identity.
    var rels = List[UInt32]()
    v.sort_declarations(DECL_CLASS_RELATION, c, rels)
    for r in rels:
        if v.decl_operand(r, 1) == d:
            return True
    return False


def _hoist_reason(v: DagCheckView, p: UInt32, c: UInt32, d: UInt32) raises CheckFail -> UInt64:
    # Why `hoist_relation` declines before asking the engine, or 0: the statement must be exactly
    # ⊢ of_class_c(TYPE[α]) ⟹ of_class_d(TYPE[α]) with α of the empty sort; c ≤ d must not hold yet, d ≤ c must not hold.
    if v.hset_count(v.proof_hyps(p)) != 0:
        return _HOIST_STATEMENT
    var deps = v.proof_deps(p)
    for i in range(Int(v.dset_count(deps))):
        if (v.dset_item(deps, UInt32(i)) >> 32) == DEP_LOCAL:
            return _HOIST_STATEMENT
    var core = v.core()
    var s = v.proof_conclusion(p)
    if v.node_head(s) != core.imp or v.node_arity(s) != 2:
        return _HOIST_STATEMENT
    # Each side is the class predicate at its type argument α applied to TYPE[α]: the same nodes on both sides.
    var a = v.node_child(s, 0)
    var b = v.node_child(s, 1)
    if (v.node_head(a) != v.part_head(c, 1) or v.node_head(b) != v.part_head(d, 1) or v.node_arity(a) != 2
            or v.node_arity(b) != 2 or v.node_child(a, 0) != v.node_child(b, 0)
            or v.node_child(a, 1) != v.node_child(b, 1)):
        return _HOIST_STATEMENT
    var alpha = v.node_child(a, 0)
    var x = v.node_child(a, 1)
    if v.node_head(x) != core.type_ or v.node_arity(x) != 1 or v.node_child(x, 0) != alpha:
        return _HOIST_STATEMENT
    if v.node_head(alpha) != core.tvar or v.node_arity(alpha) != 0:
        return _HOIST_STATEMENT
    if d in _ancestors(v, c):
        return _HOIST_HOLDS
    if c in _ancestors(v, d):
        return _HOIST_CYCLE
    return 0


def _universal(v: DagCheckView, d: UInt32) raises CheckFail -> Bool:
    # A universal class: no superclasses, no parameters, the axiom True (Isabelle's `HOL.type`). Every type has it;
    # Isabelle's arities `κ :: (type, …) type` are implicit and never exported.
    var nsup = Int(v.decl_operand(d, 1))
    var npar = Int(v.decl_operand(d, UInt32(2 + nsup)))
    return nsup == 0 and npar == 0 and v.decl_operand(d, UInt32(3 + nsup + npar)) == v.core().true_


struct _DagConstruction(_Construction):
    """The construction engine, over the writer the sink shares."""

    comptime Prepared = _Conclusion
    var scratch_pool: List[Scratch]
    var conclusion_config: IORuntimeConfig
    var engine: Constructor
    var foundations: Dict[String, UInt64]
    """The source map: a foundation declaration by its source's prover, session, theory and theorem names."""
    var releases: Dict[String, UInt64]
    """Each mapped source's release name."""
    var candidates: List[UInt64]
    """Declarations an unmapped sourced axiom may instantiate, in order."""
    var instance: _Instance
    var params: List[UInt64]
    var constant_aliases: Dict[Int, UInt64]
    """The name map: an article constant name (a POOL row) to the foundation constant's head it denotes."""
    var type_aliases: Dict[Int, UInt64]
    """An article type operator name to the foundation type operator's head."""
    var definitions: Dict[Int, UInt64]
    """A constant's head to the foundation `Proven` stating its definition, for `definitionThm`."""
    var name_definitions: Dict[Int, Tuple[UInt64, UInt64]]
    """An article name whose `defineConst` the foundation states: the constant's head and its equation's declaration."""
    var forall_definition: UInt64
    """The declaration stating `∀[α] = λP. P = (λx. True)`, which specializes a sourced axiom's binders; `_UNBOUND` when none."""
    var epoch: UInt64
    """Instances and class relations declared through this engine (`sort_epoch`)."""
    var hoisted: Dict[Int, Bool]
    """The class relations `hoist_relation` declared in this run, by `c << 32 | d`: the article's own `classRelation`
    for one of them later reuses it."""

    def __init__(out self, writer: ArcPointer[DagWriter], limits: ScratchLimits, mut budget: Budget, workers: Int = 0) raises StoreError:
        """Start over a bank whose core prefix is committed.

        Args:
            writer: The writer the sink shares.
            limits: The engine's scratch limits.
            budget: Charged.
            workers: Inference workers; zero selects available logical cores.

        Raises:
            StoreError: When the core is not recorded or the bank refuses.
        """
        try:
            self.engine = Constructor(writer, limits, budget)
        except e:
            raise _store(e)
        self.scratch_pool = List[Scratch]()
        self.conclusion_config = IORuntimeConfig()
        self.conclusion_config.profile = Profile.current_thread()
        self.conclusion_config.max_blocking_threads = _codec_width(workers)
        self.conclusion_config.report_unhandled_fiber_errors = False
        self.foundations = Dict[String, UInt64]()
        self.releases = Dict[String, UInt64]()
        self.candidates = List[UInt64]()
        self.instance = _Instance()
        self.params = List[UInt64]()
        self.constant_aliases = Dict[Int, UInt64]()
        self.type_aliases = Dict[Int, UInt64]()
        self.definitions = Dict[Int, UInt64]()
        self.name_definitions = Dict[Int, Tuple[UInt64, UInt64]]()
        self.forall_definition = _UNBOUND
        self.epoch = 0
        self.hoisted = Dict[Int, Bool]()

    @staticmethod
    def _source_key(source: Span[UInt64, _]) -> String:
        # Names are POOL rows, deduplicated by bytes: equal names are equal rows. The release is checked apart.
        return String(source[0], ":", source[2], ":", source[3], ":", source[4])

    def map_source(mut self, source: Span[UInt64, _], declaration: UInt64):
        """Map a source (prover, release, session, theory, theorem: POOL rows) to the foundation declaration deriving it."""
        var key = Self._source_key(source)
        self.foundations[key] = declaration
        self.releases[key] = source[1]

    def alias_constant(mut self, name: UInt64, head: UInt64):
        """Let an article constant name denote a foundation constant."""
        self.constant_aliases[Int(name)] = head

    def alias_type_operator(mut self, name: UInt64, head: UInt64):
        """Let an article type operator name denote a foundation type operator."""
        self.type_aliases[Int(name)] = head

    def define_by(mut self, constant: UInt64, declaration: UInt64):
        """Let `definitionThm` of a constant cite the foundation `Proven` stating its definition."""
        self.definitions[Int(constant)] = declaration

    def defining(mut self, constant: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        var found = self.definitions.get(Int(constant))
        if not found:
            return False
        out.clear()
        return self.cite(found.value(), out.rule, out.operands)

    def set_forall_definition(mut self, declaration: UInt64):
        """The declaration (an axiom or a `Proven`, with one type parameter) stating ∀'s defining equation."""
        self.forall_definition = declaration

    def node_children(mut self, node: UInt64, mut out: List[UInt64]) raises StoreError:
        out.clear()
        try:
            var view = self.engine.w[].view()
            var n = NodeId(UInt32(node))
            for i in range(Int(view.node(n).arity)):
                out.append(UInt64(view.child(n, i).index))
        except e:
            raise _bank(e)

    def proof_local(mut self, proof: UInt64) raises StoreError -> UInt64:
        var found = UInt64.MAX
        var count = 0
        try:
            var view = self.engine.w[].view()
            var row = view.proof(ProofId(UInt32(proof)))
            for i in range(view.dset_count(row.deps)):
                var item = view.dset_item(row.deps, i)
                if (item >> 32) == DEP_LOCAL:
                    found = item & 0xFFFFFFFF
                    count += 1
        except e:
            raise _bank(e)
        if count != 1:
            raise StoreError(StoreErrorKind.LIBRARY, "a type definition's fact without exactly one free local")
        return found

    def map_definition(mut self, name: UInt64, head: UInt64, declaration: UInt64):
        """Let an article's `defineConst` of `name` denote the foundation constant `head`, defined by the `Proven`
        `declaration` stating `head = body`."""
        self.name_definitions[Int(name)] = (head, declaration)
        self.constant_aliases[Int(name)] = head

    def mapped_definition(mut self, name: UInt64, term: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> UInt64:
        var found = self.name_definitions.get(Int(name))
        if not found:
            return _UNBOUND
        var head = found.value()[0]
        var declaration = found.value()[1]
        out.clear()
        if not self.cite(declaration, out.rule, out.operands):
            raise StoreError(StoreErrorKind.LIBRARY, "a mapped definition is not an axiom or a Proven")
        self._load_params(declaration)
        var statement = self.conclusion(out.rule, out.operands, budget).conclusion
        var matched: Bool
        try:
            var view = self.engine.w[].view()
            var rhs = UInt64(view.child(NodeId(UInt32(statement)), 2).index)
            matched = _match_statement(view, self.params, rhs, 0, term, self.instance, budget)
        except e:
            raise _bank(e)
        if not matched:
            raise StoreError(StoreErrorKind.FORMAT, "an article definition of a mapped constant differs from the foundation's")
        for i in range(len(self.params)):
            var t = self.instance.types[i]
            if t == _UNBOUND:
                raise StoreError(StoreErrorKind.FORMAT, "an article definition of a mapped constant leaves a type free")
            if t != self.params[i]:
                out.types.append(self.params[i])
                out.types.append(t)
        return head

    def _load_params(mut self, declaration: UInt64) raises StoreError:
        try:
            var view = self.engine.w[].view()
            var d = DeclId(UInt32(declaration))
            self.params.clear()
            for i in range(Int(view.decl(d).params)):
                self.params.append(UInt64(view.decl_param(d, i).index))
        except e:
            raise _bank(e)

    def cite(mut self, declaration: UInt64, mut rule: UInt8, mut operands: List[UInt64]) raises StoreError -> Bool:
        """The row citing an axiom (`axiom [d, 0]`) or a `Proven` (`thm [proof, d]`) at its own type parameters, appended
        to `operands`; false for another declaration."""
        try:
            var view = self.engine.w[].view()
            var d = DeclId(UInt32(declaration))
            var row = view.decl(d)
            if row.kind == DECL_PROVEN:
                rule = RULE_THM
                operands.append(UInt64(view.decl_operand(d, Int(row.ops_count) - 1)))
                operands.append(declaration)
                return True
            if row.kind == DECL_AXIOM:
                rule = RULE_AXIOM
                operands.append(declaration)
                operands.append(0)
                return True
            return False
        except e:
            raise _bank(e)

    def add_candidate(mut self, declaration: UInt64):
        """Let an unmapped sourced axiom instantiate a declaration (an axiom or a `Proven`)."""
        self.candidates.append(declaration)

    def sourced(mut self, source: Span[UInt64, _], conclusion: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        if len(source) == 0:
            # No `source` command: an axiom the article's source names (the CLI's) instantiates a candidate,
            # unless a provider states it exactly (Rule L1 resolves it then).
            try:
                if self.engine.statement_provided(Span(List[UInt64]()), conclusion, budget):
                    return False
            except e:
                raise _store(e)
            for i in range(len(self.candidates)):
                if self._instantiate(self.candidates[i], conclusion, out, budget):
                    return True
            return False
        var key = Self._source_key(source)
        var found = self.foundations.get(key)
        if found:
            if self.releases.get(key).value() != source[1]:
                raise StoreError(StoreErrorKind.VERSION, "a sourced axiom's release differs from its foundation map's")
            if self._instantiate(found.value(), conclusion, out, budget):
                return True
            raise StoreError(StoreErrorKind.FORMAT, "a mapped foundation does not derive its sourced axiom")
        for i in range(len(self.candidates)):
            if self._instantiate(self.candidates[i], conclusion, out, budget):
                return True
        return False

    def _instantiate(mut self, declaration: UInt64, target: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        # Propose `target` as an instance of the declaration's statement, with the fewest binders stripped.
        out.clear()
        if not self.cite(declaration, out.rule, out.operands):
            return False
        self._load_params(declaration)
        var statement = self.conclusion(out.rule, out.operands, budget).conclusion
        var matched = False
        try:
            var view = self.engine.w[].view()
            var n = _foralls(view, statement, budget)
            for binders in range(n + 1):
                if not _match_statement(view, self.params, statement, binders, target, self.instance, budget):
                    continue
                for i in range(len(self.params)):
                    var t = self.instance.types[i]
                    if t == _UNBOUND:
                        return False
                    if t != self.params[i]:
                        out.types.append(self.params[i])
                        out.types.append(t)
                out.terms.extend(self.instance.terms[:])
                matched = True
                break
        except e:
            raise _bank(e)
        if not matched or len(out.terms) == 0:
            return matched
        # Binders are specialized through ∀'s defining equation at each binder's type.
        if self.forall_definition == _UNBOUND:
            raise StoreError(StoreErrorKind.LIBRARY, "a sourced axiom's binders need the foundation's definition of ∀")
        if not self.cite(self.forall_definition, out.spec_rule, out.spec_operands):
            raise StoreError(StoreErrorKind.LIBRARY, "the definition of ∀ is not an axiom or a Proven")
        try:
            out.spec_param = UInt64(self.engine.w[].view().decl_param(DeclId(UInt32(self.forall_definition)), 0).index)
        except e:
            raise _bank(e)
        return True

    def type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var alias = self.type_aliases.get(Int(name))
        if alias:
            return alias.value()
        try:
            return self.engine.type_operator(name, budget)
        except e:
            raise _store(e)

    def type_variable(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.type_variable(name, budget)
        except e:
            raise _store(e)

    def type_application(mut self, operator: UInt64, arguments: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.type_application(operator, arguments, budget)
        except e:
            raise _store(e)

    def constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var alias = self.constant_aliases.get(Int(name))
        if alias:
            return alias.value()
        try:
            return self.engine.constant(name, budget)
        except e:
            raise _store(e)

    def variable(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.variable(_article_variable_name(self.engine.w[], name, budget), type, budget)
        except e:
            raise _store(e)

    def variable_term(mut self, local: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.variable_term(local, budget)
        except e:
            raise _store(e)

    def constant_term(mut self, constant: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.constant_term(constant, type, budget)
        except e:
            raise _store(e)

    def application(mut self, function: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.application(function, argument, budget)
        except e:
            raise _store(e)

    def abstraction(mut self, local: UInt64, body: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.abstraction(local, body, budget)
        except e:
            raise _store(e)

    def app_argument(mut self, first: UInt64, second: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.app_argument(first, second, budget)
        except e:
            raise _store(e)

    @no_inline
    def prepare_conclusions(mut self, rules: List[UInt8], mut operands: List[List[UInt64]],
                            mut budget: Budget) raises StoreError -> List[_Conclusion]:
        var jobs = List[_ConclusionJob]()
        var failed = False
        for i in range(len(rules)):
            if failed:
                jobs.append(_ConclusionJob(_Conclusion(Err(StoreError(StoreErrorKind.LIBRARY, "earlier preparation failed")), 0, 0)))
                continue
            var allowance = Budget(budget.remaining)
            try:
                if rules[i] == RULE_APP_THM:
                    var x = self.engine.app_argument(operands[i][0], operands[i][1], allowance)
                    operands[i].append(UInt64(0) if x == _NONE else UInt64(1))
                    if x != _NONE:
                        operands[i].append(x)
                if rules[i] == RULE_SUBST:
                    self.engine.subst_operands(operands[i], allowance)
                var scratch = self.scratch_pool.pop() if len(self.scratch_pool) else Scratch(self.engine.s.limits)
                var work = self.engine.prepare_conclusion(rules[i], operands[i], scratch^, allowance)
                jobs.append(_ConclusionJob(_Conclusion(Ok(work^), budget.remaining - allowance.remaining, 0)))
            except e:
                jobs.append(_ConclusionJob(_Conclusion(Err(_store(e)), budget.remaining - allowance.remaining, 0)))
                failed = True
        if self.conclusion_config.max_blocking_threads == 1 or len(jobs) == 1:
            var out = List[_Conclusion]()
            jobs.reverse()
            while len(jobs):
                out.append(jobs.pop().call_once())
            return out^
        if not self.conclusion_config.blocking_pool:
            try:
                self.conclusion_config.blocking_pool = BlockingPool(max_workers=self.conclusion_config.max_blocking_threads,
                    idle_timeout=self.conclusion_config.blocking_idle_timeout)
            except e:
                raise StoreError(StoreErrorKind.IO, String("inference workers: ", e))
        var results = _run_owned_workers[_ConclusionJob, _Conclusion](jobs^, self.conclusion_config)
        if not results:
            raise StoreError(StoreErrorKind.IO, "inference computation ended without results")
        return results.take()

    @no_inline
    def finish_conclusion(mut self, var prepared: _Conclusion, mut budget: Budget) raises StoreError -> _Step:
        var prep = prepared.preparation_cost
        var comp = prepared.compute_cost
        var outcome = prepared^.into_outcome()
        try:
            budget.charge(prep)
            if comp > 0:
                budget.charge(comp)
        except e:
            raise _store(e)
        var work = outcome^.raise_on_err()
        try:
            var f = self.engine.integrate_conclusion(work, budget)
            self.scratch_pool.append(work^.take_scratch())
            return _Step(UInt64(f.conclusion), UInt64(f.hyps), UInt64(f.deps), UInt64(f.context), UInt64(f.signature), UInt64(f.home))
        except e:
            raise _store(e)

    def conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget) raises StoreError -> _Step:
        try:
            var f = self.engine.conclusion(rule, operands, budget)
            return _Step(UInt64(f.conclusion), UInt64(f.hyps), UInt64(f.deps), UInt64(f.context), UInt64(f.signature),
                         UInt64(f.home))
        except e:
            raise _store(e)

    def subst_operands(mut self, mut operands: List[UInt64], mut budget: Budget) raises StoreError:
        try:
            self.engine.subst_operands(operands, budget)
        except e:
            raise _store(e)

    def overloaded_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.overloaded_constant(name, type, budget)
        except e:
            raise _store(e)

    def class_parents(mut self, predicate: UInt64, mut budget: Budget) raises StoreError -> Int:
        """Derive and declare `c ≤ c'` for each conjunct `of_class_c'(TYPE[α])` of a new class's axiom (K2.8, Y-10a).

        An exported class may state a parent in its axiom rather than in its
        superclass list (Isabelle's `class banach = real_normed_vector +
        complete_space` arrives as the superclass `complete_space` and the
        axiom `of_class_real_normed_vector(TYPE[α])`). The class order reads
        only declared edges, so each such conjunct becomes a class relation
        whose witness is proved from the class's equation (Definition Y-8):
        assume `of_class_c(TYPE[α])`, rewrite it to the body, take the
        conjunct, discharge. The witness is a `Proven` named
        `judgment.class_relation.<c>.<c'>`, derived, not an article command.

        Skipped: `c` itself, a declared superclass (already an edge), and a
        universal class, one with no superclasses, no parameters and the axiom
        `True` (Isabelle's `HOL.type`): every type has it, but the kernel has no
        implicit arities `κ :: (type, …) type`, so an edge to it would make
        every two instances of a constructor share a target that no declared
        arity witnesses (Lemma Y-4c). The edge carries no information, and a
        relation is only ever declared, never required (Definition Y-10a):
        leaving one out only weakens the class order, and the checker is
        unchanged. A class without a candidate commits nothing.

        Args:
            predicate: The class's predicate head, as `define_class` returns it.
            budget: Charged.

        Returns:
            The relations declared.

        Raises:
            StoreError: What the engine or the view raises.
        """
        # The candidates, from the class's own axiom (`S*D;*D;R`), before anything is committed.
        var c: UInt32
        var declared = List[UInt32]()
        var candidates = List[UInt32]()
        var and_head: UInt32
        try:
            var v = DagCheckView(self.engine.w[].view())
            c = v.head_decl(UInt32(predicate))
            var nsup = Int(v.decl_operand(c, 1))
            for i in range(nsup):
                declared.append(v.decl_operand(c, UInt32(2 + i)))
            var npar = Int(v.decl_operand(c, UInt32(2 + nsup)))
            var axiom = v.decl_operand(c, UInt32(3 + nsup + npar))
            var core = v.core()
            and_head = core.and_
            var work: List[UInt32] = [axiom]
            while len(work) > 0:
                var node = work.pop()
                var head = v.node_head(node)
                if head == and_head and v.node_arity(node) == 2:
                    work.append(v.node_child(node, 1))
                    work.append(v.node_child(node, 0))
                    continue
                var d = v.head_decl(head)
                if d == 0xFFFF_FFFF or v.decl_kind(d) != DECL_CLASS or v.head_part(head) != 1:
                    continue
                if d == c or d in declared or d in candidates:
                    continue
                # Universal: no superclasses, no parameters, axiom True. A syntactic class (Isabelle's `plus`) has
                # parameters and explicit instances, and keeps its edges.
                if _universal(v, d):
                    continue
                candidates.append(d)
        except e:
            raise _context(e, String("construction: "))
        if len(candidates) == 0:
            return 0
        var eq_row: UInt32
        try:
            _ = self.engine.definition_theorem(predicate, budget)
            eq_row = self.engine.nd_row(RULE_DEFINE_CONST, [UInt64(c), 1], budget)
        except e:
            raise _store(e)
        # ⊢ Eq(of_class_c, λ_:itself(α). B): the predicate at α, itself(α) and the body B.
        var parts = List[UInt64]()
        var conclusion: UInt32
        try:
            conclusion = DagCheckView(self.engine.w[].view()).proof_conclusion(eq_row)
        except e:
            raise _context(e, String("construction: "))
        self.node_children(UInt64(conclusion), parts)
        var lhs = parts[1]
        self.node_children(parts[2], parts)
        var itself = parts[0]
        var body = parts[1]
        # {of_class_c(TYPE[α])} ⊢ B.
        var type_alpha: UInt64
        var frame: UInt32
        var proof: UInt32
        try:
            type_alpha = self.engine.constant_term(UInt64(self.engine.core.type_), itself, budget)
            var h = self.engine.application(lhs, type_alpha, budget)
            # ⊢ of_class_c(TYPE[α]) = B: the equation applied to ⊢ TYPE[α] = TYPE[α] (appThm, with β).
            var refl = self.engine.nd_row(RULE_REFL, [type_alpha], budget)
            var equation = self.engine.nd_row(RULE_APP_THM, [UInt64(eq_row), UInt64(refl), 0], budget)
            frame = self.engine.nd_assume(self.engine.top, h, budget)
            var hypothesis = self.engine.nd_row(RULE_HYPOTHESIS, [UInt64(frame), UInt64(frame)], budget)
            # B in the frame, by (Subst) with the identity λp:Prop. p (a sequent rule reads no hypothesis, LC-21(2)).
            var p_name = self.engine.w[].intern_bytes("·judgment.p".as_bytes(), budget).index
            var p = self.engine.variable(UInt64(p_name), UInt64(self.engine.core.prop), budget)
            var identity = self.engine.abstraction(p, self.engine.variable_term(p, budget), budget)
            # Lemmas made now: a cache across declarations would hold rows whose frames the chain has left.
            var derivations = Derivations()
            proof = derivations.eq_subst(self.engine, identity, equation, hypothesis, budget)
        except e:
            raise _store(e)
        # The candidates' conjuncts in B, each with its proof in the frame; and-elimination only along their paths.
        var found = List[UInt32]()
        var proofs = List[UInt32]()
        var work_nodes: List[UInt64] = [body]
        var work_proofs: List[UInt32] = [proof]
        while len(work_nodes) > 0:
            var node = work_nodes.pop()
            var p = work_proofs.pop()
            var head: UInt32
            var parent = UInt32.MAX
            var holds = False
            try:
                var v = DagCheckView(self.engine.w[].view())
                head = v.node_head(UInt32(node))
                if head != and_head:
                    var d = v.head_decl(head)
                    if d != 0xFFFF_FFFF and d in candidates and v.head_part(head) == 1:
                        parent = d
                else:
                    # Descend only into a conjunction that contains a candidate's predicate.
                    holds = self._mentions(v, UInt32(node), candidates)
            except e:
                raise _context(e, String("construction: "))
            self.node_children(node, parts)
            if head == and_head and len(parts) == 2:
                if not holds:
                    continue
                var left: UInt32
                var right: UInt32
                try:
                    left = self.engine.nd_row(RULE_AND_LEFT, [UInt64(p)], budget)
                    right = self.engine.nd_row(RULE_AND_RIGHT, [UInt64(p)], budget)
                except e:
                    raise _store(e)
                work_nodes.append(parts[1])
                work_proofs.append(right)
                work_nodes.append(parts[0])
                work_proofs.append(left)
            elif (parent != UInt32.MAX and len(parts) > 0 and parts[len(parts) - 1] == type_alpha
                  and parent not in found):
                found.append(parent)
                proofs.append(p)
        for i in range(len(found)):
            # A relation already declared stands (`_relation_declared`).
            var declared: Bool
            try:
                declared = _relation_declared(DagCheckView(self.engine.w[].view()), c, found[i])
            except e:
                raise _context(e, String("construction: "))
            if declared:
                continue
            try:
                var imp = self.engine.nd_row(RULE_IMP_INTRO, [UInt64(frame), UInt64(proofs[i])], budget)
                var statement = UInt64(DagCheckView(self.engine.w[].view()).proof_conclusion(imp))
                var name = self._relation_name(c, found[i], budget)
                # The witness as `witness_declaration` makes it, named as derived.
                _ = statement
                var witness = self.engine.named_witness(UInt64(imp), budget, name=name)
                _ = self.engine.class_relation(UInt64(c), UInt64(found[i]), UInt64(witness.index), budget)
                self.epoch += 1
            except e:
                raise _store(e)
        return len(found)

    def guarded_predicate(mut self) -> UInt64:
        var p = self.engine.unguarded_predicate
        return UInt64.MAX if p == UInt32.MAX else UInt64(p)

    def unguarded(mut self, proof: UInt64, predicate: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """Restate a guarded type definition's version-6 theorem at its predicate before the guard (K2.6, sequents.md).

        Called only when the engine reports the guard (`guarded_predicate`),
        so an unguarded declaration adds no row. When a listed parameter does
        not occur in `N(P)`, the engine declares
        the type with the guarded predicate `P' = λc. P c ∧ G`, `G = ∀x₁:A₁.
        … ∀x_k:A_k. True` over the erased parameters;
        the theorem `proof` then concludes `L = (λr. P r ∧ G)`. The article's
        proof expects `L = (λr. P r)`. For a fresh `x`: `⊢ G` by truth and
        ∀-introduction, `P x ∧ G ⇒ P x` by ∧-elimination, `P x ⇒ P x ∧ G` by
        ∧-introduction, the core's `propext` gives `P x ∧ G = P x`, the
        ξ-rule abstracts it, and `trans` rewrites the theorem. Every row is
        checked; no profile axiom is used.

        Args:
            proof: A committed row concluding `L = (λr. B)`.
            predicate: `P`, the engine's predicate before the guard (`guarded_predicate`).
            budget: Charged.

        Returns:
            The rewritten row.

        Raises:
            StoreError: When `B[x]` is not `P x ∧ G` with `G` built of ∀ over `True`; what the engine raises.
        """
        var parts = List[UInt64]()
        var conclusion: UInt32
        var and_head: UInt32
        var true_node: UInt32
        try:
            var v = DagCheckView(self.engine.w[].view())
            conclusion = v.proof_conclusion(UInt32(proof))
            and_head = v.core().and_
            true_node = v.core().true_
        except e:
            raise _context(e, String("construction: "))
        self.node_children(UInt64(conclusion), parts)
        var rhs = parts[2]
        self.node_children(parts[0], parts)
        var sigma = parts[0]
        # B[x] and P x at a fresh local x.
        var x: UInt32
        var frame: UInt32
        var guarded: UInt64
        var plain: UInt64
        var name: UInt32
        try:
            name = self.engine.w[].intern_bytes("·judgment.r".as_bytes(), budget).index
        except e:
            raise _bank(e)
        try:
            var lf = self.engine.nd_fix(self.engine.top, UInt64(name), sigma, budget)
            x = lf[0]
            frame = lf[1]
            var xt = self.engine.variable_term(UInt64(x), budget)
            guarded = self.engine.application(rhs, xt, budget)
            plain = self.engine.application(predicate, xt, budget)
        except e:
            raise _store(e)
        self.node_children(guarded, parts)
        var head: UInt32
        try:
            head = DagCheckView(self.engine.w[].view()).node_head(UInt32(guarded))
        except e:
            raise _context(e, String("construction: "))
        if head != and_head or len(parts) != 2 or parts[0] != plain:
            raise StoreError(StoreErrorKind.LIBRARY, "a type definition's predicate is neither the article's nor its guard")
        var g = parts[1]
        try:
            var g_proof = self._true_foralls(frame, g, true_node, budget)
            # P x ∧ G ⇒ P x.
            var h1 = self.engine.nd_assume(frame, guarded, budget)
            var left = self.engine.nd_row(RULE_AND_LEFT, [UInt64(self.engine.nd_row(RULE_HYPOTHESIS, [UInt64(h1), UInt64(h1)], budget))], budget)
            var forward = self.engine.nd_row(RULE_IMP_INTRO, [UInt64(h1), UInt64(left)], budget)
            # P x ⇒ P x ∧ G.
            var h2 = self.engine.nd_assume(frame, plain, budget)
            var hyp2 = self.engine.nd_row(RULE_HYPOTHESIS, [UInt64(h2), UInt64(h2)], budget)
            var both = self.engine.nd_row(RULE_AND_INTRO, [UInt64(hyp2), UInt64(self._at(h2, g_proof, budget))], budget)
            var backward = self.engine.nd_row(RULE_IMP_INTRO, [UInt64(h2), UInt64(both)], budget)
            # The core's propext at (P x ∧ G, P x).
            var propext = self.engine.core_axiom("core.propext", budget).index
            var rule = self.engine.nd_row(RULE_AXIOM, [UInt64(propext), 0], budget)
            rule = self.engine.nd_row(RULE_FORALL_ELIM, [UInt64(rule), guarded], budget)
            rule = self.engine.nd_row(RULE_FORALL_ELIM, [UInt64(rule), plain], budget)
            rule = self.engine.nd_row(RULE_IMP_ELIM, [UInt64(rule), UInt64(forward)], budget)
            var equation = self.engine.nd_row(RULE_IMP_ELIM, [UInt64(rule), UInt64(backward)], budget)
            # ⊢ (λr. P r ∧ G) = (λr. P r), then ⊢ L = (λr. P r).
            var abstracted = self.engine.nd_row(RULE_EQ_ABSTRACT, [UInt64(x), UInt64(self._at(frame, equation, budget))], budget)
            return UInt64(self.engine.nd_row(RULE_TRANS, [proof, UInt64(abstracted)], budget))
        except e:
            raise _store(e)

    def _true_foralls(mut self, frame: UInt32, g: UInt64, true_node: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # ⊢ g in `frame`, for g = True or ∀[τ](λy. g'), by truth and ∀-introduction over a fresh local per binder.
        var cur_frame = frame
        var cur = g
        var fixed = List[Tuple[UInt32, UInt32]]()
        var name_id: Optional[UInt32] = None
        while cur != UInt64(true_node):
            var parts = List[UInt64]()
            self.node_children(cur, parts)
            var v = DagCheckView(self.engine.w[].view())
            if len(parts) != 2 or v.node_head(UInt32(cur)) != v.core().forall_ or v.node_head(UInt32(parts[1])) != v.core().lam:
                raise StoreError(StoreErrorKind.LIBRARY, "an erased-parameter guard that is not ∀ over True")
            if not name_id:
                name_id = self.engine.w[].intern_bytes("·judgment.y".as_bytes(), budget).index
            var lf = self.engine.nd_fix(cur_frame, UInt64(name_id.value()), parts[0], budget)
            fixed.append((lf[0], lf[1]))
            cur = self.engine.application(parts[1], self.engine.variable_term(UInt64(lf[0]), budget), budget)
            cur_frame = lf[1]
        var inner = self.engine.nd_row(RULE_TRUTH, [UInt64(cur_frame)], budget)
        while len(fixed) > 0:
            var lf = fixed.pop()
            inner = self.engine.nd_row(RULE_FORALL_INTRO, [UInt64(lf[0]), UInt64(self._at(lf[1], inner, budget))], budget)
        return inner

    def _at(mut self, frame: UInt32, p: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # p at the entry frame `frame`: itself when its site's entry frame is `frame`, else and_left(and_intro(p,
        # truth(frame))), as the foundation's proofs place a step (`_Nd.at`).
        var v = DagCheckView(self.engine.w[].view())
        var f = v.proof_context(p)
        while f != 0 and v.ctx_entry_kind(f) == 0:
            f = v.ctx_parent(f)
        if f == frame:
            return p
        var truth = self.engine.nd_row(RULE_TRUTH, [UInt64(frame)], budget)
        var both = self.engine.nd_row(RULE_AND_INTRO, [UInt64(p), UInt64(truth)], budget)
        return self.engine.nd_row(RULE_AND_LEFT, [UInt64(both)], budget)

    def _mentions(self, v: DagCheckView, node: UInt32, classes: List[UInt32]) raises CheckFail -> Bool:
        # Whether a candidate class's predicate heads a node in the conjunction tree below `node`.
        var work: List[UInt32] = [node]
        while len(work) > 0:
            var n = work.pop()
            var head = v.node_head(n)
            if head == v.core().and_ and v.node_arity(n) == 2:
                work.append(v.node_child(n, 0))
                work.append(v.node_child(n, 1))
                continue
            var d = v.head_decl(head)
            if d != 0xFFFF_FFFF and d in classes:
                return True
        return False

    def _relation_name(mut self, c: UInt32, d: UInt32, mut budget: Budget) raises StoreError -> UInt64:
        # `judgment.class_relation.<c>.<d>`, from the classes' names (operand 0 of each).
        var v = self.engine.w[].view()
        var out = List[UInt8]()
        for b in "judgment.class_relation.".as_bytes():
            out.append(b)
        for x in [c, d]:
            var name = PoolId(v.decl_operand(DeclId(x), 0))
            for i in range(v.pool_length(name)):
                out.append(v.pool_byte(name, i))
            if x == c:
                out.append(46)
        return UInt64(self.engine.w[].intern_bytes(Span(out), budget).index)

    def definition_theorem(mut self, constant: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            var t = self.engine.definition_theorem(constant, budget)
            return _Declared(UInt64(t[0].index), UInt64(t[1]))
        except e:
            raise _store(e)

    def declare_class(mut self, name: UInt64, superclasses: Span[UInt64, _], parameters: Span[UInt64, _], axiom: UInt64,
                      mut budget: Budget) raises StoreError -> _Declared:
        try:
            return _Declared(UInt64(self.engine.declare_class(name, superclasses, parameters, axiom, budget).index), 0)
        except e:
            raise _store(e)

    def define_instance(mut self, constant: UInt64, types: Span[UInt64, _], term: UInt64,
                        mut budget: Budget) raises StoreError -> _Declared:
        try:
            var d = self.engine.define_instance(constant, types, term, budget)
            return _Declared(UInt64(d[0].index), UInt64(d[1]))
        except e:
            raise _store(e)

    def define_class(mut self, name: UInt64, superclasses: Span[UInt64, _], parameters: Span[UInt64, _], axiom: UInt64,
                     mut budget: Budget) raises StoreError -> UInt64:
        # A superclass name `n` is the class whose predicate `class.n` the name map holds.
        var classes = List[UInt64]()
        for n in superclasses:
            var predicate = self.engine_constant(self._prefixed("class.", n, budget), budget)
            try:
                classes.append(UInt64(self.engine.w[].view().head(HeadId(UInt32(predicate))).decl))
            except e:
                raise _bank(e)
        try:
            _ = self.engine.declare_class(name, Span(classes), parameters, axiom, budget)
        except e:
            raise _store(e)
        return self.engine_constant(self._prefixed("class.", name, budget), budget)

    def _class_named(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        # The class whose predicate `class.<name>` the name map holds.
        var predicate = self.engine_constant(self._prefixed("class.", name, budget), budget)
        if predicate & UNKNOWN != 0:
            raise StoreError(StoreErrorKind.LIBRARY, "a class name that names no class")
        var d: DeclId
        var kind: UInt8
        try:
            d = DeclId(self.engine.w[].view().head(HeadId(UInt32(predicate))).decl)
            kind = self.engine.w[].view().decl_kind(d)
        except e:
            raise _bank(e)
        if kind != DECL_CLASS:
            raise StoreError(StoreErrorKind.LIBRARY, "a class name that names no class")
        return UInt64(d.index)

    def sorted_type_variable(mut self, name: UInt64, classes: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        var resolved = List[UInt64]()
        for n in classes:
            resolved.append(self._class_named(n, budget))
        try:
            return self.engine.sorted_type_variable(name, Span(resolved), budget)
        except e:
            raise _store(e)

    def declare_instance(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64, proof: UInt64,
                 mut budget: Budget) raises StoreError:
        var c = self._class_named(class_, budget)
        var nodes = List[UInt64]()
        var classes = List[UInt64]()
        var i = 0
        while i < len(sorts):
            var n = Int(sorts[i])
            classes.clear()
            for k in range(n):
                classes.append(self._class_named(sorts[i + 1 + k], budget))
            i += 1 + n
            try:
                nodes.append(self.engine.sort_node(Span(classes), budget))
            except e:
                raise _store(e)
        # A type operator first named before the witness declared it is resolved again.
        var head = operator
        if head & UNKNOWN != 0:
            try:
                head = self.engine.type_operator(head & ~UNKNOWN, budget)
            except e:
                raise _store(e)
            if head & UNKNOWN != 0:
                raise StoreError(StoreErrorKind.LIBRARY, "instance of an undeclared type operator")
        # Isabelle's implicit arity in each universal class above c, before κ's first instance that reaches it; the
        # article's own arity in a universal class reuses a visible derived one, which is weaker.
        if self._derived_arity_visible(head, c, budget):
            return
        self._universal_arities(head, len(nodes), c, budget)
        try:
            var witness = self.engine.witness_declaration(proof, budget)
            _ = self.engine.declare_instance(head, Span(nodes), c, UInt64(witness.index), budget)
            self.epoch += 1
        except e:
            raise _store(e)

    def _universal_arities(mut self, head: UInt64, k: Int, c: UInt64, mut budget: Budget) raises StoreError:
        """Declare `κ :: (∅, …, ∅) U` for each universal class `U` that `c` reaches by its superclasses (K2.8, Y-10).

        Every type has a universal class (no superclasses, no parameters,
        the axiom `True`, Isabelle's `HOL.type`), but Isabelle's arities
        `κ :: (type, …) type` are implicit and never exported. Without one,
        two instances of `κ` in incomparable classes below `U` share the
        target `U` with no declared arity weaker than both, and the theory
        pass refuses the second (Lemma Y-4c; the Isabelle article's
        `vec :: (finite, finite) finite` after `vec :: (countable, finite)
        countable`). The arity is declared once per `(κ, U)`, before `κ`'s
        first instance that reaches `U`, so no earlier instance of `κ` shares
        a target with it; "declared" is read from the bank (an instance of `κ`
        in `U` visible in the current theory), never from producer memory. An
        article's own arity in `U` after one with empty sorts reuses it: the
        empty sorts are weaker, and one arity per `(κ, U)` holds.

        The witness `⊢ of_class_U(TYPE[κ(α₁, …, α_k)])`, the `αᵢ` distinct
        and of the empty sort, is proved from `U`'s equation (Definition
        Y-8): instantiate `α` to `κ(ᾱ)`, apply it to `TYPE[κ(ᾱ)]`, turn it
        round and rewrite `⊢ True`. It is a `Proven` named
        `judgment.class_arity.<κ>.<U>`, derived, not an article command. An
        instance in a class that reaches no universal class, or in a
        universal class itself (the article's own arity), adds nothing. The
        closure follows superclasses only: a universal class reached only by
        a class relation gets no arity (Isabelle lists `type` as a
        superclass).

        If producer chains ever merge, derive the arity in the common
        ancestor, where `κ` is declared: `check_merge` keeps one arity per
        `(κ, c)` across a join, so two branches that each derive `(κ, U)` are
        refused.

        Args:
            head: κ's head.
            k: κ's arity.
            c: The instance's class.
            budget: Charged.

        Raises:
            StoreError: What the engine or the view raises.
        """
        for u in self._universal_targets(head, c, budget):
            self._universal_arity(head, k, u, budget)

    def _universal_targets(mut self, head: UInt64, c: UInt64, mut budget: Budget) raises StoreError -> List[UInt32]:
        # The universal classes above c by its superclasses, c excluded, with no visible arity of κ: those
        # `_universal_arities` declares κ :: (∅, …, ∅) U in.
        var targets = List[UInt32]()
        try:
            var v = DagCheckView(self.engine.w[].view())
            var graph = _SuperclassGraph(v)
            var visitor = _UniversalTargetsVisitor(v, UInt32(c), targets)
            var scratch = GraphScratch[UInt8]()
            dag_visit_memoized(graph, UInt32(c), visitor, scratch)
        except e:
            raise _context(e, String("construction: "))
        var missing = List[UInt32]()
        for u in targets:
            var visible: UInt32
            try:
                visible = self._arity_visible(head, u, budget)
            except e:
                raise _store(e)
            if visible == UInt32.MAX:
                missing.append(u)
        return missing^

    def _arity_visible(mut self, head: UInt64, u: UInt32, mut budget: Budget) raises StoreError -> UInt32:
        # An instance of κ in class u visible in the current theory (the engine reads the bank), else UInt32.MAX.
        return self.engine.arity_visible(head, UInt64(u), budget)

    def _derived_arity_visible(mut self, head: UInt64, c: UInt64, mut budget: Budget) raises StoreError -> Bool:
        # Whether c is universal and an arity of κ in it with every sort empty is visible: then an article's own
        # κ :: (S̄) c is implied by it (the empty sorts are weaker) and reuses it. Decided by the sorts, not by the
        # witness's name, which an article could choose.
        try:
            if not _universal(DagCheckView(self.engine.w[].view()), UInt32(c)):
                return False
        except e:
            raise _context(e, String("construction: "))
        var x: UInt32
        try:
            x = self._arity_visible(head, UInt32(c), budget)
        except e:
            raise _store(e)
        if x == UInt32.MAX:
            return False
        try:
            var v = DagCheckView(self.engine.w[].view())
            for i in range(Int(v.decl_operand(x, 1))):
                if v.node_arity(v.decl_operand(x, UInt32(2 + i))) != 0:
                    return False
            return True
        except e:
            raise _context(e, String("construction: "))

    def _universal_arity(mut self, head: UInt64, k: Int, u: UInt32, mut budget: Budget) raises StoreError:
        # ⊢ of_class_U(TYPE[κ(ᾱ)]) from U's equation ⊢ of_class_U = λ_:itself(α). True, then κ :: (∅, …, ∅) U.
        var parts = List[UInt64]()
        var predicate: UInt32
        try:
            predicate = DagCheckView(self.engine.w[].view()).part_head(u, 1)
        except e:
            raise _context(e, String("construction: "))
        var eq_row: UInt32
        try:
            _ = self.engine.definition_theorem(UInt64(predicate), budget)
            eq_row = self.engine.nd_row(RULE_DEFINE_CONST, [UInt64(u), 1], budget)
        except e:
            raise _store(e)
        var conclusion: UInt32
        try:
            conclusion = DagCheckView(self.engine.w[].view()).proof_conclusion(eq_row)
        except e:
            raise _context(e, String("construction: "))
        self.node_children(UInt64(conclusion), parts)
        self.node_children(parts[2], parts)
        self.node_children(parts[0], parts)
        var alpha = parts[0]
        var args = List[UInt64]()
        var sorts = List[UInt64]()
        var names = List[UInt64]()
        var p_name: UInt64
        try:
            for i in range(k):
                names.append(UInt64(self.engine.w[].intern_bytes(String("judgment.a", i).as_bytes(), budget).index))
            p_name = UInt64(self.engine.w[].intern_bytes("·judgment.p".as_bytes(), budget).index)
        except e:
            raise _bank(e)
        var inst: UInt32
        try:
            for i in range(k):
                args.append(self.engine.type_variable(names[i], budget))
                sorts.append(self.engine.sort_node(Span(List[UInt64]()), budget))
            var tau = self.engine.type_application(head, Span(args), budget)
            # ⊢ of_class_U = λ_:itself(τ). True, by type instantiation.
            var ops: List[UInt64] = [UInt64(eq_row), 1, alpha, tau, 0]
            self.engine.subst_operands(ops, budget)
            inst = self.engine.nd_row(RULE_SUBST, ops, budget)
        except e:
            raise _store(e)
        var itself: UInt64
        try:
            var v = DagCheckView(self.engine.w[].view())
            itself = UInt64(v.node_child(v.node_child(v.proof_conclusion(inst), 2), 0))
        except e:
            raise _context(e, String("construction: "))
        var proof: UInt32
        try:
            var type_tau = self.engine.constant_term(UInt64(self.engine.core.type_), itself, budget)
            # ⊢ of_class_U(TYPE[τ]) = True (appThm, with β), turned round; ⊢ True rewritten by it.
            var refl = self.engine.nd_row(RULE_REFL, [type_tau], budget)
            var equation = self.engine.nd_row(RULE_APP_THM, [UInt64(inst), UInt64(refl), 0], budget)
            var turned = self.engine.nd_row(RULE_SYM, [UInt64(equation)], budget)
            var truth = self.engine.nd_row(RULE_TRUTH, [UInt64(self.engine.top)], budget)
            var p = self.engine.variable(p_name, UInt64(self.engine.core.prop), budget)
            var identity = self.engine.abstraction(p, self.engine.variable_term(p, budget), budget)
            var derivations = Derivations()
            proof = derivations.eq_subst(self.engine, identity, turned, truth, budget)
        except e:
            raise _store(e)
        var statement: UInt64
        try:
            statement = UInt64(DagCheckView(self.engine.w[].view()).proof_conclusion(proof))
        except e:
            raise _context(e, String("construction: "))
        var name: UInt64
        try:
            name = self._arity_name(u, head, budget)
        except e:
            raise _bank(e)
        try:
            _ = statement
            var witness = self.engine.named_witness(UInt64(proof), budget, name=name)
            _ = self.engine.declare_instance(head, Span(sorts), UInt64(u), UInt64(witness.index), budget)
            self.epoch += 1
        except e:
            raise _store(e)

    def _arity_name(mut self, u: UInt32, head: UInt64, mut budget: Budget) raises BankError -> UInt64:
        # `judgment.class_arity.<κ>.<U>`, from κ's head name and the class's name (its operand 0).
        var v = self.engine.w[].view()
        var out = List[UInt8]()
        for b in "judgment.class_arity.".as_bytes():
            out.append(b)
        var names: List[PoolId] = [v.head(HeadId(UInt32(head))).name, PoolId(v.decl_operand(DeclId(u), 0))]
        for i in range(2):
            for j in range(v.pool_length(names[i])):
                out.append(v.pool_byte(names[i], j))
            if i == 0:
                out.append(46)
        return UInt64(self.engine.w[].intern_bytes(Span(out), budget).index)

    def class_by_name(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self._class_named(name, budget)

    def sort_epoch(self) -> UInt64:
        return self.epoch

    def instance_conflicts(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64,
                           mut budget: Budget) raises StoreError -> Bool:
        # The engine's advisory query, which decides Lemma Y-4c's items as the theory pass does
        # (`Constructor.instance_coregular`), with the domain's class names resolved and the universal arities
        # `declare_instance` would derive first (`_universal_targets`) counted in. An undeclared κ conflicts with
        # nothing: `declare_instance` refuses it. Neither does an instance in a class κ already has an arity in:
        # it is declared at once, reused if it is the derived universal one, else refused by the theory pass.
        var c = self._class_named(class_, budget)
        var resolved = List[UInt64]()
        var i = 0
        while i < len(sorts):
            var n = Int(sorts[i])
            resolved.append(UInt64(n))
            for k in range(n):
                resolved.append(self._class_named(sorts[i + 1 + k], budget))
            i += 1 + n
        var head = operator
        if head & UNKNOWN != 0:
            try:
                head = self.engine.type_operator(head & ~UNKNOWN, budget)
            except e:
                raise _store(e)
            if head & UNKNOWN != 0:
                return False
        var weakest = List[UInt64]()
        if not self._derived_arity_visible(head, c, budget):
            for u in self._universal_targets(head, c, budget):
                weakest.append(UInt64(u))
        try:
            return not self.engine.instance_coregular(head, Span(resolved), c, Span(weakest), budget)
        except e:
            raise _store(e)

    def class_relation(mut self, sub: UInt64, sup: UInt64, proof: UInt64, mut budget: Budget) raises StoreError:
        var c = self._class_named(sub, budget)
        var d = self._class_named(sup, budget)
        # The article's own relation after this run hoisted it (`hoist_relation`): the hoisted one stands.
        if (Int(c) << 32 | Int(d)) in self.hoisted:
            return
        # One already declared, derived from a class's parents (`class_parents`) or by a base library, stands: the
        # article's relation resolves to it. Declared again, with its statement's provider as witness, it would have
        # the same bytes and so the same identity, which a library cannot list twice (ST8.1's section 1).
        try:
            if _relation_declared(DagCheckView(self.engine.w[].view()), UInt32(c), UInt32(d)):
                return
        except e:
            raise _context(e, String("construction: "))
        try:
            var witness = self.engine.witness_declaration(proof, budget)
            _ = self.engine.class_relation(c, d, UInt64(witness.index), budget)
            self.epoch += 1
        except e:
            raise _store(e)

    def hoist_relation(mut self, proof: UInt64, sub: UInt64, sup: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """Declare `c ≤ d` where the article completes its proof, before its `classRelation` (K2.8, Y-10a).

        The Isabelle article exports a class relation as `thm` of a proof
        completed long before, then the statement as a sourced `axiom` (which
        Rule L1 resolves to that theorem) and `classRelation`; instances that
        need the edge for coregularity (Lemma Y-4c) come in between. At the
        proof's last `def` (the pre-pass's hoist list), `proof` must conclude
        exactly `of_class_c(TYPE[α]) ⟹ of_class_d(TYPE[α])`, `α` of the empty
        sort, with no hypotheses and no free locals. The theorem is then
        declared `Proven` (named `judgment.class_relation.<c>.<d>`; the caller
        exports it) and the relation declared with it as witness: a checked
        proof, as the article's own order makes it, earlier.

        Not hoisted (the article's own order stands) when a class is not
        declared yet, the statement differs, `c ≤ d` already holds, `d ≤ c`
        holds (a cycle), or a coregularity item the new edge makes fails now
        (Y-10a's recheck, `Constructor.relation_coregular`, the kernel's own
        items in the current theory with the edge).

        Args:
            proof: The committed row stored at the hoist point.
            sub: `c`'s name.
            sup: `d`'s name.
            budget: Charged.

        Returns:
            The theorem's declaration and proof row (`_RESOLVED` when a provider already states it), or part
            `_NOT_HOISTED` with the reason in `declared`.

        Raises:
            StoreError: What the engine or the view raises.
        """
        if (self.engine_constant(self._prefixed("class.", sub, budget), budget) & UNKNOWN != 0
                or self.engine_constant(self._prefixed("class.", sup, budget), budget) & UNKNOWN != 0):
            return _Declared(0, _NOT_HOISTED, _HOIST_UNDECLARED)
        var c = UInt32(self._class_named(sub, budget))
        var d = UInt32(self._class_named(sup, budget))
        var reason: UInt64
        var conclusion: UInt32
        try:
            var v = DagCheckView(self.engine.w[].view())
            reason = _hoist_reason(v, UInt32(proof), c, d)
            conclusion = v.proof_conclusion(UInt32(proof))
        except e:
            raise _context(e, String("construction: "))
        if reason != 0:
            return _Declared(0, _NOT_HOISTED, reason)
        # Y-10a at the hoist point: every coregularity item the new edge makes holds now (Lemma Y-4c, the kernel's own
        # items, read-only); otherwise the article's own place declares it.
        var coregular: Bool
        try:
            coregular = self.engine.relation_coregular(UInt64(c), UInt64(d), budget)
        except e:
            raise _store(e)
        if not coregular:
            return _Declared(0, _NOT_HOISTED, _HOIST_COREGULARITY)
        var name: UInt64
        try:
            name = self._relation_name(c, d, budget)
        except e:
            raise _store(e)
        var hyps = List[UInt64]()
        var out: _Declared
        try:
            if self.engine.statement_provided(hyps, UInt64(conclusion), budget):
                out = _Declared(0, _RESOLVED)
            else:
                var t = self.engine.theorem(proof, hyps, UInt64(conclusion), budget, name=name)
                out = _Declared(UInt64(t[0].index), UInt64(t[1]))
            var witness = self.engine.witness_declaration(proof, budget)
            _ = self.engine.class_relation(UInt64(c), UInt64(d), UInt64(witness.index), budget)
            self.epoch += 1
        except e:
            raise _store(e)
        self.hoisted[Int(c) << 32 | Int(d)] = True
        return out

    def _name_text(mut self, name: UInt64) -> String:
        # A name's text, for a message.
        var bytes = List[UInt8]()
        try:
            self.engine.w[].view().append_bytes(PoolId(UInt32(name)), bytes)
        except:
            return String("#", name)
        return String(unsafe_from_utf8=Span(bytes))

    def strict_type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var found = self.type_operator(name, budget)
        if found & UNKNOWN != 0:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("an undeclared type operator in a judgment.extended.6 article: ",
                             self._name_text(name)))
        return found

    def strict_constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var found = self.constant(name, budget)
        if found & UNKNOWN != 0:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("an undeclared constant in a judgment.extended.6 article: ",
                             self._name_text(name)))
        return found

    def declare_type_operator(mut self, name: UInt64, arity: Int, mut budget: Budget) raises StoreError -> UInt64:
        # A name that resolves (mapped, the article's own or the parent theory's) or the arrow is not declared again.
        var text = self._name_text(name)
        if text == "->" or self.type_operator(name, budget) & UNKNOWN == 0:
            raise StoreError(StoreErrorKind.FORMAT, String("declareTypeOp of a type operator that exists: ", text))
        try:
            return self.engine.declare_type_operator(name, arity, budget)
        except e:
            raise _store(e)

    def declare_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        if self.constant(name, budget) & UNKNOWN == 0:
            raise StoreError(StoreErrorKind.FORMAT, String("declareConst of a constant that exists: ", self._name_text(name)))
        try:
            return self.engine.declare_constant(name, type, budget)
        except e:
            raise _store(e)

    def statement_provider(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64,
                           mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt64]:
        try:
            var p = self.engine.statement_provider(hypotheses, conclusion, budget)
            if not p:
                return (_NONE, UInt64(0))
            return (UInt64(p.value()[0]), UInt64(p.value()[1]))
        except e:
            raise _store(e)

    def _prefixed(mut self, prefix: StaticString, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        # The POOL row of `prefix` followed by a name's bytes.
        var bytes = List[UInt8]()
        bytes.extend(prefix.as_bytes())
        try:
            self.engine.w[].view().append_bytes(PoolId(UInt32(name)), bytes)
            return UInt64(self.engine.w[].intern_bytes(Span(bytes), budget).index)
        except e:
            raise _bank(e)

    def engine_constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        try:
            return self.engine.constant(name, budget)
        except e:
            raise _store(e)

    def axiom(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            # One assumption per statement (Rule L1): a provider of the statement proves it, and nothing is declared.
            var resolved = self.engine.resolve_axiom(hypotheses, conclusion, budget)
            if resolved == UInt64.MAX:
                # A new axiom states the key; its theorem is proved from it as from any provider.
                var declared = self.engine.axiom(hypotheses, conclusion, budget)
                resolved = self.engine.resolve_axiom(hypotheses, conclusion, budget)
                if resolved == UInt64.MAX:
                    raise StoreError(StoreErrorKind.LIBRARY, "construction: a new axiom does not provide its statement")
                return _Declared(resolved, _RESOLVED, UInt64(declared.index))
            return _Declared(resolved, _RESOLVED)
        except e:
            raise _store(e)

    def theorem(mut self, proof: UInt64, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            # A provided statement declares nothing (Rule L1): no thm row.
            if self.engine.statement_provided(hypotheses, conclusion, budget):
                return _Declared(0, _RESOLVED)
            # `part` carries the proof row the `thm` row cites: the key-form `inst` row when there is one.
            var t = self.engine.theorem(proof, hypotheses, conclusion, budget)
            return _Declared(UInt64(t[0].index), UInt64(t[1]))
        except e:
            raise _store(e)

    def define_constant(mut self, name: UInt64, term: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            return _Declared(UInt64(self.engine.define_constant(name, term, budget).index), 0)
        except e:
            raise _store(e)

    def define_constant_list(mut self, names: Span[UInt64, _], locals: Span[UInt64, _], proof: UInt64,
                             mut budget: Budget) raises StoreError -> _Declared:
        try:
            var t = self.engine.define_constant_list(names, locals, proof, budget)
            return _Declared(UInt64(t[0].index), UInt64(t[1]))
        except e:
            raise _store(e)

    def define_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                             proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            var t = self.engine.define_type_operator(name, abs, rep, parameters, proof, budget, predicate=predicate,
                                                     argument=argument)
            return _Declared(UInt64(t[0].index), UInt64(t[1]))
        except e:
            raise _store(e)

    def define_sorted_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                                    proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        try:
            var t = self.engine.define_type_operator(name, abs, rep, parameters, proof, budget, predicate=predicate,
                                                     argument=argument, sorted=True)
            return _Declared(UInt64(t[0].index), UInt64(t[1]))
        except e:
            raise _store(e)

    def defined_constant(mut self, declaration: UInt64, index: Int) raises StoreError -> UInt64:
        try:
            return self.engine.defined_constant(declaration, index)
        except e:
            raise _store(e)

    def defined_type_operator(mut self, declaration: UInt64) raises StoreError -> UInt64:
        try:
            return self.engine.defined_type_operator(declaration)
        except e:
            raise _store(e)
