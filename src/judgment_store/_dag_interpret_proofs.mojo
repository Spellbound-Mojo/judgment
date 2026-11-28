"""Target proof obligations for a session interpretation (ST4.2, Definition IN-1)."""
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS_RELATION, DECL_CONSTANT, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, NONE
from judgment_shell import LibError, LibErrorKind
from judgment_shell import ConversionEliminator as DagConversionEliminator, EliminationAcu as DagEliminationAcu, EliminationRational as DagEliminationRational
from judgment_shell import acu_binding as dag_acu_binding, interpretation_members as dag_interpretation_members, literal_binding as dag_literal_binding, relation_endpoints as dag_relation_endpoints
from judgment_shell import same_session as dag_same_session, shared_base as dag_shared_base, type_constructor_identity as dag_type_constructor_identity
from judgment_shell import (
    ReplaySyntax as _ReplaySyntax, fact_statement_frame as dag_fact_statement_frame,
    replay_closed as _replay_closed, replay_closed_eliminated as _replay_closed_eliminated,
    theorem_statement as dag_theorem_statement,
)
from judgment_shell import DeclInfo as DagDeclInfo, TermView as DagTermView, view as dag_view
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, Transaction as DagTransaction, TypeExpr as DagType, Snapshot, Session as _DagSession,
)
from ._dag_interpret_terms import DagPreparedInterpretation, DagTypeImage, _charge, prepare_interpretation


@fieldwise_init
struct _DagProofImage(ImplicitlyCopyable):
    """A translated source statement and the target fact offered as its justification."""

    var expected: DagExpr
    var evidence: DagFact


def _check_image_eliminated(target: _DagSession, image: _DagProofImage, index: Int,
                            mut eliminator: DagConversionEliminator, mut work: Budget,
                            type_args: List[DagType] = List[DagType]()) raises LibError -> DagStep:
    try:
        if eliminator.is_empty():
            return target.convert(target.cite(image.evidence, type_args), image.expected)
        var cited = target.cite(image.evidence, type_args)
        _ = target.refl(image.expected)
        if cited.statement().node() == image.expected.node():
            return cited
        return eliminator.convert_step(target, target.root(), cited, image.expected, work)
    except e:
        var failure = e.copy()
        failure.message = String("interpretation proof image ", index, ": ", e.message)
        raise failure^


def _translate_fact_statement(source: _DagSession, target: _DagSession, fact: DagFact, mut syntax: _Syntax,
                              mut work: Budget, proven_only: Bool = False) raises LibError -> DagExpr:
    if proven_only:
        _ = dag_theorem_statement(source, fact, work)
    var pair = dag_fact_statement_frame(source, fact, work)
    return syntax.scoped_term(source, target, pair[0], target.base(), pair[1], List[Tuple[DagExpr, DagExpr]](), work)


def _image_type_args(source: _DagSession, target: _DagSession, src_fact: DagFact, tgt_fact: DagFact,
                     mut syntax: _Syntax, mut work: Budget) raises LibError -> List[DagType]:
    var src_params = src_fact.type_params()
    if len(src_params) == 0:
        return List[DagType]()
    var tgt_params = tgt_fact.type_params()
    if len(tgt_params) != len(src_params):
        return List[DagType]()
    var out = List[DagType](capacity=len(src_params))
    for tp in src_params:
        out.append(syntax.type_(source, target, tp, work))
    return out^


def _checked_proof_images(target: _DagSession, images: List[_DagProofImage]) raises LibError -> List[DagStep]:
    var steps = List[DagStep]()
    if len(images) == 0:
        return steps^
    var tx = target.transaction()
    var empty = DagConversionEliminator()
    var work = Budget(UInt64.MAX)
    try:
        for i in range(len(images)):
            steps.append(_check_image_eliminated(target, images[i], i, empty, work))
    except e:
        tx.discard()
        raise e^
    try:
        return tx.commit(steps=steps).steps().copy()
    except e:
        if e.kind == LibErrorKind.LIMIT:
            tx.discard()
        raise e^


@fieldwise_init
struct _Syntax(_ReplaySyntax):
    var base: Snapshot
    var prepared: DagPreparedInterpretation
    var conversions: Dict[UInt32, UInt32]

    def term(mut self, source: _DagSession, target: _DagSession, expr: DagExpr, mut work: Budget) raises LibError -> DagExpr:
        return self.prepared.term(source, target, self.base, expr, work)

    def scoped_term(mut self, source: _DagSession, target: _DagSession, source_frame: DagFrame, target_frame: DagFrame,
                    expr: DagExpr, locals: List[Tuple[DagExpr, DagExpr]], mut work: Budget) raises LibError -> DagExpr:
        return self.prepared.scoped_term(source, target, self.base, source_frame, target_frame, expr, locals, work)

    def conversion(self, source: UInt32) -> Optional[UInt32]:
        return self.conversions.get(source)

    def type_(mut self, source: _DagSession, target: _DagSession, t: DagType, mut work: Budget) raises LibError -> DagType:
        return self.prepared.type_(source, target, self.base, t, work)


def _match_acu(source: _DagSession, target: _DagSession, decl: DagDeclInfo, candidates: List[DagDeclInfo],
               mut syntax: _Syntax, mut work: Budget) raises LibError:
    var binding = dag_acu_binding(source, decl.decl, work)
    var operator = syntax.term(source, target, binding.operator, work).node()
    var unit: UInt32 = NONE
    if binding.unit:
        unit = syntax.term(source, target, binding.unit.value(), work).node()
    for candidate in candidates:
        _charge(work)
        if candidate.kind != DECL_ACU_OPERATOR:
            continue
        var other = dag_acu_binding(target, candidate.decl, work)
        if operator != other.operator.node() or Bool(binding.unit) != Bool(other.unit):
            continue
        if other.unit and other.unit.value().node() != unit:
            continue
        syntax.conversions[decl.decl] = candidate.decl
        return
    raise LibError(LibErrorKind.NO_MATCH, String("missing checked target ACU registration for declaration ", decl.decl))


def _match_literal(source: _DagSession, target: _DagSession, limit: UInt32, decl: DagDeclInfo,
                   candidates: List[DagDeclInfo], mut syntax: _Syntax, mut work: Budget) raises LibError:
    var binding = dag_literal_binding(source, decl.decl, work)
    var carrier = syntax.type_(source, target, binding.carrier, work).node()
    var base = binding.base
    if base != NONE and base >= limit:
        var mapped = syntax.conversions.get(base)
        if not mapped:
            raise LibError(LibErrorKind.NO_MATCH, "missing checked base literal registration")
        base = mapped.value()
    var domain: UInt32 = NONE
    if binding.domain:
        domain = syntax.term(source, target, binding.domain.value(), work).node()
    var ops = List[UInt32]()
    for pair in binding.operations:
        ops.append(syntax.term(source, target, pair[1], work).node())
    for candidate in candidates:
        _charge(work)
        if candidate.kind != DECL_LITERAL_KIND:
            continue
        var other = dag_literal_binding(target, candidate.decl, work)
        if binding.implementation != other.implementation or carrier != other.carrier.node() or base != other.base:
            continue
        if Bool(binding.domain) != Bool(other.domain) or len(ops) != len(other.operations):
            continue
        if other.domain and other.domain.value().node() != domain:
            continue
        var matches = True
        for i in range(len(ops)):
            _charge(work)
            if other.operations[i][0] != binding.operations[i][0] or other.operations[i][1].node() != ops[i]:
                matches = False
                break
        if matches:
            syntax.conversions[decl.decl] = candidate.decl
            syntax.prepared.bind_literal(source, target, syntax.base, binding.kind, other.kind, work)
            return
    raise LibError(LibErrorKind.NO_MATCH, String("missing checked target literal registration for ", decl.name))


def _validate_eliminated_acu(source: _DagSession, target: _DagSession, decl: DagDeclInfo,
                             mut syntax: _Syntax, eliminator: DagConversionEliminator,
                             mut work: Budget) raises LibError -> Bool:
    if not eliminator.has_acu(decl.decl):
        return False
    var binding = dag_acu_binding(source, decl.decl, work)
    var operator = syntax.term(source, target, binding.operator, work).node()
    var unit: UInt32 = NONE
    if binding.unit:
        unit = syntax.term(source, target, binding.unit.value(), work).node()
    for entry in eliminator.acus:
        _charge(work)
        if entry.source_decl != decl.decl:
            continue
        if entry.laws.operator.node() != operator or Bool(binding.unit) != Bool(entry.laws.unit):
            raise LibError(LibErrorKind.SHAPE, "eliminated ACU operator or unit differs from translated source binding")
        if entry.laws.unit and entry.laws.unit.value().node() != unit:
            raise LibError(LibErrorKind.SHAPE, "eliminated ACU unit differs from translated source binding")
        _ = target.cite(entry.laws.associativity)
        _ = target.cite(entry.laws.commutativity)
        if entry.laws.unit_law:
            _ = target.cite(entry.laws.unit_law.value())
        return True
    return False


def _validate_eliminated_literal(source: _DagSession, target: _DagSession, decl: DagDeclInfo,
                                 mut syntax: _Syntax, eliminator: DagConversionEliminator,
                                 mut work: Budget) raises LibError -> Bool:
    var idx = eliminator.find_rational(decl.decl)
    if idx < 0:
        return False
    ref rat = eliminator.rationals[idx]
    var binding = dag_literal_binding(source, decl.decl, work)
    var carrier = syntax.type_(source, target, binding.carrier, work).node()
    if carrier != rat.carrier.node():
        raise LibError(LibErrorKind.SHAPE, "eliminated rational carrier differs from translated source binding")
    if Bool(binding.domain) != Bool(rat.domain):
        raise LibError(LibErrorKind.SHAPE, "eliminated rational domain presence differs from source binding")
    if binding.domain and syntax.term(source, target, binding.domain.value(), work).node() != rat.domain.value().node():
        raise LibError(LibErrorKind.SHAPE, "eliminated rational domain differs from translated source binding")
    if len(rat.ops) != 10 or len(rat.laws) != 24:
        raise LibError(LibErrorKind.SHAPE, "eliminated rational requires 10 operations and 24 checked laws")
    for pair in binding.operations:
        _charge(work)
        var op_code = pair[0]
        if op_code < 0 or op_code >= len(rat.ops):
            raise LibError(LibErrorKind.SHAPE, "unexpected literal operation code in source binding")
        if syntax.term(source, target, pair[1], work).node() != rat.ops[op_code].node():
            raise LibError(LibErrorKind.SHAPE, String("eliminated rational operation ", op_code, " differs from translated binding"))
    for law in rat.laws:
        _charge(work)
        _ = target.cite(law)
    syntax.prepared.bind_eliminated_rational(source, target, syntax.base, binding.kind, rat, work)
    return True


def _signature(source: _DagSession, target: _DagSession, limit: UInt32, mut syntax: _Syntax,
               constants: List[Tuple[DagExpr, DagExpr]], types: List[DagTypeImage],
               proofs: List[Tuple[DagFact, DagFact]], eliminator: DagConversionEliminator,
               mut work: Budget) raises LibError -> Dict[UInt32, DagExpr]:
    # The entire source signature participates, including obligations the particular theorem never cites (IN-1).
    var symbols = Dict[UInt32, DagExpr]()
    var definitions = Dict[UInt32, DagExpr]()
    for pair in constants:
        var head = dag_view(source, pair[0], work)
        if head.kind() != DagTermView.CONSTANT:
            raise LibError(LibErrorKind.SHAPE, "a constant image needs a source constant")
        var d = head._constant_id()
        if d < limit or d in symbols:
            raise LibError(LibErrorKind.SHAPE, "base or duplicate constant image")
        symbols[d] = pair[1]
    var obligations = Dict[UInt32, Bool]()
    var constructors = Dict[UInt32, Bool]()
    for image in types:
        var declaration = dag_type_constructor_identity(source, image.constructor, work)
        if declaration < limit or declaration in constructors:
            raise LibError(LibErrorKind.SHAPE, "base or duplicate constructor image")
        constructors[declaration] = True
    for pair in proofs:
        _charge(work)
        var d = pair[0].declaration()
        if d < limit or d in obligations:
            raise LibError(LibErrorKind.SHAPE, "base or duplicate proof image")
        obligations[d] = True
    var candidates = List[DagDeclInfo]()
    var relations = Dict[Tuple[UInt32, UInt32], UInt32]()
    var indexed = False
    for decl in dag_interpretation_members(source, limit, False, work):
        if decl.kind == DECL_CONSTANT or decl.kind == DECL_DEFINITION:
            if decl.decl not in symbols:
                raise LibError(LibErrorKind.NO_MATCH, String("missing constant image for ", decl.name))
            if decl.kind == DECL_DEFINITION:
                definitions[decl.decl] = symbols.get(decl.decl).value()
        elif decl.kind == DECL_TYPE_CONSTRUCTOR:
            if decl.decl not in constructors:
                raise LibError(LibErrorKind.NO_MATCH, String("missing constructor image for ", decl.name))
        elif decl.kind == DECL_ACU_OPERATOR or decl.kind == DECL_LITERAL_KIND or decl.kind == DECL_CLASS_RELATION:
            if decl.kind == DECL_ACU_OPERATOR and _validate_eliminated_acu(source, target, decl, syntax, eliminator, work):
                pass
            elif decl.kind == DECL_LITERAL_KIND and _validate_eliminated_literal(source, target, decl, syntax, eliminator, work):
                pass
            else:
                if not indexed:
                    candidates = dag_interpretation_members(target, 0, True, work)
                    for entry in candidates:
                        _charge(work)
                        if entry.kind == DECL_CLASS_RELATION:
                            relations[dag_relation_endpoints(target, entry.decl, work)] = entry.decl
                    indexed = True
                if decl.kind == DECL_CLASS_RELATION:
                    var endpoints = dag_relation_endpoints(source, decl.decl, work)
                    if endpoints[0] >= limit or endpoints[1] >= limit:
                        raise LibError(LibErrorKind.UNSUPPORTED, "interpreted class relations require shared-base classes")
                    var matched = relations.get(endpoints)
                    if not matched:
                        raise LibError(LibErrorKind.NO_MATCH, "target lacks the checked class relation required by the source")
                    syntax.conversions[decl.decl] = matched.value()
                elif decl.kind == DECL_ACU_OPERATOR:
                    _match_acu(source, target, decl, candidates, syntax, work)
                else:
                    _match_literal(source, target, limit, decl, candidates, syntax, work)
        elif decl.kind != DECL_AXIOM and decl.kind != DECL_PROVEN:
            raise LibError(LibErrorKind.UNSUPPORTED, String("unmapped source declaration kind ", decl.kind, " at ", decl.name))
        if decl.kind == DECL_AXIOM or decl.kind == DECL_DEFINITION:
            if decl.decl not in obligations:
                raise LibError(LibErrorKind.NO_MATCH, String("missing checked proof image for ", decl.name))
    return definitions^


def reuse(source: _DagSession, target: _DagSession, base: Snapshot, theorem: DagFact, name: String,
              constants: List[Tuple[DagExpr, DagExpr]], proofs: List[Tuple[DagFact, DagFact]],
              mut work: Budget, type_images: List[DagTypeImage] = List[DagTypeImage]()) raises LibError -> DagFact:
    """Translate a source theorem and check its derivation in the target session (ST4.2, IN-1 and IN-2).

    Args:
        source: Owner of the theorem and declaration keys.
        target: Owner of the supplied images and the new theorem.
        base: Common immutable snapshot.
        theorem: A source theorem with a recorded derivation.
        name: The target name to publish on success.
        constants: Source constants and their closed target expressions.
        proofs: Source axioms or definition equations and the target facts offered for them, plus optional proved facts.
        work: Shared allowance for signature validation, translation and traversal of the source proof DAG.
        type_images: Target type templates for the source's additional constructors.

    Returns:
        The target fact with a newly checked proof of the translated statement.

    Raises:
        LibError: A missing or invalid image, unavailable translation, rejected proof, occupied name or exhausted allowance.
    """
    return reuse_eliminated(source, target, base, theorem, name, constants, proofs, work, type_images,
                                List[DagEliminationAcu](), List[DagEliminationRational]())


def reuse_eliminated(source: _DagSession, target: _DagSession, base: Snapshot, theorem: DagFact, name: String,
                         constants: List[Tuple[DagExpr, DagExpr]], proofs: List[Tuple[DagFact, DagFact]],
                         mut work: Budget, type_images: List[DagTypeImage] = List[DagTypeImage](),
                         eliminated_acu: List[DagEliminationAcu] = List[DagEliminationAcu](),
                         eliminated_rationals: List[DagEliminationRational] = List[DagEliminationRational]()) raises LibError -> DagFact:
    """Translate and check a source theorem while eliminating source ACU/rational conversions in the target.

    Args:
        source: Owner of the theorem and declaration keys.
        target: Owner of the supplied images and the new theorem.
        base: Common immutable snapshot.
        theorem: A source theorem with a recorded derivation.
        name: Target theorem name.
        constants: Source constants and their closed target expressions.
        proofs: Source axioms/definitions and their checked target facts.
        work: Shared work allowance.
        type_images: Target type templates for source constructors.
        eliminated_acu: Checked target ACU laws replacing source ACU declarations without target registrations.
        eliminated_rationals: Checked target rational laws replacing source literal kinds without target registrations.

    Returns:
        The target fact with a newly checked proof of the translated statement.

    Raises:
        LibError: On missing/invalid images, failed elimination, rejected proof, or exhaustion.
    """
    var limit = dag_shared_base(source, target, base, work)
    var tx = target.transaction()
    var source_scope: Optional[DagTransaction] = None
    var fact: DagFact
    try:
        if not dag_same_session(source, target):
            source_scope = source.transaction()
        var prepared = prepare_interpretation(source, target, base, constants, work, type_images)
        var syntax = _Syntax(base.copy(), prepared^, {})
        var eliminator = DagConversionEliminator(eliminated_acu.copy(), eliminated_rationals.copy())
        var keys = _signature(source, target, limit, syntax, constants, type_images, proofs, eliminator, work)
        var definitions = Dict[UInt32, Tuple[DagExpr, DagFact]]()
        var checked = List[Tuple[DagFact, DagFact, DagStep]]()
        for i in range(len(proofs)):
            ref pair = proofs[i]
            var expected = _translate_fact_statement(source, target, pair[0], syntax, work)
            var targs = _image_type_args(source, target, pair[0], pair[1], syntax, work)
            checked.append((pair[0], pair[1], _check_image_eliminated(target, _DagProofImage(expected, pair[1]), i, eliminator, work, targs)))
            var key = keys.get(pair[0].declaration())
            if key:
                definitions[pair[0].declaration()] = (key.value(), pair[1])
        var expected = _translate_fact_statement(source, target, theorem, syntax, work, proven_only=True)
        if eliminator.is_empty():
            fact = _replay_closed(source, target, base, theorem, expected, name, checked, definitions, syntax, work)
        else:
            fact = _replay_closed_eliminated(source, target, base, theorem, expected, name, checked, definitions,
                                             syntax, eliminator, work)
        if source_scope:
            source_scope.take().discard()
    except e:
        if source_scope:
            source_scope.take().discard()
        tx.discard()
        raise e^
    try:
        return tx.commit(facts=[fact]).facts()[0]
    except e:
        if e.kind == LibErrorKind.LIMIT:
            tx.discard()
        raise e^


def reuse_batch_eliminated(source: _DagSession, target: _DagSession, base: Snapshot,
                               theorems: List[Tuple[DagFact, String]],
                               constants: List[Tuple[DagExpr, DagExpr]], proofs: List[Tuple[DagFact, DagFact]],
                               mut work: Budget, type_images: List[DagTypeImage] = List[DagTypeImage](),
                               eliminated_acu: List[DagEliminationAcu] = List[DagEliminationAcu](),
                               eliminated_rationals: List[DagEliminationRational] = List[DagEliminationRational]()) raises LibError -> List[DagFact]:
    """Translate and check a batch of source theorems atomically, reusing each replayed theorem for later ones.

    Args:
        source: Owner of the theorems and declaration keys.
        target: Owner of the supplied images and the new target theorems.
        base: Common immutable snapshot.
        theorems: Ordered `(source_fact, target_name)` pairs to replay in dependency order.
        constants: Source constants and their closed target expressions.
        proofs: Source axioms, definitions, and previously replayed theorems with their checked target facts.
        work: Shared work allowance.
        type_images: Target type templates for source constructors.
        eliminated_acu: Checked target ACU laws replacing source ACU declarations without target registrations.
        eliminated_rationals: Checked target rational laws replacing source literal kinds without target registrations.

    Returns:
        Ordered list of newly checked target facts matching `theorems`.

    Raises:
        LibError: On missing/invalid images, failed elimination, rejected proof, or exhaustion.
    """
    var limit = dag_shared_base(source, target, base, work)
    var tx = target.transaction()
    var source_scope: Optional[DagTransaction] = None
    var published = List[DagFact](capacity=len(theorems))
    try:
        if not dag_same_session(source, target):
            source_scope = source.transaction()
        var prepared = prepare_interpretation(source, target, base, constants, work, type_images)
        var syntax = _Syntax(base.copy(), prepared^, {})
        var eliminator = DagConversionEliminator(eliminated_acu.copy(), eliminated_rationals.copy())
        var keys = _signature(source, target, limit, syntax, constants, type_images, proofs, eliminator, work)
        var definitions = Dict[UInt32, Tuple[DagExpr, DagFact]]()
        var checked = List[Tuple[DagFact, DagFact, DagStep]]()
        var seen_proofs = Dict[UInt32, Bool]()
        for i in range(len(proofs)):
            ref pair = proofs[i]
            var expected = _translate_fact_statement(source, target, pair[0], syntax, work)
            var targs = _image_type_args(source, target, pair[0], pair[1], syntax, work)
            checked.append((pair[0], pair[1], _check_image_eliminated(target, _DagProofImage(expected, pair[1]), i, eliminator, work, targs)))
            seen_proofs[pair[0].declaration()] = True
            var key = keys.get(pair[0].declaration())
            if key:
                definitions[pair[0].declaration()] = (key.value(), pair[1])
        for i in range(len(theorems)):
            var src_thm = theorems[i][0]
            var tgt_name = theorems[i][1]
            if i > 0:
                # Prior theorem publications (and conversion elimination rollbacks) advance target's scope;
                # refresh the lightweight prepared syntax scope before each subsequent theorem while keeping validated images.
                var fresh = prepare_interpretation(source, target, base, constants, work, type_images)
                for rat in eliminator.rationals:
                    var src_decl = dag_literal_binding(source, rat.source_decl, work).kind
                    fresh.bind_eliminated_rational(source, target, base, src_decl, rat, work)
                syntax.prepared = fresh^
            var expected = _translate_fact_statement(source, target, src_thm, syntax, work, proven_only=True)
            var fact: DagFact
            if eliminator.is_empty():
                fact = _replay_closed(source, target, base, src_thm, expected, tgt_name, checked, definitions, syntax, work)
            else:
                fact = _replay_closed_eliminated(source, target, base, src_thm, expected, tgt_name, checked, definitions,
                                                 syntax, eliminator, work)
            published.append(fact)
            if src_thm.declaration() not in seen_proofs:
                seen_proofs[src_thm.declaration()] = True
                checked.append((src_thm, fact, target.cite(fact)))
        if source_scope:
            source_scope.take().discard()
    except e:
        if source_scope:
            source_scope.take().discard()
        tx.discard()
        raise e^
    try:
        return tx.commit(facts=published).facts().copy()
    except e:
        if e.kind == LibErrorKind.LIMIT:
            tx.discard()
        raise e^
