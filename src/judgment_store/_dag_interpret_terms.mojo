"""Checked expression transport between sessions over an explicit common base.

This module translates syntax only. The interpretation owner checks signature,
proof-image and conversion-law obligations before replay (IN-2 and ST4.2).
"""
from .errors import _charge_library as _charge

from apn_mojo import Rational
from termbank import Budget
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Class as DagClass, Declaration as DagDeclaration, Expr as DagExpr, Frame as DagFrame, Transaction as DagTransaction, TypeExpr as DagType, TypeConstructor as DagTypeConstructor, Snapshot, Session as _DagSession, arrow as dag_arrow, lambda_ as dag_lambda,
)
from judgment_shell import (
    TermView as DagTermView, TypeView as DagTypeView, core_declarations as dag_core_declarations, declarations as dag_declarations, let_value as dag_let_value, open_binder_at as dag_open_binder_at, type_view as dag_type_view, view as dag_view, view_at as dag_view_at,
)
from judgment_shell import EliminationRational as DagEliminationRational, encode_rational as dag_encode_rational
from judgment_shell import (
    InterpretationScope as DagInterpretationScope, base_literal_kind as dag_base_literal_kind, constant_key as dag_constant_key, expr_type as dag_expr_type, let_ as dag_let, literal_at as dag_literal_at, literal_identity as dag_literal_identity, rebuild_constant as dag_rebuild_constant, rebuild_type as dag_rebuild_type, require_closed as dag_require_closed, require_scope as dag_require_scope, same_session as dag_same_session, shared_base as dag_shared_base, scoped_expression as dag_scoped_expression, scoped_type as dag_scoped_type, transport_fix as dag_transport_fix, type_constructor_identity as dag_type_constructor_identity,
)


def _names(source: _DagSession, mut budget: Budget) raises LibError -> Dict[UInt32, String]:
    # Finite checked declaration lists; each insertion is charged (G2, G3).
    var result = Dict[UInt32, String]()
    var core = dag_core_declarations(source, budget)
    for entry in core.items():
        _charge(budget)
        result[entry.value] = entry.key
    var declarations = dag_declarations(source, budget)
    for declaration in declarations:
        _charge(budget)
        result[declaration.decl] = declaration.name
    return result^


def _name(names: Dict[UInt32, String], declaration: UInt32) raises LibError -> String:
    var found = names.get(declaration)
    if not found or found.value().byte_length() == 0:
        raise LibError(LibErrorKind.UNSUPPORTED, String("interpretation needs checked positional lookup for declaration ", declaration))
    return found.take()


@fieldwise_init
struct TypeImage(Copyable, Movable):
    """An IN-1 constructor image with ordered designated target variables.

    `parameters` has the source constructor's arity. The target `body` may repeat,
    permute or omit them; it may not introduce another free type variable.
    """
    var constructor: DagTypeConstructor
    """The checked source constructor."""
    var parameters: List[DagType]
    """Distinct unsorted target variables, in source argument order."""
    var body: DagType
    """The target type template."""


def _instantiate_type(target: _DagSession, template: DagType, parameters: List[DagType],
                      arguments: List[DagType], mut budget: Budget) raises LibError -> DagType:
    # A fresh memo is scoped to this simultaneous substitution (IN-1, G3).
    var memo = Dict[UInt32, DagType]()
    if len(parameters) != len(arguments):
        raise LibError(LibErrorKind.SHAPE, "type image has the wrong parameter arity")
    for i in range(len(parameters)):
        _charge(budget)
        _ = dag_type_view(target, arguments[i], budget)
        memo[parameters[i].node()] = arguments[i]
    var todo: List[Tuple[DagType, Bool]] = [(template, False)]
    while len(todo):
        _charge(budget)
        var item = todo.pop()
        var inspected = dag_type_view(target, item[0], budget)
        var node = item[0].node()
        if node in memo:
            continue
        if inspected.kind() == DagTypeView.VARIABLE:
            memo[node] = item[0]
            continue
        var children = List[DagType]()
        if inspected.kind() == DagTypeView.ARROW:
            children.append(inspected.arrow()[0])
            children.append(inspected.arrow()[1])
        else:
            _charge(budget, UInt64(len(inspected.constructor()[1])))
            children = inspected.constructor()[1].copy()
        if not item[1]:
            todo.append((item[0], True))
            for child in children:
                _charge(budget)
                todo.append((child, False))
            continue
        var args = List[DagType](capacity=len(children))
        for child in children:
            _charge(budget)
            var found = memo.get(child.node())
            if not found:
                raise LibError(LibErrorKind.SHAPE, "type substitution dependency is absent")
            args.append(found.value())
        memo[node] = dag_rebuild_type(target, item[0], args, budget)
    var result = memo.get(template.node())
    if not result:
        raise LibError(LibErrorKind.SHAPE, "type substitution produced no type")
    return result.value()


struct _BaseTypes(Movable):
    var limit: UInt32
    var names: Dict[UInt32, String]
    var translated: Dict[UInt32, DagType]
    var images: Dict[UInt32, DagTypeImage]
    var within: Bool

    def __init__(out self, limit: UInt32, var names: Dict[UInt32, String]):
        self.limit = limit
        self.names = names^
        self.translated = Dict[UInt32, DagType]()
        self.images = Dict[UInt32, DagTypeImage]()
        self.within = False

    def configure(mut self, source: _DagSession, target: _DagSession, images: List[DagTypeImage],
                  mut budget: Budget) raises LibError:
        for i in range(len(images)):
            ref image = images[i]
            _charge(budget)
            var declaration = dag_type_constructor_identity(source, image.constructor, budget)
            if declaration < self.limit or declaration in self.images:
                raise LibError(LibErrorKind.SHAPE, "a base or duplicate type image is forbidden")
            if image.constructor.arity() != len(image.parameters):
                raise LibError(LibErrorKind.SHAPE, "type image has the wrong parameter arity")
            var parameters = Dict[UInt32, Bool]()
            for parameter in image.parameters:
                _charge(budget)
                var viewed = dag_type_view(target, parameter, budget)
                if viewed.kind() != DagTypeView.VARIABLE:
                    raise LibError(LibErrorKind.SHAPE, "a type image parameter must be a target variable")
                if len(viewed.variable()[1]) or parameter.node() in parameters:
                    raise LibError(LibErrorKind.SHAPE, "type image parameters must be distinct and unsorted")
                parameters[parameter.node()] = True
            # Check every free target variable, including the image of an unused source constructor.
            var seen = Dict[UInt32, Bool]()
            var pending: List[DagType] = [image.body]
            while len(pending):
                _charge(budget)
                var kind = pending.pop()
                var viewed = dag_type_view(target, kind, budget)
                if kind.node() in seen:
                    continue
                seen[kind.node()] = True
                if viewed.kind() == DagTypeView.VARIABLE:
                    if kind.node() not in parameters:
                        raise LibError(LibErrorKind.SHAPE, "type image contains an undesignated variable")
                elif viewed.kind() == DagTypeView.ARROW:
                    pending.append(viewed.arrow()[0])
                    pending.append(viewed.arrow()[1])
                else:
                    for argument in viewed.constructor()[1]:
                        _charge(budget)
                        pending.append(argument)
            _charge(budget, UInt64(len(image.parameters)))
            self.images[declaration] = image.copy()

    def get(self, node: UInt32) raises LibError -> DagType:
        var found = self.translated.get(node)
        if not found:
            raise LibError(LibErrorKind.SHAPE, "interpretation type dependency is absent")
        return found.value()

    def translate(mut self, source: _DagSession, target: _DagSession, kind: DagType,
                  mut budget: Budget) raises LibError -> DagType:
        """Postorder over the finite type DAG; memoized nodes and charged visits bound work (G2, G3)."""
        var todo: List[Tuple[DagType, Bool]] = [(kind, False)]
        while len(todo):
            _charge(budget)
            var task = todo.pop()
            var inspected = dag_type_view(source, task[0], budget)
            var node = task[0].node()
            if node in self.translated:
                continue
            if inspected.kind() == DagTypeView.VARIABLE:
                if self.within:
                    self.translated[node] = task[0]
                    continue
                ref variable = inspected.variable()
                var classes = List[DagClass]()
                for class_id in variable[1]:
                    _charge(budget)
                    if class_id.declaration() >= self.limit:
                        raise LibError(LibErrorKind.UNSUPPORTED, "type variable needs non-base class correspondence")
                    classes.append(target.import_class(_name(self.names, class_id.declaration())))
                var result = target.type_var(variable[0], classes)
                var check = dag_type_view(target, result, budget)
                ref checked_classes = check.variable()[1]
                if len(checked_classes) != len(variable[1]):
                    raise LibError(LibErrorKind.SHAPE, "shared-base class sort has another size")
                for i in range(len(checked_classes)):
                    _charge(budget)
                    # Both sessions authenticated this shared base before translation; compare its row mapping.
                    if checked_classes[i].declaration() != variable[1][i].declaration():
                        raise LibError(LibErrorKind.SHAPE, "shared-base class name resolves to another declaration")
                self.translated[node] = result
                continue
            var arguments = List[DagType]()
            var declaration: UInt32 = 0
            var arrow = inspected.kind() == DagTypeView.ARROW
            if arrow:
                arguments.append(inspected.arrow()[0])
                arguments.append(inspected.arrow()[1])
            else:
                declaration = inspected._constructor_id()
                if declaration >= self.limit and declaration not in self.images:
                    raise LibError(LibErrorKind.NO_MATCH, String("missing type image for declaration ", declaration))
                arguments = inspected.constructor()[1].copy()
            if not task[1]:
                todo.append((task[0], True))
                for argument in arguments:
                    _charge(budget)
                    todo.append((argument, False))
                continue
            var translated = List[DagType](capacity=len(arguments))
            for argument in arguments:
                _charge(budget)
                translated.append(self.get(argument.node()))
            if arrow:
                self.translated[node] = dag_arrow(translated[0], translated[1])
            elif self.within:
                self.translated[node] = dag_rebuild_type(target, task[0], translated, budget)
            elif declaration in self.images:
                _charge(budget, UInt64(len(translated)))
                var image = self.images.get(declaration)
                self.translated[node] = _instantiate_type(target, image.value().body, image.value().parameters,
                                                         translated, budget)
            else:
                var result = target.prop_type()
                var prop = dag_type_view(target, result, budget)
                if prop._constructor_id() != declaration:
                    var constructor = target.import_type_constructor(_name(self.names, declaration))
                    result = constructor.apply(translated)
                elif len(translated):
                    raise LibError(LibErrorKind.SHAPE, "the proposition type takes no arguments")
                var check = dag_type_view(target, result, budget)
                if check.kind() != DagTypeView.CONSTRUCTOR or check._constructor_id() != declaration:
                    raise LibError(LibErrorKind.SHAPE, "shared-base type name resolves to another declaration")
                self.translated[node] = result
        return self.get(kind.node())


@fieldwise_init
struct _ConstantImage(Copyable, Movable):
    var parameters: List[DagType]
    var body: DagExpr


@fieldwise_init
struct _Binder(ImplicitlyCopyable):
    var body: DagExpr
    var variable: DagExpr
    var environment: Int


def _image_variables(target: _DagSession, image: DagExpr, parameters: List[DagType],
                      mut budget: Budget) raises LibError:
    # Closed images are polymorphic only in the designated source parameters.
    # Include constant type arguments even when their result type erases them.
    var allowed = Dict[UInt32, Bool]()
    for parameter in parameters:
        _charge(budget)
        allowed[parameter.node()] = True
    var types = List[DagType]()
    var terms: List[Tuple[DagExpr, DagFrame]] = [(image, target.base())]
    var seen_terms = Dict[UInt32, Bool]()
    while len(terms):
        _charge(budget)
        var task = terms.pop()
        var viewed = dag_view_at(target, task[1], task[0], budget)
        if task[0].node() in seen_terms:
            continue
        seen_terms[task[0].node()] = True
        if viewed.kind() == DagTermView.CONSTANT:
            for argument in viewed.constant()[1]:
                _charge(budget)
                types.append(argument)
        elif viewed.kind() == DagTermView.APPLY:
            terms.append((viewed.apply()[0], task[1]))
            for argument in viewed.apply()[1]:
                _charge(budget)
                terms.append((argument, task[1]))
        elif viewed.kind() == DagTermView.LAMBDA or viewed.kind() == DagTermView.LET:
            types.append(viewed.lambda_()[0] if viewed.kind() == DagTermView.LAMBDA else viewed.let_())
            var opened = dag_open_binder_at(target, task[1], task[0], "x", budget, internal=True)
            terms.append((opened[2], opened[0]))
            if viewed.kind() == DagTermView.LET:
                terms.append((dag_let_value(target, task[0], budget), task[1]))
    var seen_types = Dict[UInt32, Bool]()
    while len(types):
        _charge(budget)
        var kind = types.pop()
        var viewed = dag_type_view(target, kind, budget)
        if kind.node() in seen_types:
            continue
        seen_types[kind.node()] = True
        if viewed.kind() == DagTypeView.VARIABLE:
            if kind.node() not in allowed:
                raise LibError(LibErrorKind.SHAPE, "constant image contains an undesignated type variable")
        elif viewed.kind() == DagTypeView.ARROW:
            types.append(viewed.arrow()[0])
            types.append(viewed.arrow()[1])
        else:
            for argument in viewed.constructor()[1]:
                _charge(budget)
                types.append(argument)


def _result(results: Dict[Tuple[UInt32, Int], DagExpr], expression: DagExpr, environment: Int) raises LibError -> DagExpr:
    var found = results.get((expression.node(), environment))
    if not found:
        raise LibError(LibErrorKind.SHAPE, "interpretation term dependency is absent")
    return found.value()


def _arrow_arity(d: _DagSession, expr: DagExpr, mut budget: Budget) raises LibError -> Int:
    var ty = dag_expr_type(d, expr, budget)
    var arity = 0
    while True:
        _charge(budget)
        var v = dag_type_view(d, ty, budget)
        if v.kind() != DagTypeView.ARROW:
            return arity
        arity += 1
        ty = v.arrow()[1]


def _term[allow_images: Bool = True](source: _DagSession, target: _DagSession, base: Snapshot, term: DagExpr,
          images: Dict[UInt64, _ConstantImage], literals: Dict[UInt32, DagDeclaration], mut types: _BaseTypes,
          mut budget: Budget, source_frame: Optional[DagFrame] = None, target_frame: Optional[DagFrame] = None,
          local_images: List[Tuple[DagExpr, DagExpr]] = List[Tuple[DagExpr, DagExpr]](),
          eliminated: Dict[UInt32, DagEliminationRational] = Dict[UInt32, DagEliminationRational]()) raises LibError -> DagExpr:
    """Iterative transport, memoized by source node and binder environment (IN-1, G3).

    Each invocation fixes one type substitution. Image instantiation invokes a
    separate same-session walk with no further constant mappings, so that nesting
    is bounded by one, independent of the term's depth.
    """
    var results = Dict[Tuple[UInt32, Int], DagExpr]()
    var binders = Dict[Tuple[UInt32, Int], _Binder]()
    # Persistent binder environments: parent, source local identity, target local.
    var environments = List[Tuple[Int, UInt32, DagExpr]]()
    var root_environment = -1
    for pair in local_images:
        _charge(budget)
        var local = dag_view(source, pair[0], budget)
        environments.append((root_environment, local._local_id(), pair[1]))
        root_environment += 1
    var source_root = source_frame.value() if source_frame else source.base()
    var target_root = target_frame.value() if target_frame else target.base()
    var todo: List[Tuple[DagExpr, DagFrame, DagFrame, Int, Bool]] = [(term, source_root, target_root, root_environment, False)]
    while len(todo):
        _charge(budget)
        var task = todo.pop()
        var inspected = dag_view_at(source, task[1], task[0], budget)
        var key = (task[0].node(), task[3])
        if key in results:
            continue
        if inspected.kind() == DagTermView.LOCAL:
            var environment = task[3]
            var found = False
            while environment >= 0:
                _charge(budget)
                ref binding = environments[environment]
                if binding[1] == inspected._local_id():
                    results[key] = binding[2]
                    found = True
                    break
                environment = binding[0]
            if not found:
                raise LibError(LibErrorKind.SHAPE, "open source term has no binder correspondence")
            continue
        if inspected.kind() == DagTermView.CONSTANT:
            var constant = dag_constant_key(source, task[0], budget)
            var arguments = List[DagType]()
            for argument in inspected.constant()[1]:
                _charge(budget)
                arguments.append(types.translate(source, target, argument, budget))
            # A validated image has one parameter per type argument. Charge before copying it.
            _charge(budget, UInt64(len(arguments)))
            comptime if allow_images:
                var image = images.get(constant)
                if image:
                    if len(arguments) != len(image.value().parameters):
                        raise LibError(LibErrorKind.SHAPE, "constant image has the wrong type-parameter arity")
                    if len(arguments) == 0:
                        dag_require_scope(target, task[2], image.value().body, budget)
                        results[key] = image.value().body
                    else:
                        var instance_types = _BaseTypes(UInt32.MAX, Dict[UInt32, String]())
                        instance_types.within = True
                        for i in range(len(arguments)):
                            _charge(budget)
                            instance_types.translated[image.value().parameters[i].node()] = arguments[i]
                        results[key] = _term[False](target, target, base, image.value().body, Dict[UInt64, _ConstantImage](),
                                                    Dict[UInt32, DagDeclaration](), instance_types, budget, source_frame=task[2], target_frame=task[2])
                    # Check the instantiated image too, including a parameter omitted from its result type.
                    var expected = types.translate(source, target, dag_expr_type(source, task[0], budget), budget)
                    if expected.node() != dag_expr_type(target, _result(results, task[0], task[3]), budget).node():
                        raise LibError(LibErrorKind.SHAPE, "instantiated constant image has the wrong type")
                    continue
            if not types.within and inspected._constant_id() >= types.limit:
                raise LibError(LibErrorKind.NO_MATCH, String("missing constant image for declaration ",
                                                            inspected._constant_id(), " part ", constant & 65535))
            results[key] = dag_rebuild_constant(source, target, base, task[0], arguments, budget, task[2])
            continue
        if inspected.kind() == DagTermView.LITERAL:
            if types.within:
                results[key] = task[0]
                continue
            ref literal = inspected.literal()
            if not literal[1]:
                raise LibError(LibErrorKind.UNSUPPORTED, "literal kind has no readable value for its binding correspondence")
            var lit_id = inspected._literal_id()
            var result: DagExpr
            if lit_id in eliminated:
                ref rat = eliminated.get(lit_id).value()
                var q: Rational
                try:
                    q = literal[1].value().rational()
                except e:
                    raise LibError(LibErrorKind.SHAPE, String("reading eliminated rational literal: ", e))
                result = dag_encode_rational(rat, q, budget)
            else:
                var mapped = literals.get(lit_id)
                var kind = mapped.value() if mapped else dag_base_literal_kind(source, target, base, task[0], budget)
                result = dag_literal_at(target, task[2], kind, literal[1].value(), budget)
            var expected = types.translate(source, target, dag_expr_type(source, task[0], budget), budget)
            if expected.node() != dag_expr_type(target, result, budget).node():
                raise LibError(LibErrorKind.SHAPE, "literal binding has the wrong translated carrier")
            results[key] = result
            continue
        if inspected.kind() == DagTermView.LAMBDA or inspected.kind() == DagTermView.LET:
            if not task[4]:
                var opened = dag_open_binder_at(source, task[1], task[0], "x", budget, internal=True)
                var kind = inspected.lambda_()[0] if inspected.kind() == DagTermView.LAMBDA else inspected.let_()
                var fixed = dag_transport_fix(target, task[2], types.translate(source, target, kind, budget), budget)
                var local = dag_view(source, opened[1], budget)
                var environment = len(environments)
                environments.append((task[3], local._local_id(), fixed[1]))
                binders[key] = _Binder(opened[2], fixed[1], environment)
                todo.append((task[0], task[1], task[2], task[3], True))
                todo.append((opened[2], opened[0], fixed[0], environment, False))
                if inspected.kind() == DagTermView.LET:
                    todo.append((dag_let_value(source, task[0], budget), task[1], task[2], task[3], False))
                continue
            var binder = binders.get(key)
            if not binder:
                raise LibError(LibErrorKind.SHAPE, "interpretation binder environment is absent")
            var body = _result(results, binder.value().body, binder.value().environment)
            if inspected.kind() == DagTermView.LAMBDA:
                results[key] = target.lambda_at(task[2], binder.value().variable, body)
            else:
                var value = _result(results, dag_let_value(source, task[0], budget), task[3])
                results[key] = dag_let(target, binder.value().variable, value, body, budget, task[2])
            continue
        if inspected.kind() != DagTermView.APPLY:
            raise LibError(LibErrorKind.UNSUPPORTED, "unsupported interpretation term form")
        var function = inspected.apply()[0]
        _charge(budget, UInt64(len(inspected.apply()[1])))
        var arguments = inspected.apply()[1].copy()
        if not task[4]:
            todo.append((task[0], task[1], task[2], task[3], True))
            todo.append((function, task[1], task[2], task[3], False))
            for argument in arguments:
                _charge(budget)
                todo.append((argument, task[1], task[2], task[3], False))
            continue
        var translated = List[DagExpr](capacity=len(arguments))
        for argument in arguments:
            _charge(budget)
            translated.append(_result(results, argument, task[3]))
        var fn_expr = _result(results, function, task[3])
        if len(translated) > 2 and _arrow_arity(target, fn_expr, budget) == 2:
            var acc = translated[len(translated) - 1]
            for i in range(len(translated) - 2, -1, -1):
                _charge(budget)
                acc = target.apply_at(task[2], fn_expr, [translated[i], acc])
            results[key] = acc
        else:
            results[key] = target.apply_at(task[2], fn_expr, translated)
    return _result(results, term, root_environment)


struct PreparedInterpretation(Movable):
    """Validated IN-1 syntax mappings reusable inside the caller's owning transactions.

    Construct with `prepare_interpretation`. Both endpoint transactions must
    stay innermost, with unchanged signatures. A refusal requires the enclosing
    operation to discard its transactions. Returned handles belong to the target
    transaction, including results that reuse an older node; retain them at its
    commit. No prepared state or unretained result survives scope closure.

    The declaration-name index and image tables are prepared once. Types share a
    memo while the scopes remain valid; term memos are fresh for each operand and
    distinguish binder environments. This object creates no proof authority.
    """
    var _scope: DagInterpretationScope
    var _types: _BaseTypes
    var _constants: Dict[UInt64, _ConstantImage]
    var _literals: Dict[UInt32, DagDeclaration]
    var _eliminated: Dict[UInt32, DagEliminationRational]

    def __init__(out self, scope: DagInterpretationScope, var types: _BaseTypes,
                 var constants: Dict[UInt64, _ConstantImage], var literals: Dict[UInt32, DagDeclaration]):
        """Internal; the factory validates tables before moving them into this object."""
        self._scope = scope
        self._types = types^
        self._constants = constants^
        self._literals = literals^
        self._eliminated = Dict[UInt32, DagEliminationRational]()

    def type_(mut self, source: _DagSession, target: _DagSession, base: Snapshot,
              kind: DagType, mut budget: Budget) raises LibError -> DagType:
        """Translate another type using the checked mappings and the scope's type memo."""
        self._scope.check(source, target, base, budget)
        return dag_scoped_type(target, self._types.translate(source, target, kind, budget), budget)

    def term(mut self, source: _DagSession, target: _DagSession, base: Snapshot,
             term: DagExpr, mut budget: Budget) raises LibError -> DagExpr:
        """Translate a closed operand without rescanning the signature or revalidating image tables."""
        self._scope.check(source, target, base, budget)
        dag_require_closed(source, term, budget)
        var result = _term(source, target, base, term, self._constants, self._literals, self._types, budget,
                           eliminated=self._eliminated)
        dag_require_closed(target, result, budget)
        var expected = self._types.translate(source, target, dag_expr_type(source, term, budget), budget)
        if expected.node() != dag_expr_type(target, result, budget).node():
            raise LibError(LibErrorKind.SHAPE, "translated term has the wrong type")
        return dag_scoped_expression(target, result, budget)

    def scoped_term(mut self, source: _DagSession, target: _DagSession, base: Snapshot,
                    source_frame: DagFrame, target_frame: DagFrame, term: DagExpr,
                    locals: List[Tuple[DagExpr, DagExpr]], mut budget: Budget) raises LibError -> DagExpr:
        """Translate an operand at checked existing frames with an operand-specific local mapping."""
        self._scope.check(source, target, base, budget)
        dag_require_scope(source, source_frame, term, budget)
        var local_keys = Dict[UInt32, Bool]()
        for pair in locals:
            _charge(budget)
            dag_require_scope(source, source_frame, pair[0], budget)
            dag_require_scope(target, target_frame, pair[1], budget)
            var left = dag_view(source, pair[0], budget)
            var right = dag_view(target, pair[1], budget)
            if left.kind() != DagTermView.LOCAL or right.kind() != DagTermView.LOCAL:
                raise LibError(LibErrorKind.SHAPE, "a local correspondence must name fixed locals on both sides")
            if left._local_id() in local_keys:
                raise LibError(LibErrorKind.SHAPE, "a source local has more than one image")
            local_keys[left._local_id()] = True
            var expected = self._types.translate(source, target, dag_expr_type(source, pair[0], budget), budget)
            if expected.node() != dag_expr_type(target, pair[1], budget).node():
                raise LibError(LibErrorKind.SHAPE, "local image has the wrong translated type")
        var result = _term(source, target, base, term, self._constants, self._literals, self._types, budget,
                           source_frame, target_frame, locals, eliminated=self._eliminated)
        dag_require_scope(target, target_frame, result, budget)
        var expected = self._types.translate(source, target, dag_expr_type(source, term, budget), budget)
        if expected.node() != dag_expr_type(target, result, budget).node():
            raise LibError(LibErrorKind.SHAPE, "scoped result has the wrong translated type")
        return dag_scoped_expression(target, result, budget)

    def bind_literal(mut self, source: _DagSession, target: _DagSession, base: Snapshot,
                     source_kind: DagDeclaration, target_kind: DagDeclaration, mut budget: Budget) raises LibError:
        """Register a literal correspondence after the enclosing interpretation validates its conversion laws.

        Both registrations must already exist in the fixed endpoint signatures, so no table is rebuilt.
        """
        self._scope.check(source, target, base, budget)
        var declaration = dag_literal_identity(source, source_kind, budget)
        _ = dag_literal_identity(target, target_kind, budget)
        if declaration < self._types.limit or declaration in self._literals or declaration in self._eliminated:
            raise LibError(LibErrorKind.SHAPE, "a base or duplicate literal image is forbidden")
        self._literals[declaration] = target_kind

    def bind_eliminated_rational(mut self, source: _DagSession, target: _DagSession, base: Snapshot,
                                 source_kind: DagDeclaration, rat: DagEliminationRational,
                                 mut budget: Budget) raises LibError:
        """Register an eliminated exact-rational literal kind whose atoms translate to plain target expressions."""
        self._scope.check(source, target, base, budget)
        var declaration = dag_literal_identity(source, source_kind, budget)
        if declaration < self._types.limit or declaration in self._literals or declaration in self._eliminated:
            raise LibError(LibErrorKind.SHAPE, "a base or duplicate eliminated literal kind is forbidden")
        self._eliminated[declaration] = rat.copy()


def prepare_interpretation(source: _DagSession, target: _DagSession, base: Snapshot,
                               constants: List[Tuple[DagExpr, DagExpr]], mut budget: Budget,
                               type_images: List[DagTypeImage] = List[DagTypeImage](),
                               literal_images: List[Tuple[DagDeclaration, DagDeclaration]] = List[Tuple[DagDeclaration, DagDeclaration]]()
                               ) raises LibError -> DagPreparedInterpretation:
    """Prepare checked syntax mappings once for the enclosing Store operation.

    The caller must have active transactions at both endpoints (one suffices for
    a shared session), and owns their rollback on any refusal. Use `term`,
    `scoped_term` and `type_` before closing either scope. To retain results,
    discard cross-session source readback before committing the target scope.
    """
    var scope = DagInterpretationScope(source, target, base, budget)
    var limit = dag_shared_base(source, target, base, budget)
    var types = _BaseTypes(limit, _names(source, budget))
    types.configure(source, target, type_images, budget)
    var images = Dict[UInt64, _ConstantImage]()
    var literals = Dict[UInt32, DagDeclaration]()
    for pair in literal_images:
        _charge(budget)
        var declaration = dag_literal_identity(source, pair[0], budget)
        _ = dag_literal_identity(target, pair[1], budget)
        if declaration < limit or declaration in literals:
            raise LibError(LibErrorKind.SHAPE, "a base or duplicate literal image is forbidden")
        literals[declaration] = pair[1]
    for pair in constants:
        _charge(budget)
        var input = dag_view(source, pair[0], budget)
        _ = dag_view(target, pair[1], budget)
        if input.kind() != DagTermView.CONSTANT:
            raise LibError(LibErrorKind.SHAPE, "an interpretation image must name a source constant")
        var declaration = input._constant_id()
        var key = dag_constant_key(source, pair[0], budget)
        if declaration < limit or key in images:
            raise LibError(LibErrorKind.SHAPE, "a base or duplicate constant image is forbidden")
        var parameters = List[DagType]()
        var seen = Dict[UInt32, Bool]()
        for argument in input.constant()[1]:
            _charge(budget)
            var parameter = dag_type_view(source, argument, budget)
            if parameter.kind() != DagTypeView.VARIABLE or argument.node() in seen:
                raise LibError(LibErrorKind.SHAPE, "a polymorphic image must name distinct source type variables")
            seen[argument.node()] = True
            parameters.append(types.translate(source, target, argument, budget))
        dag_require_closed(target, pair[1], budget)
        _image_variables(target, pair[1], parameters, budget)
        var expected = types.translate(source, target, dag_expr_type(source, pair[0], budget), budget)
        if expected.node() != dag_expr_type(target, pair[1], budget).node():
            raise LibError(LibErrorKind.SHAPE, "constant image has the wrong translated type")
        images[key] = _ConstantImage(parameters^, pair[1])
    scope.check(source, target, base, budget)
    return DagPreparedInterpretation(scope, types^, images^, literals^)


def _transport_term_target(source: _DagSession, target: _DagSession, base: Snapshot,
                       term: DagExpr, constants: List[Tuple[DagExpr, DagExpr]],
                       mut budget: Budget, type_images: List[DagTypeImage] = List[DagTypeImage](),
                       literal_images: List[Tuple[DagDeclaration, DagDeclaration]] = List[Tuple[DagDeclaration, DagDeclaration]](),
                       readback: Optional[DagTransaction] = None,
                       source_frame: Optional[DagFrame] = None, target_frame: Optional[DagFrame] = None,
                       local_images: List[Tuple[DagExpr, DagExpr]] = List[Tuple[DagExpr, DagExpr]]()
                       ) raises LibError -> DagExpr:
    """Translate closed syntax across explicit sessions over an authenticated common snapshot.

    Source constants outside the base map to closed target expressions of the
    translated type. A polymorphic source image is named at distinct type
    variables; its target image uses the translated variables. Literal images
    name bindings whose conversion-law correspondence the interpretation owner
    must validate. Exact declaration parts, binders and lets are preserved.
    It returns an expression, grants no proof authority, and creates no declarations.
    A target transaction retains only the result; any refusal discards its work.
    DAG visits, mapping entries and lookup work are bounded by the caller's budget.
    """
    _charge(budget)
    var limit = dag_shared_base(source, target, base, budget)
    var scope = target.transaction()
    try:
        var prepared = prepare_interpretation(source, target, base, constants, budget, type_images, literal_images)
        if Bool(source_frame) != Bool(target_frame):
            raise LibError(LibErrorKind.SHAPE, "scoped translation requires both frames")
        var result: DagExpr
        if source_frame:
            result = prepared.scoped_term(source, target, base, source_frame.value(), target_frame.value(), term,
                                          local_images, budget)
        else:
            if len(local_images):
                raise LibError(LibErrorKind.SHAPE, "local images require explicit frames")
            result = prepared.term(source, target, base, term, budget)
        if readback:
            readback.value().discard()
        var retained = scope.commit(exprs=[result])
        return retained.expressions()[0]
    except error:
        try:
            scope.discard()
        except:
            pass
        raise error^


def _transport_type_target(source: _DagSession, target: _DagSession, base: Snapshot,
                       kind: DagType, images: List[DagTypeImage], mut budget: Budget,
                       readback: Optional[DagTransaction] = None) raises LibError -> DagType:
    """Translate an IN-1 type, preserving base declarations, variables and base sorts.

    Constructor images are applied by simultaneous, memoized substitution of
    designated target variables. Unused parameters are allowed. No declaration
    is created; a refusal discards the target transaction.
    """
    var limit = dag_shared_base(source, target, base, budget)
    var scope = target.transaction()
    try:
        var prepared = prepare_interpretation(source, target, base, [], budget, images)
        var result = prepared.type_(source, target, base, kind, budget)
        if readback:
            readback.value().discard()
        var retained = scope.commit(types=[result])
        return retained.types()[0]
    except error:
        try:
            scope.discard()
        except:
            pass
        raise error^


def transport_term(source: _DagSession, target: _DagSession, base: Snapshot,
                       term: DagExpr, constants: List[Tuple[DagExpr, DagExpr]],
                       mut budget: Budget, type_images: List[DagTypeImage] = List[DagTypeImage](),
                       literal_images: List[Tuple[DagDeclaration, DagDeclaration]] = List[Tuple[DagDeclaration, DagDeclaration]]()
                       ) raises LibError -> DagExpr:
    """Translate closed IN-1 syntax across explicitly authenticated sessions and a common base.

    Constant images are closed target terms of the translated type. Name a
    polymorphic source constant at distinct type variables and use their target
    translations in its image. Type images have ordered designated variables.
    Literal images name bindings whose conversion-law correspondence is checked
    by the interpretation owner; this call grants no proof authority.

    Walks charge the caller's budget; checked construction also spends each
    session's allowance. Source readback is discarded and only the target result
    handle is retained. Failure publishes no declarations and discards both
    scopes. In one session a single target scope performs both roles.
    """
    _ = dag_shared_base(source, target, base, budget)
    if dag_same_session(source, target):
        return _transport_term_target(source, target, base, term, constants, budget, type_images, literal_images)
    var readback = Optional(source.transaction())
    try:
        return _transport_term_target(source, target, base, term, constants, budget, type_images, literal_images, readback)
    except error:
        try:
            readback.value().discard()
        except:
            pass
        raise error^


def transport_type(source: _DagSession, target: _DagSession, base: Snapshot,
                       kind: DagType, images: List[DagTypeImage], mut budget: Budget) raises LibError -> DagType:
    """Translate an IN-1 type with simultaneous constructor substitution and base-sort identity.

    Repeated, permuted and unused image parameters are allowed. No declaration
    is created. Source readback is discarded; a failed target scope is discarded
    too. Both caller and session work allowances are enforced.
    """
    _ = dag_shared_base(source, target, base, budget)
    if dag_same_session(source, target):
        return _transport_type_target(source, target, base, kind, images, budget)
    var readback = Optional(source.transaction())
    try:
        return _transport_type_target(source, target, base, kind, images, budget, readback)
    except error:
        try:
            readback.value().discard()
        except:
            pass
        raise error^


def transport_scoped_term(source: _DagSession, target: _DagSession, base: Snapshot,
                              source_frame: DagFrame, target_frame: DagFrame, term: DagExpr,
                              constants: List[Tuple[DagExpr, DagExpr]], locals: List[Tuple[DagExpr, DagExpr]],
                              mut budget: Budget, type_images: List[DagTypeImage] = List[DagTypeImage](),
                              literal_images: List[Tuple[DagDeclaration, DagDeclaration]] = List[Tuple[DagDeclaration, DagDeclaration]]()
                              ) raises LibError -> DagExpr:
    """Translate IN-1 syntax under existing proof frames using checked fixed-local correspondences.

    Both frames, every mapping and the result are owner/lifetime checked. Each
    local must belong to the supplied frame's ancestor chain and have the
    translated type; names are irrelevant. A missing local is refused. Constant
    images remain closed. Binder environments extend the initial local mapping.

    Source readback is discarded before the final target commit. Failure rolls
    back both sides without publishing declarations. The result is syntax usable
    at `target_frame`, and supplies no proof authority.
    """
    _ = dag_shared_base(source, target, base, budget)
    if dag_same_session(source, target):
        return _transport_term_target(source, target, base, term, constants, budget, type_images, literal_images,
                                      source_frame=source_frame, target_frame=target_frame, local_images=locals)
    var readback = Optional(source.transaction())
    try:
        return _transport_term_target(source, target, base, term, constants, budget, type_images, literal_images,
                                      readback, source_frame, target_frame, locals)
    except error:
        try:
            readback.value().discard()
        except:
            pass
        raise error^


comptime DagTypeImage = TypeImage
"""Compatibility alias for `TypeImage`."""
comptime DagPreparedInterpretation = PreparedInterpretation
"""Compatibility alias for `PreparedInterpretation`."""
