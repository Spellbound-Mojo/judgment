"""The guarded bridge targets over the session, including fourteen closed counterexamples (H-4–H-7).

It builds checked expressions and creates no theorem or assumption. The
native operation names and guards are preserved; the model's extended-real embedding is a conservative definition.
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Definition as DagDefinition, Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, forall as dag_forall, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import fresh_name as _fresh
from termbank import Budget
from ._dag_model_carrier import _DagModelCarrier
from ._dag_natives import _DagNatives
from ._dag_classical import _charge


struct _DagBridgeTerms(Copyable, Movable):
    """The model constructors and the recorded native types used by the bridge statements."""

    var natives: _DagNatives
    var scalar: DagType
    var nat: DagType
    var real: DagType
    var complex: DagType
    var ereal: DagType
    var fin: DagExpr
    var dir: DagExpr
    var conditional: DagExpr

    def __init__(out self, d: _DagSession, model: _DagModelCarrier, natives: _DagNatives) raises LibError:
        self.natives = natives.copy()
        self.scalar = model.subset.kind()
        self.nat = natives.type(d, "Nat.nat")
        self.real = natives.type(d, "Real.real")
        self.complex = natives.type(d, "Complex.complex")
        self.ereal = natives.type(d, "Extended_Real.ereal")
        self.fin = model.fin.symbol()
        self.dir = model.dir.symbol()
        self.conditional = d.import_symbol("scalar.model.ite", [self.scalar])

    def native(self, d: _DagSession, name: String, types: List[DagType] = List[DagType](),
               args: List[DagExpr] = List[DagExpr]()) raises LibError -> DagExpr:
        return self.natives.constant(d, name, types, args)

    def zero(self, d: _DagSession, kind: DagType) raises LibError -> DagExpr:
        return self.native(d, "Groups.zero_class.zero", [kind])

    def one(self, d: _DagSession, kind: DagType) raises LibError -> DagExpr:
        return self.native(d, "Groups.one_class.one", [kind])

    def re(self, d: _DagSession, value: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Complex.complex.Re", [], [value])

    def im(self, d: _DagSession, value: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Complex.complex.Im", [], [value])

    def lt(self, d: _DagSession, left: DagExpr, right: DagExpr) raises LibError -> DagExpr:
        return self.native(d, "Orderings.ord_class.less", [self.real], [left, right])


def _bridge_names() -> List[String]:
    return ["plus", "times", "neg", "divide", "natural_power", "exp", "log", "real_log",
            "powr", "sqrt", "real_sqrt", "arcsin", "arccos", "arctan", "real_exp", "real_sin",
            "real_cos", "real_arctan", "real_arcsin", "real_arccos", "tan", "ereal_lt",
            "ereal_plus", "ereal_times", "ereal_inv", "arctan_cut"]


def _has_counterexample(kind: Int) -> Bool:
    match kind:
        case 3 | 4 | 6 | 7 | 8 | 10 | 13 | 18 | 19 | 20 | 22 | 23 | 24 | 25:
            return True
        case _:
            return False


def _dag_bridge_target_names() -> List[String]:
    """The forty target names in declaration order, for explicit native-root selection."""
    var out = List[String]()
    var names = _bridge_names()
    for i in range(len(names)):
        out.append(names[i].copy())
        if _has_counterexample(i):
            out.append(String(names[i], "_counterexample"))
    return out^


def _bridge_operation(d: _DagSession, name: String, args: List[DagExpr]) raises LibError -> DagExpr:
    var constant = d.import_symbol(String("scalar.", name))
    return constant if len(args) == 0 else constant.apply(args)


def _bridge_embed(d: _DagSession, value: DagExpr) raises LibError -> DagExpr:
    return _bridge_operation(d, "model.embed_ereal", [value])


def _bridge_neg(d: _DagSession, s: _DagBridgeTerms, value: DagExpr, kind: DagType) raises LibError -> DagExpr:
    return s.native(d, "Groups.uminus_class.uminus", [kind], [value])


def _dag_bridge_embedding(d: _DagSession, s: _DagBridgeTerms, mut budget: Budget) raises LibError -> DagDefinition:
    """Define the native extended-real embedding, in the caller's transaction."""
    _charge(budget)
    var fixed = d.fix(d.base(), _fresh(d, "scalar.bridge.ereal"), s.ereal)
    var x = fixed[1]
    var infinity = s.native(d, "Extended_Nat.infinity_class.infinity", [s.ereal])
    var coordinate = s.native(d, "Extended_Real.real_of_ereal", [], [x])
    var real_value = s.native(d, "Real_Vector_Spaces.of_real", [s.complex], [coordinate])
    var one = s.one(d, s.complex)
    var body = s.conditional.apply([x == infinity, s.dir(one), s.conditional.apply([
        x == _bridge_neg(d, s, infinity, s.ereal), s.dir(_bridge_neg(d, s, one, s.complex)), s.fin(real_value)])])
    return d.define("scalar.model.embed_ereal", dag_lambda(x, body))


def _bridge_arguments(s: _DagBridgeTerms, kind: Int) -> List[DagType]:
    match kind:
        case 21 | 22 | 23:
            return [s.ereal, s.ereal]
        case 24:
            return [s.ereal]
        case 7 | 10 | 14 | 15 | 16 | 17 | 18 | 19:
            return [s.real]
        case 4:
            return [s.complex, s.nat]
        case 0 | 1 | 3 | 8:
            return [s.complex, s.complex]
        case _:
            return [s.complex]


def _bridge_parts(d: _DagSession, s: _DagBridgeTerms, kind: Int, args: List[DagExpr]) raises LibError -> Tuple[DagExpr, DagExpr, DagExpr]:
    var guard = d.true_()
    var kind_type = _bridge_arguments(s, kind)[0]
    var z = args[0]
    var zero = s.zero(d, kind_type)
    var one = s.one(d, kind_type)
    var left: DagExpr
    var right: DagExpr
    if kind == 25:
        guard = ((s.re(d, z) == s.zero(d, s.real)) & s.lt(d, s.one(d, s.real), s.im(d, z)))
        left = _bridge_operation(d, "arctan", [s.fin(z)])
        var native = s.native(d, "Complex_Transcendental.Arctan", [], [z])
        var pi = s.native(d, "Real_Vector_Spaces.of_real", [s.complex], [s.native(d, "Transcendental.pi", [], [])])
        right = s.fin(s.native(d, "Groups.plus_class.plus", [s.complex], [native, pi]))
        return (guard, left, right)
    if kind >= 21:
        var e = kind_type
        var inf = s.native(d, "Extended_Nat.infinity_class.infinity", [e], [])
        var minus_inf = _bridge_neg(d, s, inf, kind_type)
        var ez = _bridge_embed(d, z)
        if kind == 24:
            guard = (~(z == zero))
            left = _bridge_embed(d, s.native(d, "Fields.inverse_class.inverse", [e], [z]))
            right = _bridge_operation(d, "inv", [ez])
        else:
            var w = args[1]
            var ew = _bridge_embed(d, w)
            if kind == 21:
                left = s.native(d, "Orderings.ord_class.less", [e], [z, w])
                right = _bridge_operation(d, "lt", [ez, ew])
            elif kind == 22:
                guard = (~(((z == inf) & (w == minus_inf)) | ((z == minus_inf) & (w == inf))))
                left = _bridge_embed(d, s.native(d, "Groups.plus_class.plus", [e], [z, w]))
                right = _bridge_operation(d, "plus", [ez, ew])
            else:
                var z_inf = ((z == inf) | (z == minus_inf))
                var w_inf = ((w == inf) | (w == minus_inf))
                guard = (~(((z == zero) & w_inf) | ((w == zero) & z_inf)))
                left = _bridge_embed(d, s.native(d, "Groups.times_class.times", [e], [z, w]))
                right = _bridge_operation(d, "times", [ez, ew])
        return (guard, left, right)
    var complex_z = s.native(d, "Real_Vector_Spaces.of_real", [s.complex], [z]) if kind_type.node() == s.real.node() else z
    var fz = s.fin(complex_z)
    match kind:
        case 0 | 1:
            var operation = "plus" if kind == 0 else "times"
            left = _bridge_operation(d, operation, [fz, s.fin(args[1])])
            right = s.fin(s.native(d, String("Groups.", operation, "_class.", operation), [s.complex], args))
        case 2:
            left = _bridge_operation(d, "neg", [fz])
            right = s.fin(_bridge_neg(d, s, z, kind_type))
        case 3:
            guard = (~(args[1] == zero))
            left = _bridge_operation(d, "times", [fz, _bridge_operation(d, "inv", [s.fin(args[1])])])
            right = s.fin(s.native(d, "Rings.divide_class.divide", [s.complex], args))
        case 4:
            var n = args[1]
            guard = ((~(z == zero)) | s.native(d, "Orderings.ord_class.less_eq", [s.nat], [s.one(d, s.nat), n]))
            left = _bridge_operation(d, "pow", [fz, s.fin(s.native(d, "Nat.semiring_1_class.of_nat", [s.complex], [n]))])
            right = s.fin(s.native(d, "Power.power_class.power", [s.complex], args))
        case 8:
            guard = ((~(z == zero)) | s.lt(d, s.zero(d, s.real), s.re(d, args[1])))
            left = _bridge_operation(d, "pow", [fz, s.fin(args[1])])
            right = s.fin(s.native(d, "Transcendental.powr", [s.complex], args))
        case _:
            var operation: String
            match kind:
                case 5 | 14:
                    operation = "exp"
                case 6 | 7:
                    operation = "log"
                case 9 | 10:
                    operation = "sqrt"
                case 11 | 18:
                    operation = "arcsin"
                case 12 | 19:
                    operation = "arccos"
                case 13 | 17:
                    operation = "arctan"
                case 15:
                    operation = "sin"
                case 16:
                    operation = "cos"
                case _:
                    operation = "tan"
            var native: DagExpr
            match kind:
                case 9:
                    native = s.native(d, "Complex.csqrt", [], [z])
                case 11 | 12 | 13:
                    var name = "Arcsin" if kind == 11 else "Arccos" if kind == 12 else "Arctan"
                    native = s.native(d, String("Complex_Transcendental.", name), [], [z])
                case 10:
                    native = s.native(d, "NthRoot.sqrt", [], [z])
                case _:
                    var name = "ln_class.ln" if operation == "log" else operation
                    var types: List[DagType] = [] if kind == 17 or kind == 18 or kind == 19 else [kind_type]
                    native = s.native(d, String("Transcendental.", name), types, [z])
            if kind_type.node() == s.real.node():
                native = s.native(d, "Real_Vector_Spaces.of_real", [s.complex], [native])
            left = _bridge_operation(d, operation, [fz])
            right = s.fin(native)
            match kind:
                case 6:
                    guard = (~(z == zero))
                case 7:
                    guard = s.lt(d, zero, z)
                case 10:
                    guard = s.native(d, "Orderings.ord_class.less_eq", [s.real], [zero, z])
                case 13:
                    var imaginary = s.native(d, "Complex.imaginary_unit", [], [])
                    guard = (((~(s.re(d, z) == s.zero(d, s.real))) | s.lt(d, s.im(d, z), s.one(d, s.real))) & (~(z == _bridge_neg(d, s, imaginary, s.complex))))
                case 18 | 19:
                    guard = (s.native(d, "Orderings.ord_class.less_eq", [s.real], [_bridge_neg(d, s, one, kind_type), z]) & s.native(d, "Orderings.ord_class.less_eq", [s.real], [z, one]))
                case 20:
                    guard = (~(s.native(d, "Transcendental.cos", [s.complex], [z]) == zero))
    return (guard, left, right)


def _bridge_sample(d: _DagSession, s: _DagBridgeTerms, kind: Int) raises LibError -> List[DagExpr]:
    var zero = s.zero(d, s.complex)
    var one = s.one(d, s.complex)
    if kind == 25:
        return [zero]
    if kind == 3:
        return [one, zero]
    if kind == 4:
        return [zero, s.zero(d, s.nat)]
    if kind == 6:
        return [zero]
    if kind == 7:
        return [s.zero(d, s.real)]
    if kind == 8:
        return [zero, zero]
    if kind == 10:
        return [_bridge_neg(d, s, s.one(d, s.real), s.real)]
    if kind == 13:
        var imaginary = s.native(d, "Complex.imaginary_unit", [], [])
        return [s.native(d, "Groups.plus_class.plus", [s.complex], [imaginary, imaginary])]
    if kind == 18 or kind == 19:
        var rone = s.one(d, s.real)
        return [s.native(d, "Groups.plus_class.plus", [s.real], [rone, rone])]
    if kind == 20:
        var pi = s.native(d, "Transcendental.pi", [], [])
        var two = s.native(d, "Groups.plus_class.plus", [s.complex], [one, one])
        return [s.native(d, "Rings.divide_class.divide", [s.complex], [s.native(d, "Real_Vector_Spaces.of_real", [s.complex], [pi]), two])]
    if kind >= 22:
        var e = s.ereal
        var inf = s.native(d, "Extended_Nat.infinity_class.infinity", [e], [])
        if kind == 22:
            return [inf, _bridge_neg(d, s, inf, s.ereal)]
        if kind == 23:
            return [s.zero(d, e), inf]
        return [s.zero(d, e)]
    return []


def _dag_bridge_targets(d: _DagSession, s: _DagBridgeTerms,
                        mut budget: Budget) raises LibError -> List[Tuple[String, DagExpr]]:
    """Construct the twenty-six guarded bridges and fourteen failed-guard counterexamples, in their fixed order."""
    var result = List[Tuple[String, DagExpr]]()
    var names = _bridge_names()
    for i in range(len(names)):
        _charge(budget)
        var frame = d.base()
        var variables = List[DagExpr]()
        var args = List[DagExpr]()
        for kind in _bridge_arguments(s, i):
            var fixed = d.fix(frame, _fresh(d, "scalar.bridge.argument"), kind)
            frame = fixed[0]
            variables.append(fixed[1])
            args.append(fixed[1])
        var parts = _bridge_parts(d, s, i, args)
        var equation = parts[1] == parts[2]
        var guarded = equation if parts[0].node() == d.true_().node() else dag_implies(parts[0], equation)
        for at in range(len(variables) - 1, -1, -1):
            _charge(budget)
            guarded = dag_forall(variables[at], guarded)
        result.append((names[i].copy(), guarded))
        var sample = _bridge_sample(d, s, i)
        if len(sample):
            parts = _bridge_parts(d, s, i, sample)
            result.append((String(names[i], "_counterexample"), (~parts[0]) & (~(parts[1] == parts[2]))))
    return result^
