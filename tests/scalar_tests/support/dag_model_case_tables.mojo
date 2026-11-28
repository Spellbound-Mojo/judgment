"""H-2's constructor case tables over a session holding the model (Scalar X8.1), shared by `test_dag_model_cases`
(statement-only basis facts) and the `sum_swap` checked-library case (the whole rechecked version).

Each group checks its cases through `ModelCases.check`, in the session's open transaction; `case_tables` runs them
all and asserts that the cases rest on exactly `ModelCases.axioms`.
"""
from std.testing import assert_equal, assert_true
from std.time import perf_counter_ns

from judgment_shell import (
    Expr, Frame, LibErrorKind, Session, Step, TermView,
    apply_equalities, contradiction, decide_proposition, fresh_name, move_to, not_intro, read_equality, reflexivity,
    view_at,
)
from termbank import Budget
from scalar_tests.support.dag_model_cases import ModelCases, reduce_case
from scalar_tests.support.elementary_formulas import finite_formulas, formula_names, render
from scalar_tests.support.model_reference import (
    model_add_codes, model_exp_codes, model_multiply_codes, model_names, model_power_codes, model_rows,
)


def projections(d: Session, cases: ModelCases) raises:
    var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
    var frame = z[0]
    for kind in [0, 2, 3]:
        var p = cases.projections(d, frame, kind, z[1])
        var value = z[1] if kind < 2 else cases.czero(d)
        assert_true(p[0].right.same_as(cases.tag(d, kind)), String("constructor ", kind, "'s tag"))
        assert_true(p[1].right.same_as(value), String("constructor ", kind, "'s value"))
        assert_true(p[0].proof.statement().same_as(p[0].left == p[0].right), String("constructor ", kind, " fst"))
        assert_true(p[1].proof.statement().same_as(p[1].left == p[1].right), String("constructor ", kind, " snd"))
    var units = cases.axis_units(d, frame)
    var one = cases.native(d, "Groups.one_class.one", [cases.complex])
    var imag = cases.native(d, "Complex.imaginary_unit")
    var axes: List[Expr] = [one, cases.native(d, "Groups.uminus_class.uminus", [cases.complex], [one]), imag,
                cases.native(d, "Groups.uminus_class.uminus", [cases.complex], [imag])]
    for i in range(4):
        var p = cases.projections(d, frame, 1, axes[i], units[i])
        assert_true(p[0].right.same_as(cases.tag(d, 1)) and p[1].right.same_as(axes[i]), String("Dir at axis ", i))
    # The support's own guard: it builds no directed projection without a norm-one proof.
    var refused = String("none")
    try:
        _ = cases.projections(d, frame, 1, z[1])
    except e:
        refused = String(e.kind)
    assert_equal(refused, String(LibErrorKind.SHAPE), "a directed projection without a norm-one proof")
    refused = String("none")
    try:
        _ = cases.projections(d, frame, 1, z[1], d.truth(frame))
    except e:
        refused = String(e.kind)
    assert_equal(refused, String(LibErrorKind.KERNEL), "a directed projection with irrelevant evidence")
    print("dag model cases: projections of Fin, Dir at the four axes, ComplexInfinity and Indeterminate;"
          + " Dir without its norm refused")


def tags(d: Session, cases: ModelCases) raises:
    var facts = cases.tag_facts(d, d.base())
    assert_equal(len(facts), 12, "six distinctions in each order")
    var count = 0
    for a in range(4):
        for b in range(a + 1, 4):
            var ta = cases.tag(d, a)
            var tb = cases.tag(d, b)
            assert_true(facts[count].statement().same_as(~(ta == tb)), String("tag ", a, " ≠ tag ", b))
            assert_true(facts[6 + count].statement().same_as(~(tb == ta)), String("tag ", b, " ≠ tag ", a))
            count += 1
    print("dag model cases: the four tags are pairwise distinct")


def basic(d: Session, mut cases: ModelCases) raises:
    # `plus` and `times` of two finite values; the six constants.
    var budget = Budget(UInt64.MAX)
    var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
    var w = d.fix(z[0], fresh_name(d, "w"), cases.complex)
    var c = w[0]
    var equations = cases.projections(d, c, 0, z[1])
    equations.extend(cases.projections(d, c, 0, w[1]))
    var facts = cases.tag_facts(d, c)
    var args: List[Expr] = [cases.constructor(0, z[1]), cases.constructor(0, w[1])]
    for name in [String("plus"), String("times")]:
        var native = "Groups.plus_class.plus" if name == "plus" else "Groups.times_class.times"
        var expected = cases.constructor(0, cases.native(d, native, [cases.complex], [z[1], w[1]]))
        _ = cases.check(d, c, name, args, expected, equations, facts, budget)
    var names: List[String] = ["zero", "one", "imag", "cinf", "indet", "pi"]
    var pi = cases.native(d, "Real_Vector_Spaces.of_real", [cases.complex], [cases.native(d, "Transcendental.pi")])
    var values: List[Expr] = [cases.constructor(0, cases.czero(d)),
                  cases.constructor(0, cases.native(d, "Groups.one_class.one", [cases.complex])),
                  cases.constructor(0, cases.native(d, "Complex.imaginary_unit")), cases.constructor(2, z[1]),
                  cases.constructor(3, z[1]), cases.constructor(0, pi)]
    for i in range(len(names)):
        _ = cases.check(d, d.base(), names[i], [], values[i], [], [], budget)
    # A conditional whose condition the facts do not decide stays: `neg` of an unclassified value is its definition's
    # body there, a `scalar.model.ite` over the value's tag.
    var x = d.fix(d.base(), fresh_name(d, "x"), cases.scalar)
    var symbol = d.import_symbol("scalar.neg")
    var unfolded = apply_equalities(d, x[0], read_equality(move_to(d, d.definition_equation(symbol), x[0])),
                                    [reflexivity(d, x[0], x[1])], budget)
    var unknown = reduce_case(d, x[0], cases.natives, "neg", [x[1]], [], cases.tag_facts(d, x[0]), budget)
    assert_true(unknown.right.same_as(unfolded.right), String("neg x unreduced: ", unknown.right.format()))
    var body = view_at(d, x[0], unknown.right, budget)
    assert_true(body.kind() == TermView.APPLY, "neg x is an application")
    var head = view_at(d, x[0], body.apply()[0], budget)
    assert_true(head.kind() == TermView.CONSTANT and head.constant_name(budget) == "scalar.model.ite",
                "neg x is a conditional")
    print("dag model cases: plus and times of finite values; the six constants; an undecided condition stays")


def _assume(d: Session, mut frame: Frame, proposition: Expr) raises -> Step:
    # Assume `proposition` under `frame`, which becomes the assumption's frame; its hypothesis.
    frame = d.assume(frame, proposition)
    return d.hypothesis(frame)


def _unit(d: Session, cases: ModelCases, mut frame: Frame, z: Expr) raises -> Step:
    # `‖z‖ = 1`, assumed.
    return _assume(d, frame, cases.unit(d, z))


def _complex(d: Session, cases: ModelCases, name: String, args: List[Expr]) raises -> Expr:
    return cases.native(d, name, [cases.complex], args)


def unary(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # neg, inv, dinf, log, finite, real, re, im and exp over zero, a nonzero finite value, Dir, ComplexInfinity and
    # Indeterminate.
    var zero = cases.czero(d)
    var one = cases.native(d, "Groups.one_class.one", [cases.complex])
    var count = 0
    for cls in range(5):
        var kind = 0 if cls < 2 else cls - 1
        var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
        var zv = zero if cls == 0 else z[1]
        var c = z[0]
        var facts = cases.tag_facts(d, c)
        var unit = Optional[Step]()
        if kind == 1:
            unit = _unit(d, cases, c, zv)
        if cls == 1:
            facts.append(_assume(d, c, ~(zv == zero)))
        var x = cases.constructor(kind, zv)
        var equations = cases.projections(d, c, kind, zv, unit)
        var negative = cases.constructor(0, cases.neg(d, zv)) if kind == 0 else cases.constructor(
            1, cases.neg(d, zv)) if kind == 1 else x
        var inverse = cases.constructor(2, zv) if cls == 0 else cases.constructor(
            0, _complex(d, cases, "Fields.inverse_class.inverse", [zv])) if cls == 1 else cases.constructor(
            3, zv) if kind == 3 else cases.constructor(0, zero)
        var direction = cases.constructor(1, cases.phase(d, zv)) if cls == 1 else cases.constructor(3, zv)
        var logarithm = cases.constructor(1, cases.neg(d, one)) if cls == 0 else cases.constructor(
            0, _complex(d, cases, "Transcendental.ln_class.ln", [zv])) if cls == 1 else cases.constructor(
            3, zv) if kind == 3 else cases.constructor(1, one)
        var truth = d.true_() if kind == 0 else d.false_()
        var real = (cases.im(d, zv) == cases.native(d, "Groups.zero_class.zero", [cases.real])) if kind == 0 else d.false_()
        var names: List[String] = ["neg", "inv", "dinf", "log", "finite", "real"]
        var values: List[Expr] = [negative, inverse, direction, logarithm, truth, real]
        for imaginary in [False, True]:
            var coordinate = cases.im(d, zv) if imaginary else cases.re(d, zv)
            names.append("im" if imaginary else "re")
            values.append(cases.constructor(0, cases.native(d, "Real_Vector_Spaces.of_real", [cases.complex],
                                                            [coordinate])) if kind == 0 else cases.constructor(3, zv))
        if kind != 1:
            names.append("exp")
            values.append(cases.constructor(0, _complex(d, cases, "Transcendental.exp", [zv])) if kind == 0
                          else cases.constructor(3, zv))
        for i in range(len(names)):
            _ = cases.check(d, c, names[i], [x], values[i], equations, facts, budget)
            count += 1
    print("dag model cases:", count, "unary cases")


def arithmetic(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # plus and times over zero, a nonzero finite value, Dir, ComplexInfinity and Indeterminate on each side; two
    # directions equal or not.
    var sums = model_add_codes()
    var products = model_multiply_codes()
    var zero = cases.czero(d)
    var count = 0
    for left in range(5):
        for right in range(5):
            var lk = 0 if left < 2 else left - 1
            var rk = 0 if right < 2 else right - 1
            for equal in range(2 if lk == 1 and rk == 1 else 1):
                var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
                var w = d.fix(z[0], fresh_name(d, "w"), cases.complex)
                var zv = zero if left == 0 else z[1]
                var wv = zero if right == 0 else w[1]
                var values: List[Expr] = [zv, wv]
                var kinds: List[Int] = [lk, rk]
                var classes: List[Int] = [left, right]
                var units = List[Optional[Step]]()
                var c = w[0]
                var facts = cases.tag_facts(d, c)
                for i in range(2):
                    var unit = Optional[Step]()
                    if kinds[i] == 1:
                        unit = _unit(d, cases, c, values[i])
                    if classes[i] == 1:
                        facts.append(_assume(d, c, ~(values[i] == zero)))
                    units.append(unit)
                if lk == 1 and rk == 1:
                    var condition = zv == wv
                    facts.append(_assume(d, c, condition if equal == 0 else ~condition))
                var equations = cases.projections(d, c, lk, zv, units[0])
                equations.extend(cases.projections(d, c, rk, wv, units[1]))
                var x = cases.constructor(lk, zv)
                var y = cases.constructor(rk, wv)
                var scode = sums[left][right]
                var sum = cases.constructor(3, zv)
                if scode == 1:
                    sum = cases.constructor(2, zv)
                elif scode == 2:
                    sum = cases.constructor(0, _complex(d, cases, "Groups.plus_class.plus", [zv, wv]))
                elif scode == 3 or (scode == 5 and equal == 0):
                    sum = x
                elif scode == 4:
                    sum = y
                _ = cases.check(d, c, "plus", [x, y], sum, equations, facts, budget)
                var pcode = products[left][right]
                var product = cases.constructor(3, zv)
                if pcode == 1:
                    product = cases.constructor(2, zv)
                elif pcode == 2:
                    product = cases.constructor(0, _complex(d, cases, "Groups.times_class.times", [zv, wv]))
                elif pcode == 3:
                    var a = cases.phase(d, zv) if lk == 0 else zv
                    var b = cases.phase(d, wv) if rk == 0 else wv
                    product = cases.constructor(1, _complex(d, cases, "Groups.times_class.times", [a, b]))
                _ = cases.check(d, c, "times", [x, y], product, equations, facts, budget)
                count += 2
    print("dag model cases:", count, "arithmetic cases")


def exponential(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # exp of Dir z by the signs of Re z and Im z.
    var codes = model_exp_codes()
    var rzero = cases.native(d, "Groups.zero_class.zero", [cases.real])
    for branch in range(4):
        var z = d.fix(d.base(), fresh_name(d, "direction"), cases.complex)
        var c = z[0]
        var unit = _unit(d, cases, c, z[1])
        var facts = cases.tag_facts(d, c)
        var conditions: List[Expr] = [cases.lt(d, cases.re(d, z[1]), rzero), cases.lt(d, rzero, cases.re(d, z[1])),
                                         cases.im(d, z[1]) == rzero]
        var signs: List[Bool] = [branch == 0, branch == 1 or branch == 2, branch == 1]
        for i in range(3):
            if i == 2 and (branch == 0 or branch == 3):
                continue
            facts.append(_assume(d, c, conditions[i] if signs[i] else ~conditions[i]))
        var equations = cases.projections(d, c, 1, z[1], unit)
        var code = codes[branch]
        var expected = cases.constructor(3, z[1]) if code == 0 else cases.constructor(2, z[1]) if code == 1 else (
            cases.constructor(0, cases.czero(d)) if code == 2 else cases.constructor(
                1, cases.native(d, "Groups.one_class.one", [cases.complex])))
        _ = cases.check(d, c, "exp", [cases.constructor(1, z[1])], expected, equations, facts, budget)
    print("dag model cases: 4 exponential cases")


def power(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # pow over the base classes zero, an ordinary nonzero finite value, one, an ordinary Dir, Dir(1), ComplexInfinity
    # and Indeterminate, and the exponent classes finite, an ordinary Dir, Dir(1), ComplexInfinity and Indeterminate,
    # with the growth's signs where they matter.
    var codes = model_power_codes()
    var zero = cases.czero(d)
    var one = cases.native(d, "Groups.one_class.one", [cases.complex])
    var rzero = cases.native(d, "Groups.zero_class.zero", [cases.real])
    var count = 0
    for base in range(7):
        for exponent in range(5):
            var lk = 0 if base < 3 else 1 if base < 5 else base - 3
            var rk = 0 if exponent == 0 else 1 if exponent < 3 else exponent - 1
            var needs_sign = lk != 3 and rk < 2 and not (lk == 0 and base != 0 and rk == 0) and not (
                base == 2 and rk == 1)
            for branch in range(4 if needs_sign else 1):
                # A +infinity exponent fixes Re(w)>0, but for a nonzero finite base the sign is that of w*Ln(z),
                # which is free.
                if exponent == 2 and base != 1 and branch != 1 and needs_sign:
                    continue
                var z = d.fix(d.base(), fresh_name(d, "base"), cases.complex)
                var w = d.fix(z[0], fresh_name(d, "exponent"), cases.complex)
                var zv = zero if base == 0 else z[1]
                var wv = w[1]
                var c = w[0]
                var facts = cases.tag_facts(d, c)
                var units = List[Optional[Step]]()
                var values: List[Expr] = [zv, wv]
                var kinds: List[Int] = [lk, rk]
                for i in range(2):
                    var unit = Optional[Step]()
                    if kinds[i] == 1:
                        unit = _unit(d, cases, c, values[i])
                    units.append(unit)
                if base == 1 or base == 2:
                    facts.append(_assume(d, c, ~(zv == zero)))
                if base >= 1 and base <= 4:
                    var condition = zv == one
                    facts.append(_assume(d, c, condition if base == 2 or base == 4 else ~condition))
                if rk == 1:
                    var condition = wv == one
                    facts.append(_assume(d, c, condition if exponent == 2 else ~condition))
                if needs_sign:
                    var growth = wv
                    if base == 1 and rk == 1:
                        growth = _complex(d, cases, "Groups.times_class.times",
                                          [wv, _complex(d, cases, "Transcendental.ln_class.ln", [zv])])
                    var negative = cases.lt(d, cases.re(d, growth), rzero)
                    var positive = cases.lt(d, rzero, cases.re(d, growth))
                    var stationary = cases.im(d, growth) == rzero
                    var guards: List[Expr] = [negative, positive, stationary]
                    var truth: List[Bool] = [branch == 0, branch == 1 or branch == 2, branch == 1]
                    for i in range(3):
                        if i == 2 and (branch == 0 or branch == 3):
                            continue
                        facts.append(_assume(d, c, guards[i] if truth[i] else ~guards[i]))
                var equations = cases.projections(d, c, lk, zv, units[0])
                equations.extend(cases.projections(d, c, rk, wv, units[1]))
                var x = cases.constructor(lk, zv)
                var y = cases.constructor(rk, wv)
                var code = codes[base][exponent][branch]
                var expected = cases.constructor(3, zv) if code == 0 else cases.constructor(2, zv) if code == 1 else (
                    cases.constructor(0, zero) if code == 2 else cases.constructor(1, one))
                if code == 4 or code == 5:
                    var value = _complex(d, cases, "Transcendental.powr", [zv, wv])
                    expected = cases.constructor(0 if code == 4 else 1, value)
                _ = cases.check(d, c, "pow", [x, y], expected, equations, facts, budget)
                count += 1
    print("dag model cases:", count, "power cases")


def order(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # lt and le over Fin z, Dir(1), Dir(-1), every other unit Dir, ComplexInfinity and Indeterminate on each side.
    var axes = cases.axes(d)
    var one = axes[0]
    var minus_one = axes[1]
    var zero = cases.czero(d)
    var rzero = cases.native(d, "Groups.zero_class.zero", [cases.real])
    var yes = d.true_()
    var no = d.false_()
    var count = 0
    for a in range(6):
        for b in range(6):
            var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
            var w = d.fix(z[0], fresh_name(d, "w"), cases.complex)
            var classes: List[Int] = [a, b]
            var locals: List[Expr] = [z[1], w[1]]
            var values = List[Expr]()
            var kinds = List[Int]()
            var units = List[Optional[Step]]()
            var c = w[0]
            var facts = cases.tag_facts(d, c)
            facts.extend(cases.axis_facts(d, c))
            var axis_units = cases.axis_units(d, c)
            for i in range(2):
                var cls = classes[i]
                kinds.append(0 if cls == 0 else 1 if cls < 4 else cls - 2)
                var value = one if cls == 1 else minus_one if cls == 2 else locals[i] if cls < 4 else zero
                values.append(value)
                var unit = Optional[Step]()
                if cls == 1 or cls == 2:
                    unit = axis_units[cls - 1]
                if cls == 3:
                    unit = _unit(d, cases, c, value)
                    for axis in [one, minus_one]:
                        var proof = _assume(d, c, ~(value == axis))
                        facts.append(proof)
                        var reverse = d.assume(c, axis == value)
                        var falsehood = contradiction(d, move_to(d, proof, reverse), d.eq_sym(d.hypothesis(reverse)))
                        facts.append(not_intro(d, reverse, falsehood))
                units.append(unit)
            var x = cases.constructor(kinds[0], values[0])
            var y = cases.constructor(kinds[1], values[1])
            var left = cases.projections(d, c, kinds[0], values[0], units[0])
            var right = cases.projections(d, c, kinds[1], values[1], units[1])
            var select = 0 if kinds[0] != kinds[1] else 1
            var distinct = decide_proposition(d, c, left[select].right == right[select].right, facts, budget)
            if distinct and not distinct.value().positive:
                facts.append(cases.distinct(d, c, x, y, left[select], right[select], distinct.value().proof,
                                            select == 1))
            var equations = left.copy()
            equations.extend(right.copy())
            var rx = cases.im(d, values[0]) == rzero
            var ry = cases.im(d, values[1]) == rzero
            var expected = no
            if a == 0 and b == 0:
                expected = (rx & ry) & cases.lt(d, cases.re(d, values[0]), cases.re(d, values[1]))
            elif a == 0 and b == 1:
                expected = rx
            elif a == 2 and b == 0:
                expected = ry
            elif a == 2 and b == 1:
                expected = yes
            _ = cases.check(d, c, "lt", [x, y], expected, equations, facts, budget)
            if a == 0 and b == 0:
                expected = expected | (rx & (x == y))
            elif (a == 1 or a == 2) and a == b:
                expected = yes
            _ = cases.check(d, c, "le", [x, y], expected, equations, facts, budget)
            count += 2
    print("dag model cases:", count, "order cases")


def _expected_value(d: Session, code: Int) raises -> Expr:
    # A table code's value over the model's operations.
    var zero = d.import_symbol("scalar.zero")
    var one = d.import_symbol("scalar.one")
    var imag = d.import_symbol("scalar.imag")
    var neg = d.import_symbol("scalar.neg")
    var times = d.import_symbol("scalar.times")
    if code == 0 or code == 1:
        return d.import_symbol("scalar.indet" if code == 0 else "scalar.cinf")
    if code == 2:
        return zero
    if code == 3:
        return one
    if code == 4:
        return neg.apply([one])
    if code == 5:
        return imag
    if code == 6:
        return neg.apply([imag])
    if code < 11:
        var x = one if code < 9 else imag
        if code == 8 or code == 10:
            x = neg.apply([x])
        return d.import_symbol("scalar.dinf").apply([x])
    var two = d.import_symbol("scalar.plus").apply([one, one])
    var half = d.import_symbol("scalar.inv").apply([two])
    var half_pi = times.apply([d.import_symbol("scalar.pi"), half])
    var result = times.apply([imag, half_pi]) if code >= 13 else half_pi
    return neg.apply([result]) if code == 12 or code == 14 else result


def elementary(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # The 24 elementary functions off the finite class: Dir at the four axes, Dir in each open quadrant,
    # ComplexInfinity and Indeterminate, against the generated reference rows.
    var names = model_names()
    var rows = model_rows()
    var zero = cases.czero(d)
    var axes = cases.axes(d)
    var rzero = cases.native(d, "Groups.zero_class.zero", [cases.real])
    var count = 0
    for column in range(10):
        var z = d.fix(d.base(), fresh_name(d, "direction"), cases.complex)
        var zv = axes[column] if column < 4 else z[1]
        var c = z[0] if column >= 4 and column < 8 else d.base()
        var kind = 1 if column < 8 else 2 if column == 8 else 3
        var unit = Optional[Step]()
        var facts = cases.tag_facts(d, c)
        facts.extend(cases.axis_facts(d, c))
        if column < 4:
            unit = cases.axis_units(d, c)[column]
        elif column < 8:
            unit = _unit(d, cases, c, zv)
            for axis in axes:
                facts.append(_assume(d, c, ~(zv == axis)))
            for imaginary in [False, True]:
                var positive = column < 6 if imaginary else column == 4 or column == 7
                var coordinate = cases.im(d, zv) if imaginary else cases.re(d, zv)
                var guard = cases.lt(d, rzero, coordinate)
                facts.append(_assume(d, c, guard if positive else ~guard))
        else:
            zv = zero
        var x = cases.constructor(kind, zv)
        var equations = cases.projections(d, c, kind, zv, unit)
        for i in range(len(names)):
            var expected = _expected_value(d, rows[i][column]) if column < 9 else cases.constructor(3, zv)
            _ = cases.check(d, c, names[i], [x], expected, equations, facts, budget)
            count += 1
    print("dag model cases:", count, "elementary cases off the finite class")


def finite_formula(d: Session, mut cases: ModelCases, mut budget: Budget) raises:
    # Each elementary function at Fin z reduces to its formula of Definition F-1 (the independent transcription).
    var names = formula_names()
    var formulas = finite_formulas()
    var z = d.fix(d.base(), fresh_name(d, "z"), cases.complex)
    var x = cases.constructor(0, z[1])
    var equations = cases.projections(d, z[0], 0, z[1])
    var facts = cases.tag_facts(d, z[0])
    for i in range(len(names)):
        var reduced = reduce_case(d, z[0], cases.natives, names[i], [x], equations, facts, budget)
        var actual = render(d, z[0], reduced.right, z[1], cases.scalar, cases.complex, budget)
        assert_equal(actual, formulas[i].replace("bvar#0", "Fin(bvar#0)"), String("finite formula: ", names[i]))
        _ = cases.check(d, z[0], names[i], [x], reduced.right, equations, facts, budget)
    print("dag model cases: the 24 finite formulas of Definition F-1")


def case_tables(d: Session, mut cases: ModelCases) raises:
    """Every group, in the transaction that built the model: projections, tags, the basic cases, the finite formulas
    and the unary, arithmetic, exponential, order, elementary and power tables; then that the cases rest on exactly
    `cases.axioms`. Prints the groups' session work and wall time."""
    projections(d, cases)
    tags(d, cases)
    basic(d, cases)
    var budget = Budget(UInt64.MAX)
    var started = perf_counter_ns()
    var work = d.work_remaining()
    finite_formula(d, cases, budget)
    unary(d, cases, budget)
    arithmetic(d, cases, budget)
    exponential(d, cases, budget)
    order(d, cases, budget)
    elementary(d, cases, budget)
    power(d, cases, budget)
    var exact = len(cases.used) == len(cases.axioms)
    for axiom in cases.axioms:
        exact = exact and axiom in cases.used
    assert_true(exact, String("the cases rest on exactly the basis facts' axioms and classical.choice: ",
                              len(cases.used), " used of ", len(cases.axioms)))
    print("dag model cases: every case rests only on", len(cases.axioms), "axioms (the basis facts', classical.choice)")
    print("dag model cases: work", work - d.work_remaining(), "budget", UInt64.MAX - budget.remaining,
          "seconds", (perf_counter_ns() - started) // 1_000_000_000)
