"""The article producer's stack machine and look-ahead window over a mock engine and a mock bank."""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import RULE_APP_THM, RULE_SUBST
from judgment_store import StoreError, StoreErrorKind
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import (
    _Cited, _Construction, _DagSink, _Declared, _Producer, _ProducerLimits, _Step, _produce_chunk,
)


comptime BIG: UInt64 = 1 << 40


struct MockEngine(_Construction):
    """Numbers every construction; a step's conclusion is a digest of its rule and operands."""

    var next: UInt64
    var log: List[String]
    var types: Dict[String, UInt64]
    """Types hash-consed by construction, as the bank interns them: the producer's appTerm check compares them."""

    def __init__(out self):
        self.next = 100
        self.log = List[String]()
        self.types = Dict[String, UInt64]()

    def type_handle(mut self, key: String) -> UInt64:
        var found = self.types.get(key)
        if found:
            return found.value()
        var h = self.fresh(key)
        self.types[key] = h
        return h

    def fresh(mut self, what: String) -> UInt64:
        self.next += 1
        self.log.append(String(what, "=", self.next))
        return self.next

    def type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.type_handle(String("typeOp(", name, ")"))

    def type_variable(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.type_handle(String("tyvar(", name, ")"))

    def type_application(mut self, operator: UInt64, arguments: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        var key = String("tyapp(", operator)
        for a in arguments:
            key += String(",", a)
        return self.type_handle(key + ")")

    def constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("const(", name, ")"))

    def strict_type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.type_handle(String("typeOp(", name, ")"))

    def strict_constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("const(", name, ")"))

    def declare_type_operator(mut self, name: UInt64, arity: Int, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("declare_type_operator(", name, ",", arity, ")"))

    def declare_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("declare_constant(", name, ",", type, ")"))

    def statement_provider(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64,
                           mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt64]:
        return (conclusion, UInt64(0))

    def variable(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("var(", name, ",", type, ")"))

    def variable_term(mut self, local: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("varTerm(", local, ")"))

    def constant_term(mut self, constant: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("constTerm(", constant, ",", type, ")"))

    def application(mut self, function: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("app(", function, ",", argument, ")"))

    def abstraction(mut self, local: UInt64, body: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh(String("abs(", local, ",", body, ")"))

    def subst_operands(mut self, mut operands: List[UInt64], mut budget: Budget) raises StoreError:
        pass

    def app_argument(mut self, first: UInt64, second: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        # Odd second premises stand for theorems that conclude True.
        return 777 if second % 2 == 1 else UInt64.MAX

    comptime Prepared = _Step

    def prepare_conclusions(mut self, rules: List[UInt8], mut operands: List[List[UInt64]], mut budget: Budget) raises StoreError -> List[_Step]:
        var out = List[_Step]()
        for i in range(len(rules)):
            # The mock's preprocessing methods are pure, as its conclusion is.
            if rules[i] == RULE_APP_THM:
                var x = self.app_argument(operands[i][0], operands[i][1], budget)
                operands[i].append(UInt64(0) if x == UInt64.MAX else UInt64(1))
                if x != UInt64.MAX:
                    operands[i].append(x)
            if rules[i] == RULE_SUBST:
                self.subst_operands(operands[i], budget)
            out.append(self.conclusion(rules[i], operands[i], budget))
        return out^

    def finish_conclusion(mut self, var prepared: _Step, mut budget: Budget) raises StoreError -> _Step:
        return prepared

    def conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget) raises StoreError -> _Step:
        var h = UInt64(rule) * 1000003
        for x in operands:
            h = h * 31 + x
        return _Step(h, 1, 2, 3, 4, 4)

    def axiom(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(self.fresh("axiom"), 0)

    def theorem(mut self, proof: UInt64, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        # The proof the thm row cites: the given one, as for a theorem already in key form.
        return _Declared(self.fresh(String("theorem(", proof, ")")), proof)

    def overloaded_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        raise StoreError(StoreErrorKind.LIBRARY, "the mock declares no overloaded constant")

    def defining(mut self, constant: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        return False

    def node_children(mut self, node: UInt64, mut out: List[UInt64]) raises StoreError:
        pass

    def proof_local(mut self, proof: UInt64) raises StoreError -> UInt64:
        return 0

    def class_parents(mut self, predicate: UInt64, mut budget: Budget) raises StoreError -> Int:
        return 0

    def guarded_predicate(mut self) -> UInt64:
        return UInt64.MAX

    def hoist_relation(mut self, proof: UInt64, sub: UInt64, sup: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(0, UInt64.MAX - 1, 1)

    def unguarded(mut self, proof: UInt64, predicate: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return proof

    def define_instance(mut self, constant: UInt64, types: Span[UInt64, _], term: UInt64,
                        mut budget: Budget) raises StoreError -> _Declared:
        raise StoreError(StoreErrorKind.LIBRARY, "the mock has no instance definition")

    def define_class(mut self, name: UInt64, superclasses: Span[UInt64, _], parameters: Span[UInt64, _], axiom: UInt64,
                     mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh("defineClass")

    def sorted_type_variable(mut self, name: UInt64, classes: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh("sortedVarType")

    def declare_instance(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64, proof: UInt64,
                 mut budget: Budget) raises StoreError:
        raise StoreError(StoreErrorKind.LIBRARY, "the mock has no instance")

    def class_by_name(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return self.fresh("class")

    def sort_epoch(self) -> UInt64:
        return 0

    def instance_conflicts(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64,
                           mut budget: Budget) raises StoreError -> Bool:
        return False

    def class_relation(mut self, sub: UInt64, sup: UInt64, proof: UInt64, mut budget: Budget) raises StoreError:
        raise StoreError(StoreErrorKind.LIBRARY, "the mock has no class relation")

    def mapped_definition(mut self, name: UInt64, term: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> UInt64:
        return UInt64.MAX

    def sourced(mut self, source: Span[UInt64, _], conclusion: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        return False

    def definition_theorem(mut self, constant: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        raise StoreError(StoreErrorKind.LIBRARY, "the mock has no definition theorem")

    def define_constant(mut self, name: UInt64, term: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(self.fresh("defineConst"), 0)

    def define_constant_list(mut self, names: Span[UInt64, _], locals: Span[UInt64, _], proof: UInt64,
                             mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(self.fresh("defineConstList"), 0)

    def define_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                             proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(self.fresh("defineTypeOp"), 0)

    def define_sorted_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                                    proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        return _Declared(self.fresh("defineSortedTypeOp"), 0)

    def defined_constant(mut self, declaration: UInt64, index: Int) raises StoreError -> UInt64:
        return declaration * 10 + UInt64(index)

    def defined_type_operator(mut self, declaration: UInt64) raises StoreError -> UInt64:
        return declaration * 10 + 9


struct MockBank(_DagSink):
    """Records commits in order; proof ids count from 5000."""

    var rules: List[UInt8]
    var operands: List[List[UInt64]]
    var conclusions: List[UInt64]
    var names: List[String]

    def __init__(out self):
        self.rules = List[UInt8]()
        self.operands = List[List[UInt64]]()
        self.conclusions = List[UInt64]()
        self.names = List[String]()

    def name(mut self, bytes: Span[UInt8, _], mut budget: Budget) raises StoreError -> UInt64:
        # Interned, as the bank's pool interns them: one handle per name.
        var text = String(StringSlice(unsafe_from_utf8=bytes))
        for i in range(len(self.names)):
            if self.names[i] == text:
                return UInt64(i)
        self.names.append(text)
        return UInt64(len(self.names) - 1)

    def theory(mut self, entries: Span[UInt32, _], kind: UInt8, ambient: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        return 9000 + UInt64(len(entries))

    def commit(mut self, rule: UInt8, operands: Span[UInt64, _], step: _Step, mut budget: Budget) raises StoreError -> UInt64:
        self.rules.append(rule)
        var ops = List[UInt64]()
        for x in operands:
            ops.append(x)
        self.operands.append(ops^)
        self.conclusions.append(step.conclusion)
        return UInt64(5000 + len(self.rules) - 1)


def run_article(text: String) raises StoreError -> _Producer[MockEngine, MockBank]:
    var budget = Budget(BIG)
    var chunk = _decode_article_chunk(text, 4096, 1 << 20, budget)
    var producer = _Producer[MockEngine, MockBank](MockEngine(), MockBank(), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    return producer^


def ops(*values: Int) -> List[UInt64]:
    var out = List[UInt64]()
    for v in values:
        out.append(UInt64(v))
    return out^


def assert_ops(got: List[UInt64], want: List[UInt64], what: String) raises:
    assert_equal(len(got), len(want), what)
    for i in range(len(want)):
        assert_equal(got[i], want[i], String(what, " operand ", i))


def test_example() raises:
    """ST9.10's three steps as an article: refl, assume, deductAntisym, then an export."""
    var text = String(
        "6\nversion\n\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n\"T\"\nconst\n0\nref\nconstTerm\n1\ndef\n",
        "refl\n2\ndef\npop\n1\nref\nassume\n2\nref\ndeductAntisym\nnil\n1\nref\nthm\n",
    )
    var p = run_article(text)
    ref bank = p.sink
    assert_equal(len(bank.rules), 4)
    assert_equal(bank.rules[0], 0x00, "refl")
    assert_equal(bank.rules[1], 0x06, "assume")
    assert_equal(bank.rules[2], 0x08, "deductAntisym")
    assert_equal(bank.rules[3], 0x11, "thm")
    # The term T is the engine's 104th construction: typeOp, opType, const, constTerm.
    assert_ops(bank.operands[0], ops(104), "refl")
    assert_ops(bank.operands[1], ops(104), "assume")
    assert_ops(bank.operands[2], ops(5001, 5000), "deductAntisym: assume, then refl")
    assert_equal(bank.operands[3][0], 5002, "thm cites the deductAntisym row")
    assert_equal(len(p.exports), 1)
    assert_equal(p.exports[0].proof, 5003)
    assert_equal(len(p.stack), 0, "the stack is empty")


def test_window() raises:
    """Theorems defined while pending, and referenced after several flushes, resolve to their rows."""
    var text = String("6\nversion\n\"A\"\nvarType\n0\ndef\npop\n\"x\"\n0\nref\nvar\nvarTerm\n1\ndef\npop\n")
    var n = 300
    for i in range(n):
        text += String("1\nref\nrefl\n", 10 + i, "\ndef\npop\n")
    for i in range(n):
        text += String(10 + i, "\nref\nsym\npop\n")
    text += "10\nref\n11\nref\ntrans\npop\n"
    text += "10\nref\n11\nref\nappThm\npop\n10\nref\n10\nref\nappThm\npop\n"
    var p = run_article(text)
    ref bank = p.sink
    assert_equal(len(bank.rules), 2 * n + 3)
    for i in range(n):
        assert_equal(bank.rules[i], 0x00, "refl")
        assert_equal(bank.rules[n + i], 0x01, "sym")
        assert_ops(bank.operands[n + i], ops(5000 + i), String("sym ", i, " cites its refl"))
    assert_ops(bank.operands[2 * n], ops(5000, 5001), "trans")
    assert_ops(bank.operands[2 * n + 1], ops(5000, 5001, 1, 777), "appThm with a True second premise")
    assert_ops(bank.operands[2 * n + 2], ops(5000, 5000, 0), "appThm without the optional term")
    assert_equal(p.steps, 2 * n + 3)


def test_subst_and_definitions() raises:
    var text = String(
        "6\nversion\n\"A\"\nvarType\n0\ndef\npop\n\"x\"\n0\nref\nvar\n1\ndef\nvarTerm\n2\ndef\n",
        "refl\n3\ndef\npop\n",
        # subst [[("A", A)], [(x, x)]] of the refl.
        "\"A\"\n0\nref\nnil\ncons\ncons\nnil\ncons\n",
        "1\nref\n2\nref\nnil\ncons\ncons\nnil\ncons\n",
        "nil\ncons\ncons\n3\nref\nsubst\npop\n",
        "\"c\"\n2\nref\ndefineConst\npop\npop\n",
        "nil\n2\nref\naxiom\npop\n",
    )
    var p = run_article(text)
    ref bank = p.sink
    assert_equal(len(bank.rules), 4)
    assert_equal(bank.rules[1], 0x0A, "subst")
    # J, 1 type pair (tyvar node, type), 1 term pair (local, term).
    assert_equal(len(bank.operands[1]), 7)
    assert_equal(bank.operands[1][0], 5000)
    assert_equal(bank.operands[1][1], 1)
    assert_equal(bank.operands[1][4], 1)
    assert_equal(bank.rules[2], 0x12, "defineConst")
    assert_equal(bank.rules[3], 0x10, "axiom")


def test_refusals() raises:
    var bad: List[String] = ["refl\n", "6\nversion\n1\nref\n", "7\nversion\n", "6\nversion\nfrobnicate\n"]
    for i in range(len(bad)):
        var refused = False
        try:
            _ = run_article(bad[i])
        except e:
            refused = e.kind == StoreErrorKind.FORMAT or e.kind == StoreErrorKind.VERSION
        assert_true(refused, String("refused article ", i))
    # appTerm's f : σ → τ with x : σ (OpenTheory), checked on the article's types before β can hide a mismatch.
    var t = String("\"T\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\n")
    assert_equal(refused_kind(String("6\nversion\n", t, t, "appTerm\n")), StoreErrorKind.FORMAT)
    var id_bool = String("\"y\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\n", t, "absTerm\n")
    var zero = String("\"0\"\nconst\n\"nat\"\ntypeOp\nnil\nopType\nconstTerm\n")
    assert_equal(refused_kind(String("6\nversion\n", id_bool, zero, "appTerm\n")), StoreErrorKind.FORMAT)
    _ = run_article(String("6\nversion\n", id_bool, t, "appTerm\npop\n"))
    # Variable and type variable names are in the global namespace (OpenTheory); an escaped `.` is not a separator.
    assert_equal(refused_kind("6\nversion\n\"ns.A\"\nvarType\n"), StoreErrorKind.FORMAT)
    assert_equal(refused_kind("6\nversion\n\"ns.x\"\n\"A\"\nvarType\nvar\n"), StoreErrorKind.FORMAT)
    _ = run_article("6\nversion\n\"a\\.b\"\nvarType\npop\n")
    # version is the second command, over the initial number, and comes once (OpenTheory).
    assert_equal(refused_kind("6\nversion\n6\nversion\n"), StoreErrorKind.FORMAT)
    assert_equal(refused_kind("0\npop\n6\nversion\n"), StoreErrorKind.FORMAT)


def refused_kind(text: String) raises -> StoreErrorKind:
    try:
        _ = run_article(text)
    except e:
        return e.kind
    raise Error("not refused")


def test_extended() raises:
    """Only the current extended dialect is accepted; its marker cannot be ignored as advice."""
    var header = String("6\nversion\n\"judgment.extended.6\"\npragma\n")
    var p = run_article(String(header, "\"Isabelle\"\n\"R\"\n\"S\"\n\"T\"\n\"N\"\nnil\ncons\ncons\ncons\ncons\ncons\nsource\n",
                               "nil\n\"T\"\nconst\n\"bool\"\ntypeOp\nnil\nopType\nconstTerm\naxiom\n"))
    assert_true(p.extended)
    assert_equal(len(p.source), 0, "the axiom consumed the source")
    assert_equal(len(p.named), 1, "the source names the axiom's statement")
    assert_equal(p.sink.rules[0], 0x10, "axiom")
    assert_equal(refused_kind(String(header, "\"c\"\n\"bool\"\ntypeOp\nnil\nopType\noverloadedConst\n")), StoreErrorKind.LIBRARY)
    assert_equal(refused_kind(String(header, "\"T\"\nconst\ndefinitionThm\n")), StoreErrorKind.LIBRARY)
    assert_true(run_article(String(header, "\"t\"\n0\ndeclareTypeOp\n")).extended)
    for version in [0, 1, 2, 3, 4, 5, 7, 60]:
        assert_equal(refused_kind(String("6\nversion\n\"judgment.extended.", version, "\"\npragma\n")),
                     StoreErrorKind.VERSION, String("unsupported extension ", version))
    assert_equal(refused_kind("6\nversion\n\"judgment.extended.\"\npragma\n"), StoreErrorKind.VERSION)
    # Unrelated advice is ignored; a supported dialect marker belongs immediately after the version.
    assert_true(not run_article("6\nversion\n\"other\"\npragma\n").extended)
    assert_equal(refused_kind(String(header, "\"judgment.extended.6\"\npragma\n")), StoreErrorKind.FORMAT)
    assert_equal(refused_kind("6\nversion\nnil\npop\n\"judgment.extended.6\"\npragma\n"), StoreErrorKind.FORMAT)
    assert_equal(refused_kind("6\nversion\n1\n\"judgment.extended.6\"\npragma\n"), StoreErrorKind.FORMAT)
    assert_equal(refused_kind("6\nversion\nnil\nsource\n"), StoreErrorKind.FORMAT)
    assert_equal(refused_kind(String(header, "\"x\"\nnil\ncons\nsource\n")), StoreErrorKind.FORMAT)
    assert_equal(refused_kind(String(header, "\"I\"\n\"R\"\n\"S\"\n\"T\"\n\"\"\nnil\ncons\ncons\ncons\ncons\ncons\nsource\n")),
                 StoreErrorKind.FORMAT)
    assert_equal(refused_kind(String(header, "ofClass\n")), StoreErrorKind.FORMAT)


def test_cell_collection() raises:
    """Unreachable list cells are collected between commands; a list kept in the dictionary survives, unchanged."""
    # [7, [8, 9]] kept at key 1, then 100000 lists made and dropped, then the kept one read back.
    var text = String("6\nversion\n7\n8\n9\nnil\ncons\ncons\nnil\ncons\ncons\n1\ndef\npop\n")
    for _ in range(100000):
        text += "5\nnil\ncons\npop\n"
    text += "1\nref\n"
    var p = run_article(text)
    assert_true(len(p.heads) <= (1 << 16) + 8, "dropped cells are collected")
    var outer = p.stack[len(p.stack) - 1]
    assert_equal(outer.kind, 3, "a list")
    var first = p.heads[Int(outer.value)]
    assert_equal(first.value, 7, "its first item")
    var rest = p.tails[Int(outer.value)]
    var inner = p.heads[Int(rest)]
    assert_equal(inner.kind, 3, "its second item, a list")
    assert_equal(p.tails[Int(rest)], UInt64.MAX, "two items")
    assert_equal(p.heads[Int(inner.value)].value, 8, "the inner list's first item")
    var inner_rest = p.tails[Int(inner.value)]
    assert_equal(p.heads[Int(inner_rest)].value, 9, "the inner list's second item")
    assert_equal(p.tails[Int(inner_rest)], UInt64.MAX, "the inner list's end")


def run() raises:
    """Run the test's checks."""
    test_example()
    test_window()
    test_cell_collection()
    test_subst_and_definitions()
    test_refusals()
    test_extended()


def main() raises:
    run()
