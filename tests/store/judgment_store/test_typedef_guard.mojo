"""A guarded type definition's version-6 part-4 theorem at the article's predicate, through the DAG producer (K2.6).

When β-conversion erases a listed parameter from the predicate, the engine
declares the type with `λc. P c ∧ G`, `G = ∀x₁:A₁. … ∀x_k:A_k. True`; the
producer rewrites the pushed `⊢ (λr. rep (abs r) = r) = (λr. P r ∧ G)` to
`… = (λr. P r)` by one ξ-step and one `trans`. Each article applies part 4 to
`T`, turns it round and `eqMp`s it with `⊢ P T`, which the article's own proof
needs. Three shapes: two erased parameters (`G` with two binders, as
`Phantom_Type.phantom_pre_phantom` at line 265,931,492 of the Isabelle
article); a theorem that is not the axiom, so the engine splits `P` off it;
and no erased parameter, where nothing is rewritten and no row is added.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, ProofId, T_PROOF
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import DagCheckView, check_dag_chunk
from judgment_core.checker.theory import check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction
from store.support.st9_bank import Core

comptime _TRANS: UInt8 = 0x02
comptime _EQ_ABSTRACT: UInt8 = 0x52


def _bool() -> String:
    return '"bool"\ntypeOp\nnil\nopType'


def _true() -> String:
    return String('"Data.Bool.T"\nconst\n', _bool(), "\nconstTerm")


def _endo(a: String) -> String:
    # a → a.
    var t = String('"', a, '"\nvarType')
    return String('"->"\ntypeOp\n', t, "\n", t, "\nnil\ncons\ncons\nopType")


def _identity(a: String, z: String) -> String:
    # λz:a. z.
    var v = String('"', z, '"\n"', a, '"\nvarType\nvar')
    return String(v, "\n", v, "\nvarTerm\nabsTerm")


def _article(params: List[String], erased: List[String], via_axiom: Bool) -> String:
    # P = λp:bool. (λf₁:A₁→A₁. … λf_k. p)(λz.z)…(λz.z) over the erased parameters (or λf:A→A. T at t = λz:A. z when
    # none is), the type over `params`; the theorem ⊢ P t is the axiom, or eqMp of refl (P t) with it.
    var out = String("6\nversion\n\"G.type\"\n\"G.abs\"\n\"G.rep\"\n")
    for a in params:
        out += String('"', a, '"\n')
    out += "nil\n"
    for _ in params:
        out += "cons\n"
    var term: String
    if len(erased) == 0:
        term = String('"f"\n', _endo(params[0]), "\nvar\n", _true(), "\nabsTerm\n", _identity(params[0], "z"), "\nappTerm")
    else:
        var body = String('"p"\n', _bool(), "\nvar\nvarTerm")
        for i in range(len(erased) - 1, -1, -1):
            body = String('"f', i, '"\n', _endo(erased[i]), "\nvar\n", body, "\nabsTerm")
        for i in range(len(erased)):
            body = String(body, "\n", _identity(erased[i], String("z", i)), "\nappTerm")
        term = String('"p"\n', _bool(), "\nvar\n", body, "\nabsTerm\n", _true(), "\nappTerm")
    out += String("nil\n", term, "\n7\ndef\naxiom\n9\ndef\n")
    if not via_axiom:
        # ⊢ N(P t) by eqMp with refl: the producer has no application to name, the engine splits P off.
        out += "pop\n7\nref\nrefl\n9\nref\neqMp\n"
    out += "defineTypeOp\n1\ndef\npop\npop\npop\npop\npop\n"
    # ⊢ (λr. rep (abs r) = r) T = P T, turned round, then eqMp with ⊢ P T: ⊢ rep (abs T) = T.
    if len(erased) > 0:
        out += String("1\nref\n", _true(), "\nrefl\nappThm\nsym\n9\nref\neqMp\npop\n")
    return out^


def _check(text: String, rewrites: Int, what: String) raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = core
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    var chunk = _decode_article_chunk(text, 4096, 1 << 20, budget)
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print(what, "theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, String(what, ": the theory pass accepts the type definition"))
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print(what, "refused", f)
    assert_equal(len(verdict.refused), 0, String(what, ": every produced row passes"))
    assert_true(not verdict.stop, String(what, ": nothing stops the chunk"))
    # The rewrite is the only ξ-step and the only trans these articles produce.
    var view = bank.check_view()
    var xi = 0
    var trans = 0
    for p in range(Int(view.count[T_PROOF]())):
        var r = view.proof_rule(ProofId(UInt32(p)))
        if r == _EQ_ABSTRACT:
            xi += 1
        elif r == _TRANS:
            trans += 1
    assert_equal(xi, rewrites, String(what, ": ξ-steps"))
    assert_equal(trans, rewrites, String(what, ": trans rows"))


def run() raises:
    """Run the test's checks."""
    var ab: List[String] = ["A", "B"]
    var a: List[String] = ["A"]
    var none = List[String]()
    _check(_article(ab, ab, True), 1, "two erased parameters")
    _check(_article(a, a, False), 1, "a guarded theorem that is not the axiom")
    _check(_article(a, none, True), 0, "no erased parameter")


def main() raises:
    run()
    print("typedef guard: part 4 states the article's predicate; unguarded definitions add no row")
