"""Statement identities on the proof DAG (Definition I-6).

Two articles whose theorems cite only the logic core (`=`, `->`, `bool`)
and one definition run through the producer, `_DagConstruction` and a
bank; every provider (its statement keyed and interned by
`Constructor.provided_statement`) gets its identity from
`_st9_statement_identity`. Statements with none, one, two and three type
variables produce deterministic, distinct identities.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DeclId, T_DECL, DECL_AXIOM, DECL_DEFINITION, DECL_PROVEN
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._construction_dag import _DagConstruction
from judgment_store._identity_types import identity
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._st9_bank import _St9Core, _st9_statement_identity
from judgment_store._st9_decls import _DeclIds, _dag_declaration_bytes, _key_scratch
from store.support.st9_articles import CORE_ONLY, MULTI


def packages() -> List[String]:
    return ["core-only", "multi"]


def article(name: String) raises -> String:
    return CORE_ONLY if name == "core-only" else MULTI


def dag_sids() raises -> List[String]:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var b = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 4096))
    for p in packages():
        producer.begin_article()
        var chunk = _decode_article_chunk(article(p), 4096, 1 << 22, b)
        _produce_chunk(producer, chunk.text, chunk.lines, b)
        producer.finish(b)
    _ = w[].publish()
    # Keyed theorems' bytes need their theory's signature verdict.
    var view = bank.check_view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts every declaration")
    _ = bank.submit(tv^.take())
    view = bank.check_view()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var keys = _key_scratch()
    var out = List[String]()
    var counts = Dict[Int, Int]()
    for d in range(len(core.decls), Int(view.count[T_DECL]())):
        var bytes = _dag_declaration_bytes(view, DeclId(UInt32(d)), ids, keys, b)
        ids.set(UInt32(d), identity(bytes))
        var kind = view.decl_kind(DeclId(UInt32(d)))
        if kind == DECL_PROVEN or kind == DECL_AXIOM or kind == DECL_DEFINITION:
            var key = producer.engine.engine.provided_statement(UInt32(d), b)
            view = bank.check_view()
            out.append(String(_st9_statement_identity(w[].view(), key, ids, b)))
            counts[Int(kind)] = counts.get(Int(kind), 0) + 1
    print("DAG providers:", counts.get(Int(DECL_PROVEN), 0), "Proven,", counts.get(Int(DECL_AXIOM), 0), "Axiom,",
          counts.get(Int(DECL_DEFINITION), 0), "Definition")
    return out^


def sorted(var xs: List[String]) -> List[String]:
    for i in range(1, len(xs)):
        var x = xs[i]
        var j = i
        while j > 0 and x < xs[j - 1]:
            xs[j] = xs[j - 1]
            j -= 1
        xs[j] = x
    return xs^


def distinct(xs: List[String]) -> List[String]:
    var out = List[String]()
    for i in range(len(xs)):
        if i == 0 or xs[i] != xs[i - 1]:
            out.append(xs[i])
    return out^


def main() raises:
    var dag = distinct(sorted(dag_sids()))
    var again = distinct(sorted(dag_sids()))
    assert_equal(len(dag), 7, "the core article's five statements, and f = f and h = h with two and three type variables")
    assert_equal(len(again), len(dag), "deterministic statement identity count")
    for i in range(len(dag)):
        assert_equal(dag[i].byte_length(), 64, "SHA-256 hex digest")
        assert_equal(dag[i], again[i], "deterministic statement identity")
    print("st9 sid: 7 deterministic DAG statement identities verified")
