"""A judgment_mathlib theorem over a class used at Scalar's carrier (Scalar X8.4).

Over judgment_mathlib's whole pinned version-6 conversion, loaded and rechecked (class admission takes checked G
proofs, and a proof from a statement-only root rests on a trusted statement), the carrier, the 71 operations and the 35
X8.2 proofs are built in a transaction (discarded afterwards). Then, with `scalar_x84_sum_swap` (Isabelle's
`sum.swap`):

1. **Before admission.** The carrier is not a `comm_monoid_add`: `of_class` refuses it (`KERNEL`).
2. **The instances.** `_dag_admit_model_classes` admits the native `comm_monoid_add` and `comm_monoid_mult` instances
   from the eight proved G facts.
3. **The use.** `sum.swap` at `f : nat → nat → Scalar` and two sets of naturals, its class premise discharged by the
   new instance (and its `HOL.type` premises by the naturals'), concludes the swapped double sum; the conclusion
   depends on an instance at the carrier and assumes no `scalar.*` axiom.
4. **X8.1 over checked theorems.** The case tables of `test_dag_model_cases` run over the same model with the two
   basis facts as theorems of the rechecked version: every case rests only on their axioms and `classical.choice`.

The caller supplies the checked library snapshot. The integration runner refuses a missing library.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from std.time import perf_counter_ns

from judgment_shell import Fact, LibErrorKind, Session, Snapshot, arrow, fresh_name, move_to
from scalar._dag_classical import _DagProfile
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_classes import _classes_g_names, _dag_admit_model_classes
from scalar._dag_model_definitions import _model_definitions_into
from scalar._dag_model_obligations import _model_targets
from scalar._dag_model_proofs import _dag_admit_model_proofs
from termbank import Budget
from scalar_tests.support.dag_model_case_tables import case_tables
from scalar_tests.support.dag_model_cases import ModelCases, basis_roots, session_natives
from scalar_tests.support.judgment_mathlib import (
    judgment_mathlib_entities, judgment_mathlib_full_name,
    root_name,
)

comptime SUM_SWAP = "scalar_x84_sum_swap"


def check(base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var d = Session.open(base, work=UInt64.MAX)
    var swap = root_name(SUM_SWAP)
    var natives = session_natives(d)
    # The two classes the instances are admitted to, which the model's natives do not otherwise read.
    var classes: List[Tuple[String, String]] = [("class", "Groups.comm_monoid_add"), ("class", "Groups.comm_monoid_mult")]
    for entry in judgment_mathlib_entities(d, classes):
        natives.add(entry[0], entry[1], entry[2])
    var tx = d.transaction()
    var model = _carrier(d, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(d, natives, model, profile)
    var roots = Dict[String, String]()
    for target in _model_targets(d, profile):
        var alias = String("scalar_x82_", target[0])
        roots[alias] = root_name(alias)
    var proved = _dag_admit_model_proofs(d, model, profile, roots, budget)
    var model_g = List[Tuple[String, Fact]]()
    for role in _classes_g_names():
        for entry in proved:
            if entry[0] == role:
                model_g.append((role, entry[1]))
    assert_equal(len(model_g), 8, "the eight proved G facts")

    var scalar = model.subset.kind()
    var nat = natives.type(d, "Nat.nat")
    var monoid = d.import_class(judgment_mathlib_full_name(d, "class", "Groups.comm_monoid_add").value())
    var refused = String("none")
    try:
        _ = d.of_class(scalar, monoid)
    except e:
        refused = String(e.kind)
    assert_equal(refused, String(LibErrorKind.KERNEL), "the carrier is no comm_monoid_add before admission")
    print("dag model sum.swap: before admission, the carrier is not a comm_monoid_add")

    _ = _dag_admit_model_classes(d, model, profile, natives, model_g, budget)
    print("dag model sum.swap: comm_monoid_add and comm_monoid_mult admitted at the carrier")
    # The set type is the Isabelle profile's own, under its own name.
    var set_nat = d.import_type_constructor("Set.set").apply([nat])
    var f = d.fix(d.base(), fresh_name(d, "f"), arrow(nat, arrow(nat, scalar)))
    var b = d.fix(f[0], fresh_name(d, "B"), set_nat)
    var a = d.fix(b[0], fresh_name(d, "A"), set_nat)
    var frame = a[0]
    # `comm_monoid_add(Scalar) → type(nat) → type(nat) → (Σi∈A. Σj∈B. f i j) = (Σj∈B. Σi∈A. f i j)`.
    var use = d.use(frame, d.fact(swap), [f[1], b[1], a[1]], [nat, nat, scalar])
    var hol = d.import_class(judgment_mathlib_full_name(d, "class", "HOL.type").value())
    var naturals = move_to(d, d.of_class(nat, hol), frame)
    var swapped = d.imp_elim(use, move_to(d, d.of_class(scalar, monoid), frame))
    swapped = d.imp_elim(d.imp_elim(swapped, naturals), naturals)
    assert_true(swapped.depends_on_instance_of(model.subset.constructor()), "the use rests on the carrier's instance")
    for axiom in swapped.axioms():
        assert_true(not axiom.startswith("scalar."), String("sum.swap at the carrier assumes ", axiom))
    print("dag model sum.swap: at the carrier, its class premise discharged by the new instance:",
          swapped.statement().format())
    # X8.1's case tables over the same model, the basis facts now theorems the kernel rechecked.
    var started_cases = perf_counter_ns()
    var basis = basis_roots()
    var cases = ModelCases(d, natives, model, d.fact(basis[0]), d.fact(basis[1]))
    case_tables(d, cases)
    print("dag model sum.swap: X8.1's case tables over the rechecked version in",
          (perf_counter_ns() - started_cases) // 1_000_000_000, "seconds")
    tx.discard()
