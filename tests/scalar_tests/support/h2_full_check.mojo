"""Mandatory checked-native qualification of the complete 382-theorem H-2 Scalar model interpretation.

The caller supplies one fully checked library snapshot. Source proves all 382 genuine Scalar theorems;
target proves all 35 model obligations from B, replays all 382 theorems through checked ACU + ExactRational
conversion elimination with zero target ACU/literal registrations, returns every theorem from opaque aliases to
actual conservative model operations, and verifies all 382 original theorem names and provenance.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from judgment_shell import (
    DependencyClass, Session, Snapshot, interpretation_members as dag_interpretation_members,
    shared_base as dag_shared_base,
)
from scalar_tests.support.judgment_mathlib import root_name
from scalar_tests.support.h2_full_controller import h2_run_full_382
from scalar_tests.support.h2_full_setup import h2_full_obligations
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_LITERAL_KIND


def check(base: Snapshot) raises:
    var budget = Budget(UInt64.MAX)
    var source = Session.open(base, work=UInt64.MAX)
    var target = Session.open(base, work=UInt64.MAX)
    var roots = Dict[String, String]()
    for role in h2_full_obligations():
        var alias = String("scalar_x82_", role)
        roots[alias] = root_name(alias)
    var res = h2_run_full_382(source, target, base, roots, budget)
    assert_equal(len(res.names), 382)
    assert_equal(len(res.facts), 382)
    for i in range(382):
        var role = String("library.", res.names[i]) if i >= 343 else res.names[i].copy()
        var pub_name = String("scalar.", role)
        var looked = target.fact(pub_name)
        assert_equal(looked.declaration(), res.facts[i].declaration(), pub_name)
        assert_true(not looked.imported())
        assert_true(not looked.trusted_class_layer())
        for axiom in looked.axioms():
            assert_true(not axiom.startswith("scalar."), String("Scalar axiom leaked in ", pub_name, ": ", axiom))
        for dep in looked.dependencies():
            assert_true(dep.cls != DependencyClass.IMPORTED_STATEMENT, pub_name)
        assert_equal(len(target.cite(looked).hypotheses()), 0)
    # Independent target catalog audit
    var limit = dag_shared_base(source, target, base, budget)
    var axioms = 0
    var acu = 0
    var literals = 0
    for decl in dag_interpretation_members(target, limit, False, budget):
        axioms += Int(decl.kind == DECL_AXIOM)
        acu += Int(decl.kind == DECL_ACU_OPERATOR)
        literals += Int(decl.kind == DECL_LITERAL_KIND)
    assert_equal(axioms, 0)
    assert_equal(acu, 0)
    assert_equal(literals, 0)
    print("PASS H2 full 382: all 382 original theorem names verified with 0 Scalar axioms, 0 imported statements, 0 target ACU/literal registrations")
