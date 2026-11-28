"""Checked model syntax shared by the analysis targets.

These helpers construct propositions in the caller's scope; they create no theorem or assumption. Conjunctions
are right associated and quantifiers bind outermost first.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, TypeExpr as DagType, Session as _DagSession, exists as dag_exists, forall as dag_forall, implies as dag_implies,
)
from termbank import Budget
from ._dag_classical import _charge
from ._dag_bridge_targets import _bridge_operation


@fieldwise_init
struct _DagAnalysisTerms(ImplicitlyCopyable):
    var scalar: DagType

    def op(self, d: _DagSession, name: String, args: List[DagExpr]) raises LibError -> DagExpr:
        return _bridge_operation(d, name, args)

    def abs(self, d: _DagSession, x: DagExpr) raises LibError -> DagExpr:
        return self.op(d, "sqrt", [self.op(d, "abs2", [x])])

    def choose(self, d: _DagSession, condition: DagExpr, yes: DagExpr, no: DagExpr) raises LibError -> DagExpr:
        return d.import_symbol("scalar.ite", [self.scalar]).apply([condition, yes, no])


def _analysis_conjoin(d: _DagSession, clauses: List[DagExpr], mut budget: Budget) raises LibError -> DagExpr:
    _charge(budget, UInt64(len(clauses)))
    if len(clauses) == 0:
        return d.true_()
    var result = clauses[len(clauses) - 1]
    for i in range(len(clauses) - 2, -1, -1):
        result = clauses[i] & result
    return result


def _analysis_forall(variables: List[DagExpr], var body: DagExpr, mut budget: Budget) raises LibError -> DagExpr:
    _charge(budget, UInt64(len(variables)))
    for i in range(len(variables) - 1, -1, -1):
        body = dag_forall(variables[i], body)
    return body


def _analysis_exists(variables: List[DagExpr], var body: DagExpr, mut budget: Budget) raises LibError -> DagExpr:
    _charge(budget, UInt64(len(variables)))
    for i in range(len(variables) - 1, -1, -1):
        body = dag_exists(variables[i], body)
    return body


def _analysis_law(d: _DagSession, mut result: List[Tuple[String, DagExpr]], name: String,
                  variables: List[DagExpr], guards: List[DagExpr], conclusion: DagExpr,
                  mut budget: Budget) raises LibError:
    result.append((name, _analysis_forall(variables, dag_implies(_analysis_conjoin(d, guards, budget), conclusion),
                                         budget)))
