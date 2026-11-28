"""H-2's constructor cases over judgment_mathlib in a proof-DAG session (Scalar X8.1).

Over the `scalar_x82_*` roots and the two basis roots of judgment_mathlib's pinned version-6 conversion, imported
statement-only, the carrier and the 71 operations are built in a transaction (discarded afterwards); in it, through
the session's public rules only (`scalar_tests.support.dag_model_cases`):

1. **Projections.** For `Fin z`, `ComplexInfinity` and `Indeterminate`, and `Dir` at each axis direction with its
   norm from the direction basis, `fst (rep (C z))` is the constructor's tag and `snd (rep (C z))` its value. A
   directed projection without a norm-one proof is refused by the support's own guard (`SHAPE`), and one with
   irrelevant evidence by the kernel (`KERNEL`).
2. **Tags.** The four tags are pairwise distinct, in both orders: twelve facts.
3. **Cases.** `plus` and `times` of two finite values are the finite sum and product, and the six constants are
   their constructors' values; `neg` of an unclassified value stays its unfolded conditional.
4. **Case tables**, with the expected values of `model_reference` and the transcription: each elementary function at `Fin z` reduces to its formula
   of Definition F-1 (the independent transcription, `elementary_formulas`); the unary operations over zero, a
   nonzero finite value, `Dir`, `ComplexInfinity` and `Indeterminate`; `plus` and `times` over each pair of those
   classes, two directions equal or not; `exp` of `Dir z` by the signs of `Re z` and `Im z`; `lt` and `le` over
   `Fin z`, `Dir(1)`, `Dir(-1)`, another unit `Dir`, `ComplexInfinity` and `Indeterminate`; the 24 elementary
   functions at the four axis directions, a direction in each open quadrant, `ComplexInfinity` and `Indeterminate`
   (the generated `model_reference` rows); and `pow` over the base and exponent classes with the growth's signs.

Every case's proof rests only on the axioms of the two basis facts (imported statements) and `classical.choice`, and
the cases together rest on exactly those. The groups' session work and wall time are printed: 73.7 million units of
session work and about 150 seconds after the library is open.

Without a library at `JUDGMENT_MATHLIB` or the default directory, the test says it is skipped.
"""
from judgment_store import Library
from scalar._dag_classical import _DagProfile
from scalar._dag_model_carrier import _carrier
from scalar._dag_model_definitions import _model_definitions_into
from termbank import Budget
from scalar_tests.support.dag_model_case_tables import case_tables
from scalar_tests.support.dag_model_cases import ModelCases, basis_roots, model_natives
from scalar_tests.support.judgment_mathlib import (
    JudgmentMathlib, judgment_mathlib_path, judgment_mathlib_version, open_judgment_mathlib, scalar_roots,
)


def _open(path: String) raises -> JudgmentMathlib:
    # The 35 `scalar_x82_*` roots (whose closure holds the operations' natives) and the two basis roots.
    var budget = Budget(UInt64.MAX)
    var names = scalar_roots(Library.open(path, Optional(judgment_mathlib_version())), budget)
    names.extend(basis_roots())
    return open_judgment_mathlib(path, names, budget)


def _model(m: JudgmentMathlib) raises -> ModelCases:
    # The carrier and the operations, in the caller's transaction; the basis facts by their library names.
    var natives = model_natives(m)
    var budget = Budget(UInt64.MAX)
    var model = _carrier(m.session, natives, budget)
    var profile = _DagProfile()
    _model_definitions_into(m.session, natives, model, profile)
    var roots = basis_roots()
    return ModelCases(m.session, natives, model, m.root(roots[0]), m.root(roots[1]))


def main() raises:
    var path = judgment_mathlib_path()
    if not path:
        print("dag model cases: no library at JUDGMENT_MATHLIB or the default directory; skipped")
        return
    var m = _open(path.value())
    # The checks run in the model's transaction, whose handles they use; it is discarded after them, since the case
    # proofs are checks, not declarations (committing them would charge the session for every row).
    var tx = m.session.transaction()
    var cases = _model(m)
    case_tables(m.session, cases)
    tx.discard()
