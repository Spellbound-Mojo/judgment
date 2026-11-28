"""The trusted stateless checking kernel: checker, constructor, literals, and layouts.

Only this package constructs checked verdicts (`Verdict`). It imports `termbank`
and, for exact literal kinds, `apn_mojo` and `fp`. The design is in
docs/content/spec/checker.md and docs/content/spec/kernel.md.
"""
from .errors import ConstructionFailure, ErrorKind, KernelError
from .inspect import CoreName, LiteralLaw, LiteralOp, RuleTag
from .layout import rule_layout
from .limits import Limits
from .literal_values import LiteralImpl, LiteralValue, PolyTerm, PolyValue
from .literals import decode, encode, encoded_length
from .law_codes import law_code

# The stateless checker (docs/content/spec/checker.md, KC1.x).
from .checker_base import DETAIL_CONTEXT, Answer, Chunk, CheckFail, Fact, Facts, FACT_CANONICAL, Info, Refusal, RefusalKind
from .checker_facts import term_info, th_includes
from .checker_engine import member_answer
from .checker_view import CheckView
from .checker_scratch import Scratch, ScratchLimits
from .checker_rules import check_proof
from .checker_chunk import ChunkVerdict, check_chunk, chunk_allowance
from .checker_keys import PERMUTED, StatementKey, statement_key, type_params
from .checker_terms import compare_refs
from .checker import (
    ConclusionWork, Constructor, ConstructorWithError, ConstructorMark, DagCheckView, Derivations, DerivationsWithError, Produced, TheoryVerdict, UNKNOWN, WorkspaceSlot, WriterSource,
    check_dag_chunk, check_declaration, check_theory, core_prefix, refusal_code, rows_verdict,
)
