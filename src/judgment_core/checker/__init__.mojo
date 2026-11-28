"""The stateless checker (docs/content/spec/checker.md, KC1.x).

The checker's modules are `judgment_core.checker_*`; this package holds
what touches `termbank.dag` directly: the `DagView` adapter and the only
constructor of `Verdict`.
"""
from .dag_view import DagCheckView, check_dag_chunk
from .verdict import refusal_code, rows_verdict
from .core_prefix import core_prefix
from .construct import ClosureLocalOrder, ConclusionWork, Constructor, ConstructorWithError, ConstructorMark, Produced, UNKNOWN, WorkspaceSlot, WriterSource
from .derived import Derivations, DerivationsWithError
from .theory import TheoryVerdict, check_declaration, check_theory
from .literal_read import LiteralRead, literal_of
