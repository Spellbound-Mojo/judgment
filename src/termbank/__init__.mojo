"""Hash-consed proof DAG storage, budgets, hashing, and error types.

termbank owns the trusted storage tables for terms, types, proofs, contexts,
declarations, theories, and verified watermarks (`termbank.dag`), plus shared
work budgets, content hashing, SHA-256, and storage errors. The design is in
docs/content/spec/dag-storage.md and docs/content/spec/termbank.md.
"""
from .budget import Budget
from .errors import BankError, BankErrorKind
from .hash import TERMBANK_FORMAT, combine, fnv1a64, mix64
from .ids import TermId
from .sha256 import Sha256, sha256
