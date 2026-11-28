"""Concurrent proof search over forks of a session (optional).

`first` runs candidate tactic programs on one goal, each in its own fork of
the session and under its own allowance, on a runtime of fp's IO, and commits
the success of lowest input index. `check_lemmas` checks lemma jobs, each in
its own fork, and registers them in job order. Session stays synchronous; this package
imports judgment_shell and fp, and the public facade does not import it.
"""

from ._search_common import MAX_CANDIDATES, MAX_WORKERS, SearchEvidence, SearchLimits, SearchOutcome, SearchResult
from ._dag_first_io import SearchPlan, commit_first, first, first_io, prepare_first
from ._dag_lemmas import LemmaJob, LemmaProof, LemmaReport, LemmaStatement, MAX_JOBS
from ._dag_lemmas_io import LemmaOutcomes, LemmaPlan, check_lemmas, commit_lemmas, lemmas_io, prepare_lemmas
