"""First-success search over a proof-DAG session's draft without forks: the sequential reference.

`_dag_first_io.first` runs every candidate in its own fork and commits the lowest-index success by replaying it.
`dag_first_sequential` is its reference without forks: it runs the candidates one after another in the draft
itself, in input order, each paying for selecting its goal and compiling its program from its allowance and then
running as one attempt capped at the rest (`_DagProof.by(tactic, work)`). An attempt that fails (`no_match`, or
`resource_exhausted` at its cap) changes neither the draft nor the session's rows (G9), so every candidate starts
from the same draft, as each fork would; the first success is the lowest-index one, committed by that attempt itself
(evidence `REPLAY`).

It differs from the forked search in what it can bound: `workers` must be 1 and there is no deadline
(`UNSUPPORTED`), since both need forks and a stop signal; the ceiling is checked against `limits.work` (the replay's
allowance included) but not against the draft's remaining allowance, which bounds the attempts as they run; and the
reported work is each candidate's preparation and attempt, the selected one counted once (it is not replayed).
"""

from judgment_shell import LibError, LibErrorKind, TacticData, TacticStatus
from judgment_shell import Proof as _DagProof
from ._search_common import (
    MAX_CANDIDATES, MAX_WORKERS, SearchEvidence, SearchLimits, SearchResult, _exhaustion, _prefixed, _success,
)


def dag_first_sequential(mut proof: _DagProof, candidates: List[TacticData], work_each: UInt64,
              limits: SearchLimits = SearchLimits()) raises LibError -> SearchResult:
    """Run candidate programs on the draft's selected goal, in order, and commit the first that succeeds.

    A candidate succeeds with solved, progress or no_change, and fails with no_match or by exhausting its allowance;
    an error stops the search with that error, prefixed with the candidate's index.

    Args:
        proof: The draft; its selected goal is searched.
        candidates: The programs, in priority order.
        work_each: Each candidate's allowance: the cap of its attempt.
        limits: Capacities and the aggregate ceiling; `workers` must be 1 and `deadline_ns` unset.

    Returns:
        The selected candidate, its status and goals, the work the attempts spent, and the statuses of the candidates
        up to the selected one ("error" for none: an error is raised); index -1 when none succeeded.

    Raises:
        LibError: `UNSUPPORTED` for more than one worker or a deadline in the sequential reference; `SHAPE`
            for a worker count outside 1 to `MAX_WORKERS` (32) or a goal that is not outstanding; `LIMIT` for too many candidates or
            allowances above the ceiling;
            the first erring candidate's error, prefixed with its index. Failed attempts change nothing, so the
            draft is then as before the search.
    """
    if limits.workers < 1 or limits.workers > MAX_WORKERS:
        raise LibError(LibErrorKind.SHAPE, "a search runs 1 to 32 candidates at once")
    if limits.workers != 1:
        raise LibError(LibErrorKind.UNSUPPORTED,
                       "the sequential reference runs one candidate at a time: use dag_first")
    if limits.deadline_ns:
        raise LibError(LibErrorKind.UNSUPPORTED,
                       "the sequential reference takes no deadline: use dag_first")
    if limits.candidates < 0 or limits.candidates > MAX_CANDIDATES or len(candidates) > limits.candidates:
        raise LibError(LibErrorKind.LIMIT, "search candidate capacity exhausted")
    var count = UInt64(len(candidates))
    if work_each != 0 and count + 1 > UInt64.MAX / work_each:
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances exceed the search's ceiling")
    if work_each * (count + 1) > limits.work:
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances exceed the search's ceiling")
    # The searched goal must be outstanding, refused before any attempt.
    var path = proof.current_goal().data().path()
    var statuses = List[String]()
    var spent = UInt64(0)
    for i in range(len(candidates)):
        var status: TacticStatus
        var goals = List[List[String]]()
        try:
            # The candidate's allowance pays for selecting its goal and compiling its program, then the attempt, as
            # a fork's allowance does.
            var before = proof.work_remaining()
            _ = proof.select(path)
            var tactic = proof.compile(candidates[i])
            var prepared = before - proof.work_remaining()
            spent += prepared
            if prepared >= work_each:
                status = TacticStatus.RESOURCE_EXHAUSTED
            else:
                var report = proof.by(tactic, work_each - prepared)
                spent += report.work_spent()
                status = report.status_kind()
                goals = report.goals()
        except error:
            if not _exhaustion(error):
                raise _prefixed(error, i)
            status = TacticStatus.RESOURCE_EXHAUSTED
        statuses.append(status.label())
        if _success(status):
            return SearchResult(i, status, goals^, spent, Optional(candidates[i]), SearchEvidence.REPLAY, statuses^)
    var exhausted = len(statuses) > 0
    for s in statuses:
        exhausted = exhausted and s == "resource_exhausted"
    return SearchResult(-1, TacticStatus.RESOURCE_EXHAUSTED if exhausted else TacticStatus.NO_MATCH, List[List[String]](), spent, None,
                        SearchEvidence.NONE, statuses^)
