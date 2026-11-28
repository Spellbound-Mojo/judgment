"""Check three lemmas in forks of one session at once and register them in order."""

from fp.effects.async_runtime import IORuntimeConfig, Profile
from judgment_shell import Expr, Fact, LibError, Proof, Session, TacticData, implies
from judgment_search import LemmaJob, check_lemmas


def st_identity(s: Session) raises LibError -> Expr:
    var P = s.import_symbol("P")
    return implies(P, P)


def st_constant(s: Session) raises LibError -> Expr:
    var P = s.import_symbol("P")
    var Q = s.import_symbol("Q")
    return implies(P, implies(Q, P))


def st_weakened(s: Session) raises LibError -> Expr:
    var P = s.import_symbol("P")
    var Q = s.import_symbol("Q")
    return implies(Q, implies(P, P))


def identity(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.by(proof.compile(TacticData.intro("p").then(TacticData.exact("p"))))


def constant(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.by(proof.compile(TacticData.intro("p").then(TacticData.intro("q")).then(TacticData.exact("p"))))


def weakened(mut proof: Proof, uses: List[Fact]) raises LibError:
    # The identity lemma is a declared dependency: it arrives as uses[0].
    _ = proof.intro("q")
    proof.exact(uses[0])


def main() raises:
    var s = Session()
    _ = s.prop("P")
    _ = s.prop("Q")
    var jobs: List[LemmaJob] = [
        LemmaJob("identity", st_identity, identity, 2000),
        LemmaJob("constant", st_constant, constant, 2000),
        LemmaJob("weakened", st_weakened, weakened, 2000, ["identity"]),
    ]
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    var report = check_lemmas(s, jobs, 2, config)
    var evidence = report.evidence()
    var facts = report.facts()
    for i in range(len(facts)):
        print(jobs[i].name, evidence[i], facts[i])
    print("registered:", s.fact("weakened"))
