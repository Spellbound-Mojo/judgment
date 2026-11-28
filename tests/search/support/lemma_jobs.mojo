"""The lemma jobs both lemma tests check: identity, constant, weakened (from a declared dependency), named (by name
lookup) and axiomatic, over a session with propositions P and Q and the axiom `ax : P`."""
from judgment_shell import Expr, Fact, LibError, LibErrorKind, Proof, Session, TacticData, implies
from judgment_search import LemmaJob


def identity_program() -> TacticData:
    return TacticData.intro("p").then(TacticData.exact("p"))


def constant_program() -> TacticData:
    return TacticData.intro("p").then(TacticData.intro("q")).then(TacticData.exact("p"))


def by_name_program() -> TacticData:
    return TacticData.intro("q").then(TacticData.exact("identity"))


def axiom_program() -> TacticData:
    return TacticData.intro("q").then(TacticData.exact("ax"))


def _p(s: Session) raises LibError -> Expr:
    return s.import_symbol("P")


def _q(s: Session) raises LibError -> Expr:
    return s.import_symbol("Q")


def st_identity(s: Session) raises LibError -> Expr:
    return implies(_p(s), _p(s))


def st_constant(s: Session) raises LibError -> Expr:
    return implies(_p(s), implies(_q(s), _p(s)))


def st_weakened(s: Session) raises LibError -> Expr:
    return implies(_q(s), implies(_p(s), _p(s)))


def st_axiomatic(s: Session) raises LibError -> Expr:
    return implies(_q(s), _p(s))


def prove_identity(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.by(proof.compile(identity_program()))


def prove_constant(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.by(proof.compile(constant_program()))


def prove_weakened(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.intro("q")
    proof.exact(uses[0])


def prove_by_name(mut proof: Proof, uses: List[Fact]) raises LibError:
    var report = proof.by(proof.compile(by_name_program()))
    if report.status() != "solved":
        raise LibError(LibErrorKind.NO_MATCH, "identity is not visible here")


def prove_from_axiom(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.by(proof.compile(axiom_program()))


def jobs() -> List[LemmaJob]:
    return [
        LemmaJob("identity", st_identity, prove_identity, 2000),
        LemmaJob("constant", st_constant, prove_constant, 2000),
        LemmaJob("weakened", st_weakened, prove_weakened, 2000, ["identity"]),
        LemmaJob("named", st_weakened, prove_by_name, 2000, ["identity"]),
        LemmaJob("axiomatic", st_axiomatic, prove_from_axiom, 2000),
    ]


def absent(s: Session, name: String) raises -> Bool:
    try:
        _ = s.fact(name)
        return False
    except e:
        if e.kind != LibErrorKind.NO_MATCH:
            raise e^
        return True
