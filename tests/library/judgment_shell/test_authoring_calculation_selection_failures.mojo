"""Calculation lookup refuses ambiguous, stale, foreign, and inaccessible work."""

from judgment_shell import Calculation, Goal, LibErrorKind, Session
from library.support.check import Checker


def refused(mut c: Checker, chain: Calculation, goal: Goal, kind: LibErrorKind) raises:
    try:
        _ = chain.select(goal)
        c.check(False, "invalid calculation snapshot selected")
    except error:
        c.check(error.kind == kind, "snapshot selection reports the expected typed refusal")


def main() raises:
    var c = Checker("authoring_calculation_selection_failures")
    var s = Session()
    var P = s.prop("P")
    var proof = s.theorem("failures", P == P)
    var chain = proof.calc(P)
    var first = chain.step("first", to=P)
    var second = chain.step("second", to=P)
    var other = proof.calc(P)
    var foreign = other.step("first", to=P)
    refused(c, chain, foreign.current_goal(), LibErrorKind.SHAPE)
    refused(c, chain, proof.current_goal(), LibErrorKind.SHAPE)
    var another = Session()
    var Q = another.prop("Q")
    var alien = another.theorem("alien", Q == Q)
    refused(c, chain, alien.current_goal(), LibErrorKind.WRONG_KERNEL)
    var paths: List[List[String]] = [[], ["missing"], ["first", "missing"]]
    for path in paths:
        try:
            _ = chain.select(path)
            c.check(False, "absent calculation path selected")
        except error:
            c.check(error.kind == LibErrorKind.NO_MATCH, "absent full paths report NO_MATCH")
    try:
        _ = chain.select("missing")
        c.check(False, "absent short name selected")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH, "absent short names report NO_MATCH")
    var selected = chain.select("first")
    try:
        _ = selected.finish()
        c.check(False, "recovered step published a theorem")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "recovery grants no theorem publication rights")
    try:
        _ = selected.fact()
        c.check(False, "recovery invented retained evidence")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "recovery has no retained claim reference")
    var old = first.current_goal()
    var checkpoint = first.checkpoint()
    var claim = first.have("aux", (P == P) & (P == P))
    _ = claim.split()
    refused(c, chain, old, LibErrorKind.SHAPE)
    var discarded = chain.obligations()[0]
    var held = chain.select(discarded)
    first.restore(checkpoint)
    claim = first.have("aux", (P == P) & (P == P))
    _ = claim.split()
    refused(c, chain, discarded, LibErrorKind.SHAPE)
    try:
        held.rfl()
        c.check(False, "restored-away handle retargeted")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "previously selected handles retain discarded identities")
    selected = chain.select(discarded.path())
    c.check(selected._goal != discarded.id(), "path lookup after restore deliberately resolves the new identity")
    # The second step's claim states another proposition: one proposition assumed over one frame is one hypothesis
    # (authoring spec, "Variables and hypotheses"), so an identical claim would share the first's, and its evidence with it.
    var other_claim = second.have("aux", (P == P) & ((P == P) == (P == P)))
    _ = other_claim.split()
    try:
        _ = chain.select("left")
        c.check(False, "ambiguous short name selected")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "ambiguous names across steps never choose the first match")
    var provisional = first.left(first.fact("aux"))
    try:
        proof.exact(provisional)
        c.check(False, "calculation claim leaked into enclosing proof")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "calculation claims remain outside the parent context")
    try:
        second.exact(provisional)
        c.check(False, "calculation claim leaked across steps")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "selection grants no provisional cross-step evidence")
    try:
        _ = chain.finish()
        c.check(False, "inspection completed unfinished work")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "unfinished steps still block calculation completion")
    var captured = chain.obligations()
    for goal in captured:
        selected = chain.select(goal)
        selected.rfl()
    refused(c, chain, captured[0], LibErrorKind.SHAPE)
    try:
        _ = chain.select("first")
        c.check(False, "solved step selected")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH, "solved steps have no selectable paths")
    proof.exact(chain.finish())
    _ = proof.finish()

    var literal = s.theorem("literal", P == P)
    var literal_chain = literal.calc(P)
    _ = literal_chain.step("part / with.punctuation", to=P)
    selected = literal_chain.select(["part / with.punctuation"])
    selected.rfl()
    literal.exact(literal_chain.finish())
    c.check(len(literal.finish().axioms()) == 0, "path components are literal names rather than parsed text")

    var transaction = s.transaction()
    var expired = s.theorem("expired")
    var value = expired.var("value", s.prop_type())
    expired.goal(value == value)
    var expired_chain = expired.calc(value)
    var empty_chain = expired.calc(value)
    _ = expired_chain.step("step", to=value)
    var snapshot = expired_chain.obligations()[0]
    transaction.discard()
    refused(c, expired_chain, snapshot, LibErrorKind.KERNEL)
    for phase in range(3):
        try:
            if phase == 0:
                _ = expired_chain.obligations()
            elif phase == 1:
                _ = expired_chain.select("step")
            else:
                _ = empty_chain.obligations()
            c.check(False, "closed calculation context accepted")
        except error:
            c.check(error.kind == LibErrorKind.KERNEL, "inspection and lookup validate live captured contexts even with no steps")
    c.finish()
