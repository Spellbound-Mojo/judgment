"""The proof core over a bank session (`_DagProof` over a `Session`).

Each script prints the proof's goals (`format`, `current_goal`, `obligations`), its facts and its finished statements,
and checks them against literal expectations. Covered: intro of → and ¬, intro_var of ∀, given, the forward assume and
finish, split of ∧ and ↔, witness for ∃, choose_left and choose_right for ∨, left, right and conjoin, exact with a
hypothesis and with a declared fact, select by name, path and snapshot across several open goals, obligations, and a
finished theorem cited by a later proof. Each refusal is checked by its kind and, for the library's own refusals, its
message; a refusal of the kernel (exact with the wrong fact) is checked by its kind, `KERNEL`. A failed operation
leaves the session's rows as they were (G9).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import LibError, LibErrorKind
from judgment_shell._ws_handles import dag_arrow, dag_exists, forall, dag_iff, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    """A refusal's kind, and for a library (non-KERNEL) refusal its message too."""
    if e.kind == LibErrorKind.KERNEL:
        return String(e.kind)
    return String(e.kind, ": ", e.message)


def _path(p: List[String]) -> String:
    var out = String()
    for i in range(len(p)):
        if i > 0:
            out += "/"
        out += p[i]
    return out


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_implication_and_conjoin() raises:
    """Intro of →, conjoin of two hypotheses, exact, finish, and the theorem cited by a later proof."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "both", implies(dP, implies(dQ, dP & dQ)))
    assert_equal(new.format(), "both: 1 obligation\n\ngoal 0 [open] both\n  ⊢ P → Q → P ∧ Q", "the initial proof")
    assert_equal(new.current_goal().format(), "goal 0 [open] both\n  ⊢ P → Q → P ∧ Q", "the initial goal")
    var dhp = new.intro("hp")
    assert_equal(dhp.format(), "hp: [local] ⊢ P", "the introduced premise")
    var dhq = new.intro("hq")
    assert_equal(new.format(), "both: 1 obligation\n\ngoal 2 [open] both\n  hp: [local] ⊢ P\n  hq: [local] ⊢ Q\n  ⊢ P ∧ Q", "two premises in context")
    assert_equal(new.target().format(), "P ∧ Q", "the target after two intros")
    var dc = new.conjoin(dhp, dhq)
    assert_equal(dc.format(), "[local] ⊢ P ∧ Q", "the conjunction")
    # The wrong fact: the kernel's refusal kind, KERNEL; nothing changes, no row stays.
    var n = String()
    var before = _rows(d)
    try:
        new.exact(dhp)
    except e:
        n = String(e.kind)
    assert_equal(n, "KERNEL", "exact with the wrong fact")
    assert_equal(Int(before), Int(_rows(d)), "a refused exact leaves no row (G9)")
    assert_equal(new.format(), "both: 1 obligation\n\ngoal 2 [open] both\n  hp: [local] ⊢ P\n  hq: [local] ⊢ Q\n  ⊢ P ∧ Q", "the goal after the refused exact")
    new.exact(dc)
    assert_equal(new.format(), "both: ready to finish", "ready to finish")
    var df = new.finish()
    assert_equal(df.format(), "⊢ P → Q → P ∧ Q", "the finished theorem")
    assert_equal(d.cite(df).statement().format(), "P → Q → P ∧ Q", "its statement")
    assert_equal(new.format(), "both: finished", "finished")
    # Operations on a finished proof.
    n = String()
    try:
        _ = new.intro("again")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: proof is already finished", "intro on a finished proof")
    n = String()
    try:
        _ = new.finish()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: finish requires the unfinished root of a declared proof", "a second finish")
    n = String()
    try:
        _ = new.select("both")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: named selection requires an unfinished declared proof", "select on a finished proof")
    assert_equal(len(new.obligations()), 0, "a finished proof has no obligations")
    # The name is taken.
    n = String()
    try:
        _ = dag_theorem(d, "both")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: theorem name is empty or already registered", "a registered theorem name")
    # The theorem cited by a later proof.
    var dlater = dag_theorem(d, "later", implies(dP, implies(dQ, dP & dQ)))
    dlater.exact(df)
    var dg = dlater.finish()
    assert_equal(dg.format(), "⊢ P → Q → P ∧ Q", "a theorem proved by citing one")
    _ = bank.committed()


def test_split_and_select() raises:
    """Split of ∧ and ↔, select by name, path and snapshot across open goals, obligations and paths."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "pair", implies(dP, dP) & implies(dQ, dQ))
    var dparts = new.split()
    assert_equal(new.format(), "pair: 2 obligations\n\ngoal 1 [open] pair [left]\n  ⊢ P → P\n\ngoal 2 [open] pair [right]\n  ⊢ Q → Q", "two open goals")
    var dgoals = new.obligations()
    assert_equal(len(dgoals), 2, "the obligations")
    var goal_texts: List[String] = ["goal 1 [open] pair [left]\n  ⊢ P → P", "goal 2 [open] pair [right]\n  ⊢ Q → Q"]
    var goal_paths: List[String] = ["left", "right"]
    for i in range(len(dgoals)):
        assert_equal(dgoals[i].format(), goal_texts[i], String("obligation ", i))
        assert_equal(_path(dgoals[i].path()), goal_paths[i], "the paths")
        assert_equal(dgoals[i].id(), i + 1, "the ids")
        assert_equal(dgoals[i].name(), "pair", "the names")
        assert_equal(dgoals[i].status(), "open", "the statuses")
    # The parent's handle: its goal is refined.
    var n = String()
    try:
        _ = new.current_goal()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: selected goal is solved or replaced; select an outstanding goal", "current_goal of a refined goal")
    n = String()
    var before = _rows(d)
    try:
        _ = new.finish()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: proof has an open or deferred obligation", "finish with open goals")
    assert_equal(Int(before), Int(_rows(d)), "a refused finish leaves no row (G9)")
    # The right goal by its name, the left by its path.
    var dright = new.select("right")
    assert_equal(dright.current_goal().format(), "goal 2 [open] pair [right]\n  ⊢ Q → Q", "the right goal selected by name")
    var dhq = dright.intro("hq")
    assert_equal(dright.current_goal().format(), "goal 3 [open] pair [right]\n  hq: [local] ⊢ Q\n  ⊢ Q", "the right goal after intro")
    dright.exact(dhq)
    # Finish rebuilds the solved branch before it meets the open one: those rows are truncated (G9).
    n = String()
    before = _rows(d)
    try:
        _ = new.finish()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: proof has an open or deferred obligation", "finish with one open goal")
    assert_equal(Int(before), Int(_rows(d)), "a refused finish after a rebuilt branch leaves no row (G9)")
    # The solved goal's snapshot and name are refused.
    n = String()
    try:
        _ = new.select(dgoals[1])
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: goal was solved or replaced; inspect the remaining obligations", "selecting a solved goal")
    n = String()
    try:
        _ = new.select("right")
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no outstanding goal has this name or path", "a solved goal's name")
    var dleft = new.select(["left"])
    var dhp = dleft.intro("hp")
    assert_equal(new.format(), "pair: 1 obligation\n\ngoal 4 [open] pair [left]\n  hp: [local] ⊢ P\n  ⊢ P", "one open goal left")
    dleft = new.select(new.obligations()[0])
    dleft.exact(dhp)
    _ = dparts[0].format()
    var df = new.finish()
    assert_equal(df.format(), "⊢ (P → P) ∧ (Q → Q)", "the conjunction's theorem")
    # ↔: forward and backward.
    var deq = dag_theorem(d, "equivalence", dag_iff(dP, dP))
    _ = deq.split()
    dgoals = deq.obligations()
    assert_equal(len(dgoals), 2, "the ↔ obligations")
    var iff_texts: List[String] = [
        "goal 1 [open] equivalence [forward]\n  ⊢ P → P", "goal 2 [open] equivalence [backward]\n  ⊢ P → P"
    ]
    for i in range(len(dgoals)):
        assert_equal(dgoals[i].format(), iff_texts[i], String("↔ obligation ", i))
    for name in [String("backward"), String("forward")]:
        var dpart = deq.select(name)
        var dh = dpart.intro()
        assert_equal(dh.format(), "h: [local] ⊢ P", "the default premise name")
        dpart.exact(dh)
    df = deq.finish()
    assert_equal(df.format(), "⊢ P ↔ P", "the equivalence's theorem")
    # An ambiguous short name, and an absent one.
    var dnested = dag_theorem(d, "nested", (implies(dP, dP) & implies(dQ, dQ)) & (
        implies(dP, dP) & implies(dQ, dQ)))
    var dhalves = dnested.split()
    _ = dhalves[0].split()
    _ = dhalves[1].split()
    assert_equal(dnested.format(), "nested: 4 obligations\n\ngoal 3 [open] nested [left / left]\n  ⊢ P → P\n\ngoal 4 [open] nested [left / right]\n  ⊢ Q → Q\n\ngoal 5 [open] nested [right / left]\n  ⊢ P → P\n\ngoal 6 [open] nested [right / right]\n  ⊢ Q → Q", "four nested goals")
    n = String()
    try:
        _ = dnested.select("left")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: goal name is ambiguous; select its full path", "an ambiguous name")
    n = String()
    try:
        _ = dnested.select("missing")
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no outstanding goal has this name or path", "an absent name")
    var ddeep = dnested.select(["right", "left"])
    assert_equal(ddeep.current_goal().format(), "goal 5 [open] nested [right / left]\n  ⊢ P → P", "a full path")
    # Split of a non-conjunction.
    _ = ddeep.intro()
    n = String()
    try:
        _ = ddeep.split()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: split requires a conjunction or equivalence", "split of an atom")
    _ = bank.committed()


def test_quantifiers() raises:
    """Intro_var of ∀ (the variable in the goal's context), witness for ∃, exact with a declared fact."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dnat = d.declare_type("nat")
    var dR = d.symbol("R", dag_arrow(dnat, d.prop_type()))
    var dzero = d.symbol("zero", dnat)
    var dx = d.bound_var("x", dnat)
    var new = dag_theorem(d, "all", forall(dx, implies(dR(dx), dR(dx))))
    assert_equal(new.format(), "all: 1 obligation\n\ngoal 0 [open] all\n  ⊢ ∀x:nat. R(x) → R(x)", "a universal goal")
    # Not an implication; a declared name.
    var n = String()
    try:
        _ = new.intro()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: intro requires an implication or negation", "intro of a universal")
    n = String()
    try:
        _ = new.intro_var("R")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: header name shadows a visible declaration", "a variable named as a declaration")
    var dv = new.intro_var("x")
    assert_equal(dv.format(), "x", "the variable")
    assert_equal(new.format(), "all: 1 obligation\n\ngoal 1 [open] all\n  x: nat\n  ⊢ R(x) → R(x)", "the variable in context")
    n = String()
    try:
        _ = new.intro_var("y")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: intro_var requires a universal goal", "intro_var of an implication")
    var dh = new.intro("h", fresh=True)
    assert_equal(new.current_goal().format(), "goal 2 [open] all\n  x: nat\n  h: [local] ⊢ R(x)\n  ⊢ R(x)", "the premise over the variable")
    new.exact(dh)
    var df = new.finish()
    assert_equal(df.format(), "⊢ ∀x:nat. R(x) → R(x)", "the universal theorem")
    # ∃ with a witness, closed by an axiom.
    var drz = d.axiom("rz", dR(dzero))
    var dy = d.bound_var("y", dnat)
    var dsome = dag_theorem(d, "some", dag_exists(dy, dR(dy)))
    assert_equal(dsome.format(), "some: 1 obligation\n\ngoal 0 [open] some\n  ⊢ ∃y:nat. R(y)", "an existential goal")
    n = String()
    try:
        _ = dsome.intro_var("y")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: intro_var requires a universal goal", "intro_var of an existential")
    dsome.witness(dzero)
    assert_equal(dsome.format(), "some: 1 obligation\n\ngoal 1 [open] some\n  ⊢ R(zero)", "the witness's instance")
    n = String()
    try:
        dsome.witness(dzero)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: witness requires an existential goal", "witness of a non-existential")
    dsome.exact(drz)
    df = dsome.finish()
    assert_equal(df.format(), "[assuming 1 axiom] ⊢ ∃y:nat. R(y)\n  axioms: rz", "the existential theorem")
    _ = bank.committed()


def test_projections_and_choices() raises:
    """Left and right of ∧ and ↔, choose_left and choose_right for ∨, and ¬-introduction."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "swap", implies(dP & dQ, dQ & dP))
    var dh = new.intro("h")
    var dr = new.right(dh)
    assert_equal(dr.format(), "[local] ⊢ Q", "the right conjunct")
    var dl = new.left(dh)
    assert_equal(dl.format(), "[local] ⊢ P", "the left conjunct")
    var n = String()
    var before = _rows(d)
    try:
        _ = new.left(dl)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: projection requires a conjunction or equivalence", "a projection of an atom")
    assert_equal(Int(before), Int(_rows(d)), "a refused projection leaves no row (G9)")
    new.exact(new.conjoin(dr, dl))
    var df = new.finish()
    assert_equal(df.format(), "⊢ P ∧ Q → Q ∧ P", "the swapped conjunction")
    # ↔ projections.
    var deq = dag_theorem(d, "forward", implies(dag_iff(dP, dQ), implies(dP, dQ)))
    var de1 = deq.intro("e")
    var dfw = deq.left(de1)
    assert_equal(dfw.format(), "[local] ⊢ P → Q", "an equivalence's forward implication")
    assert_equal(deq.right(de1).format(), "[local] ⊢ Q → P", "its backward implication")
    deq.exact(dfw)
    assert_equal(deq.finish().format(), "⊢ (P ↔ Q) → P → Q", "the forward theorem")
    # ∨: both choices; exact of a disjunct against the disjunction is the kernel's refusal.
    var deither = dag_theorem(d, "either", implies(dP, (dQ | dP) & (dP | dQ)))
    var dhp = deither.intro("hp")
    var dsides = deither.split()
    n = String()
    before = _rows(d)
    try:
        dsides[0].exact(dhp)
    except e:
        n = String(e.kind)
    assert_equal(n, "KERNEL", "a disjunct for the disjunction")
    assert_equal(Int(before), Int(_rows(d)), "the refused exact leaves no row (G9)")
    dsides[0].choose_right()
    assert_equal(deither.format(), "either: 2 obligations\n\ngoal 3 [open] either [right]\n  hp: [local] ⊢ P\n  ⊢ P ∨ Q\n\ngoal 4 [open] either [left]\n  hp: [local] ⊢ P\n  ⊢ P", "the right disjunct chosen")
    n = String()
    try:
        dsides[0].choose_right()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: choose_left and choose_right require a disjunction goal", "a choice of an atom")
    dsides[0].exact(dhp)
    var dredo = deither.select(deither.obligations()[0])
    assert_equal(dredo.current_goal().format(), "goal 3 [open] either [right]\n  hp: [local] ⊢ P\n  ⊢ P ∨ Q", "the other disjunction")
    dredo.choose_left()
    dredo.exact(dhp)
    assert_equal(deither.format(), "either: ready to finish", "both disjunctions chosen")
    df = deither.finish()
    assert_equal(df.format(), "⊢ P → (Q ∨ P) ∧ (P ∨ Q)", "the disjunctions' theorem")
    # ¬-introduction leaves False, closed by an axiom of False.
    var dbottom = d.axiom("bottom", d.false_())
    var dneg = dag_theorem(d, "negation", implies(dQ, ~dP))
    _ = dneg.intro("hq")
    var dhpos = dneg.intro("hp")
    assert_equal(dhpos.format(), "hp: [local] ⊢ P", "the negation's premise")
    assert_equal(dneg.format(), "negation: 1 obligation\n\ngoal 2 [open] negation\n  hq: [local] ⊢ Q\n  hp: [local] ⊢ P\n  ⊢ False", "False to prove")
    dneg.exact(dbottom)
    df = dneg.finish()
    assert_equal(df.format(), "[assuming 1 axiom] ⊢ Q → ¬P\n  axioms: bottom", "the negation's theorem")
    _ = bank.committed()


def test_header_and_forward() raises:
    """Given and goal in a header, fresh names, and the forward assume and finish."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "header")
    var n = String()
    try:
        _ = new.obligations()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: obligations requires a declared proof", "obligations of an open header")
    n = String()
    try:
        _ = new.intro()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: declare the goal before applying a tactic", "a tactic before the goal")
    var dhp = new.given("h", dP)
    assert_equal(dhp.format(), "h: [local] ⊢ P", "a given premise")
    n = String()
    try:
        _ = new.given("h", dQ)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: header name is empty, reserved, or already used", "a given name used twice")
    n = String()
    try:
        _ = new.given("P", dQ)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: header name shadows a visible declaration", "a given name of a declaration")
    new.goal(implies(dQ, dP))
    assert_equal(new.format(), "header: 1 obligation\n\ngoal 0 [open] header\n  h: [local] ⊢ P\n  ⊢ Q → P", "the header's premise in context")
    n = String()
    try:
        new.goal(dP)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the proof header is already fixed", "a second goal")
    # A fresh name avoids the header's premise.
    var dhq = new.intro("h", fresh=True)
    assert_equal(dhq.format(), "h_1: [local] ⊢ Q", "a fresh premise name")
    assert_equal(new.format(), "header: 1 obligation\n\ngoal 1 [open] header\n  h: [local] ⊢ P\n  h_1: [local] ⊢ Q\n  ⊢ P", "both premises")
    new.exact(dhp)
    var df = new.finish()
    assert_equal(df.format(), "⊢ P → Q → P", "the header's theorem")
    # Forward: assume twice, finish with the first; the unused assumption is skipped.
    var dfw = dag_proof(d)
    n = String()
    try:
        _ = dfw.intro()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: use assume in a forward proof", "intro in a forward proof")
    n = String()
    try:
        _ = dfw.format()
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: obligations requires a declared proof", "inspecting a forward proof")
    var da = dfw.assume(dP)
    assert_equal(da.format(), "[local] ⊢ P", "a forward assumption")
    _ = dfw.assume(dQ)
    var dboth = dfw.conjoin(da, da)
    assert_equal(dboth.format(), "[local] ⊢ P ∧ P", "a forward conjunction")
    var dclosed = dfw.finish(dboth)
    assert_equal(dclosed.format(), "⊢ P → P ∧ P", "the forward result")
    n = String()
    try:
        _ = dfw.assume(dQ)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: proof is already finished", "assume on a finished forward proof")
    # The closed step proves a later goal.
    var dlater = dag_theorem(d, "later", implies(dP, dP & dP))
    dlater.exact(dclosed)
    assert_equal(dlater.finish().format(), "⊢ P → P ∧ P", "a theorem from the forward result")
    _ = bank.committed()


def test_names_and_signatures() raises:
    """Syntax variables, declarations of every kind, a witness's type, and declarations made after a proof began."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dnat = d.declare_type("nat")
    var dR = d.symbol("R", dag_arrow(dnat, d.prop_type()))
    var dzero = d.symbol("zero", dnat)
    var dP = d.symbol("P", d.prop_type())
    # A theorem, a class, a type constructor and an axiom, each a name a proof then uses.
    var dt = dag_theorem(d, "thm", implies(dP, dP))
    dt.exact(dt.intro())
    _ = dt.finish()
    var dcb = d.class_("C")
    _ = dcb.type_var("c")
    _ = dcb.finish(d.true_())
    _ = d.type_constructor("lst", 1)
    _ = d.axiom("ax", dP)
    for name in [String("thm"), String("C"), String("lst"), String("nat"), String("R"), String("ax")]:
        var n = String("accepted")
        try:
            var dheader = dag_theorem(d, String("uses_", name))
            _ = dheader.given(name, dP)
        except e:
            n = _err(e)
        # A completed theorem's name is free for a proof's premise; every other declaration's name is refused.
        var want = String("accepted") if name == "thm" else String("SHAPE: header name shadows a visible declaration")
        assert_equal(n, want, String("a proof name of the declaration ", name))
    # A syntax variable's name: refused for a premise, avoided by a fresh name, allowed for intro_var.
    var new = dag_theorem(d, "bound")
    var dx = new.bound_var("x", dnat)
    var n = String()
    try:
        _ = new.given("x", dP)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: name is already used by a syntax variable", "a premise named as a syntax variable")
    new.goal(implies(dP, forall(dx, implies(dR(dx), dR(dx)))))
    var dh = new.intro("x", fresh=True)
    assert_equal(dh.format(), "x_1: [local] ⊢ P", "a fresh name avoids a syntax variable")
    var dv = new.intro_var("x")
    assert_equal(dv.format(), "x", "intro_var reuses the binder's name")
    var dh2 = new.intro("x", fresh=True)
    assert_equal(dh2.format(), "x_2: [local] ⊢ R(x)", "a fresh name avoids the variable and the premise")
    assert_equal(new.format(), "bound: 1 obligation\n\ngoal 3 [open] bound\n  x_1: [local] ⊢ P\n  x: nat\n  x_2: [local] ⊢ R(x)\n  ⊢ R(x)", "the context of reused names")
    new.exact(dh2)
    assert_equal(new.finish().format(), "⊢ P → (∀x:nat. R(x) → R(x))", "the theorem over reused names")
    # A witness of another type than the binder's, whose instance would still be a proposition.
    var dy = d.bound_var("y", dnat)
    var dex = dag_theorem(d, "typed", dag_exists(dy, dy == dy))
    n = String()
    var before = _rows(d)
    try:
        dex.witness(dP)
    except e:
        n = _err(e)
    assert_equal(n, "KERNEL", "a witness of another type")
    assert_equal(Int(before), Int(_rows(d)), "a refused witness leaves no row")
    assert_equal(dex.format(), "typed: 1 obligation\n\ngoal 0 [open] typed\n  ⊢ ∃y:nat. y = y", "the existential after the refused witness")
    dex.witness(dzero)
    assert_equal(dex.format(), "typed: 1 obligation\n\ngoal 1 [open] typed\n  ⊢ zero = zero", "a witness of the binder's type")
    # Declarations made after a proof began: a symbol in its goal, an axiom as evidence, a theorem as evidence.
    var dearly = dag_theorem(d, "early")
    var devidence = dag_theorem(d, "evidence", implies(dP, dP))
    var dQ = d.symbol("Q", d.prop_type())
    n = String()
    try:
        dearly.goal(implies(dQ, dQ))
    except e:
        n = _err(e)
    assert_equal(n, "KERNEL", "a goal over a later symbol")
    var dlater_ax = d.axiom("later_ax", implies(dP, dP))
    n = String()
    try:
        devidence.exact(dlater_ax)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the target must extend the premise's context", "a later axiom as evidence")
    var dafter = dag_theorem(d, "after", implies(dP, dP))
    var dbetween = dag_theorem(d, "between", implies(dP, dP))
    var dlemma = dag_theorem(d, "lemma", implies(dP, dP))
    dbetween.exact(dbetween.intro())
    _ = dbetween.finish()
    dlemma.exact(dlemma.intro())
    var dfl = dlemma.finish()
    n = String()
    try:
        devidence.exact(dfl)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the target must extend the premise's context", "a theorem proved over later declarations")
    # A theorem whose proof began after the goal's, with only theorems declared between.
    dafter.exact(dfl)
    assert_equal(dafter.finish().format(), "⊢ P → P", "a later theorem over the goal's theory")
    # A variable that intro_var fixed stays the proof's: a later session variable may take its name.
    var dwa = d.bound_var("wa", dnat)
    var dza = dag_theorem(d, "za", forall(dwa, implies(dR(dwa), dR(dwa))))
    _ = dza.intro_var("z")
    dza.exact(dza.intro())
    assert_equal(dza.finish().format(), "⊢ ∀wa:nat. R(wa) → R(wa)", "a theorem over intro_var's z")
    n = "accepted"
    try:
        _ = d.bound_var("z", dnat)
    except e:
        n = _err(e)
    assert_equal(n, "accepted", "a session variable named as an earlier intro_var")
    # A binder's type declared after the proof began.
    var dlate = dag_theorem(d, "late")
    var dL = d.declare_type("L")
    n = String()
    before = _rows(d)
    try:
        _ = dlate.bound_var("zl", dL)
    except e:
        n = String(e.kind)
    assert_equal(n, "KERNEL", "a later binder type is refused at creation by the kernel's captured-context type check")
    assert_equal(Int(before), Int(_rows(d)), "a refused proof-owned binder leaves no row (G9)")
    # A refused theorem leaves no rows, its header's rebase row included.
    _ = d.symbol("S", d.prop_type())
    n = String()
    before = _rows(d)
    try:
        _ = dag_theorem(d, "not_prop", dzero)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: the goal or premise must be a proposition", "a theorem whose target is not a proposition")
    assert_equal(Int(before), Int(_rows(d)), "a refused theorem leaves no row (G9)")
    _ = bank.committed()


def test_rolled_back_fix_name() raises:
    """A refused finish that rebuilt an existential leaves no variable name behind: a truncation frees the names of
    the variables it drops, here `_exists_intro`'s `q`."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var R = d.symbol("R", dag_arrow(nat, d.prop_type()))
    var zero = d.symbol("zero", nat)
    var P = d.symbol("P", d.prop_type())
    var rz = d.axiom("rz", R(zero))
    var y = d.bound_var("y", nat)
    var proof = dag_theorem(d, "half", P & dag_exists(y, R(y)))
    var parts = proof.split()
    parts[1].witness(zero)
    parts[1].exact(rz)
    var refused = False
    try:
        _ = proof.finish()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the open conjunct refuses finish")
    _ = d.bound_var("q", d.prop_type())
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_implication_and_conjoin()
    test_split_and_select()
    test_quantifiers()
    test_projections_and_choices()
    test_header_and_forward()
    test_names_and_signatures()
    test_rolled_back_fix_name()
    print("test_dag_proof_core: ok")


def main() raises:
    run()
