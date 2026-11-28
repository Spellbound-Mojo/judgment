"""The proof rules over the bank session.

Each script runs through `_DagProof` and checks the goals, facts and finished statements it prints and the kinds and
messages of its refusals. Covered: have with its claim premise and paths, fact and variable lookups, assumption, cases,
obtain (also under a goal that binds the existential's session variable), define and defining_eq, rewrite at a focus,
refl and rfl, truth, false_elim and contradiction, use and apply (inferred and explicit arguments, premise goals and
their paths, a solved application), apply's diagnostics (conflicting term and type parameters, extra premises), and
suggest with its suggestion applied. A failed operation leaves the session's rows as they were (G9).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_NODE
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core import ErrorKind
from judgment_shell import LibError, LibErrorKind, Session, forall, implies
from judgment_shell._ws_snapshots import _snapshot
from judgment_shell._ws_state import _Marks, _rollback
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_transactions import _remap_cost
from judgment_shell._ws_handles import Expr, Fact, Step, dag_arrow, dag_exists, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _joined(path: List[String]) -> String:
    # A goal path as its segments joined by "/".
    var text = String()
    for i in range(len(path)):
        if i > 0:
            text += "/"
        text += path[i]
    return text


def test_have_and_lookups() raises:
    """Have with its claim and continuation, the claim premise, fact and variable lookups, and assumption."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "claims", implies(dP, implies(dQ, dP & dQ)))
    _ = new.intro("hp")
    _ = new.intro("hq")
    var n = String()
    try:
        _ = new.fact()
    except e:
        n = _err(e)
    assert_equal(n,
                 "SHAPE: fact requires a handle returned by have, rewrite, or cases",
                 "fact of a handle without a premise")
    var dclaim = new.have("both", dP & dQ)
    assert_equal(new.format(), "claims: 2 obligations\n\n"
                               "goal 3 [open] both [claim / both]\n"
                               "  hp: [local] ⊢ P\n"
                               "  hq: [local] ⊢ Q\n"
                               "  ⊢ P ∧ Q\n\n"
                               "goal 4 [open] claims\n"
                               "  hp: [local] ⊢ P\n"
                               "  hq: [local] ⊢ Q\n"
                               "  both: [claim] [local] ⊢ P ∧ Q\n"
                               "  ⊢ P ∧ Q", "a claim and its continuation")
    var dpaths = new.obligations()
    assert_equal(len(dpaths), 2, "claim paths")
    var path_texts: List[String] = ["claim/both", ""]
    var names: List[String] = ["both", "claims"]
    for i in range(len(dpaths)):
        assert_equal(_joined(dpaths[i].path()), path_texts[i], String("claim path ", i))
        assert_equal(dpaths[i].name(), names[i], String("claim name ", i))
    n = String()
    try:
        _ = dclaim.fact("both")
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no visible local premise has this name", "a claim cannot see its own premise")
    assert_equal(dclaim.fact("hp").format(), "hp: [local] ⊢ P", "a premise by name")
    n = String()
    try:
        _ = dclaim.fact("absent")
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no visible local premise has this name", "an absent premise")
    n = String()
    try:
        _ = dclaim.variable("x")
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no visible variable has this name", "an absent variable")
    dclaim.exact(dclaim.conjoin(dclaim.fact("hp"), dclaim.fact("hq")))
    assert_equal(new.format(), "claims: 1 obligation\n\n"
                               "goal 4 [open] claims\n"
                               "  hp: [local] ⊢ P\n"
                               "  hq: [local] ⊢ Q\n"
                               "  both: [claim] [local] ⊢ P ∧ Q\n"
                               "  ⊢ P ∧ Q", "the continuation alone")
    assert_equal(new.fact("both").statement().format(), "P ∧ Q", "the claim premise")
    assert_equal(new.format_fact(new.fact("both")), "both: [claim] [local] ⊢ P ∧ Q", "the claim premise as a fact")
    assert_equal(dclaim.format_fact(dclaim.fact()), "both: [claim] [local] ⊢ P ∧ Q", "the claim handle's premise")
    assert_equal(new.format_fact(new.fact("hp")), "hp: [local] ⊢ P", "an introduced premise as a fact")
    new.assumption()
    var df = new.finish()
    assert_equal(df.format(), "⊢ P → Q → P ∧ Q", "the theorem through a claim")
    # Assumption without a matching premise.
    var dnone = dag_theorem(d, "none", implies(dP, dQ))
    _ = dnone.intro()
    n = String()
    try:
        dnone.assumption()
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: no visible assumption matches the target", "no matching assumption")
    _ = bank.committed()


def test_cases_and_obtain() raises:
    """Cases of a disjunction, obtain of an existential, use and variable lookups in their scopes."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var new = dag_theorem(d, "swap", implies(dP | dQ, dQ | dP))
    var dh = new.intro("h")
    var n = String()
    var before = _rows(d)
    try:
        _ = new.cases(new.truth())
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: cases requires evidence of a disjunction", "cases of a non-disjunction")
    assert_true(_rows(d) >= before, "rows")
    var dbranches = new.cases(dh, "hp", "hq")
    assert_equal(new.format(), "swap: 2 obligations\n\n"
                               "goal 2 [open] swap [left]\n"
                               "  h: [local] ⊢ P ∨ Q\n"
                               "  hp: [local] ⊢ P\n"
                               "  ⊢ Q ∨ P\n\n"
                               "goal 3 [open] swap [right]\n"
                               "  h: [local] ⊢ P ∨ Q\n"
                               "  hq: [local] ⊢ Q\n"
                               "  ⊢ Q ∨ P", "two cases")
    assert_equal(dbranches[0].fact().format(), "hp: [local] ⊢ P", "the left case's premise")
    dbranches[0].choose_right()
    dbranches[0].exact(dbranches[0].fact())
    dbranches[1].choose_left()
    dbranches[1].assumption()
    assert_equal(new.finish().format(), "⊢ P ∨ Q → Q ∨ P", "the theorem by cases")
    # Obtain.
    var dnat = d.declare_type("nat")
    var dR = d.symbol("R", dag_arrow(dnat, d.prop_type()))
    var dy = d.bound_var("y", dnat)
    var dz = d.bound_var("z", dnat)
    var dall_r = d.axiom("all_r", forall(dz, implies(dR(dz), dQ)))
    var dhb = dag_theorem(d, "exists_q", implies(dag_exists(dy, dR(dy)), dQ))
    var de1 = dhb.intro("e")
    n = String()
    try:
        _ = dhb.obtain(de1, "w", "w")
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: obtain names its witness and its property differently", "obtain with one name twice")
    var dgot = dhb.obtain(de1, "w", "hw")
    assert_equal(dgot[0].format(), "w", "the witness")
    assert_equal(dgot[1].format(), "hw: [local] ⊢ R(w)", "the witness's property")
    assert_equal(dhb.format(), "exists_q: 1 obligation\n\n"
                               "goal 2 [open] exists_q\n"
                               "  e: [local] ⊢ ∃y:nat. R(y)\n"
                               "  w: nat\n"
                               "  hw: [local] ⊢ R(w)\n"
                               "  ⊢ Q", "the goal under the witness")
    assert_equal(dhb.variable("w").format(), "w", "the witness by name")
    var dused = dhb.use(dall_r, terms=[dgot[0]], using=[dgot[1]])
    assert_equal(dused.format(), "[assuming 1 axiom] [local] ⊢ Q\n  axioms: all_r", "use at the witness")
    dhb.exact(dused)
    assert_equal(dhb.finish().format(), "[assuming 1 axiom] ⊢ (∃y:nat. R(y)) → Q\n"
                                        "  axioms: all_r", "the theorem by obtain")
    _ = bank.committed()


def test_obtain_shared_binder() raises:
    """Obtain of `∃x. φ` when the goal binds the same session variable `x`: finish keeps the goal's binder apart."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dnat = d.declare_type("nat")
    var dR = d.symbol("R", dag_arrow(dnat, d.prop_type()))
    var dx = d.bound_var("x", dnat)
    var new = dag_theorem(d, "exists_same", implies(dag_exists(dx, dR(dx)), dag_exists(dx, dR(dx))))
    var de1 = new.intro("e")
    var dgot = new.obtain(de1, "w", "hw")
    new.witness(dgot[0])
    new.exact(dgot[1])
    assert_equal(new.finish().format(),
                 "⊢ (∃x:nat. R(x)) → (∃x:nat. R(x))", "the theorem by obtain under the goal's binder")
    # The same with the goal's universal binding the variable.
    var dy = d.bound_var("y", dnat)
    var dboth = dag_theorem(d, "exists_all", implies(dag_exists(dy, dR(dy)),
                                                         implies(forall(dy, dR(dy)), dag_exists(dy, dR(dy)))))
    var de2 = dboth.intro("e")
    var dgot2 = dboth.obtain(de2, "w", "hw")
    _ = dboth.intro("all")
    dboth.witness(dgot2[0])
    dboth.exact(dgot2[1])
    assert_equal(dboth.finish().format(),
                 "⊢ (∃y:nat. R(y)) → (∀y:nat. R(y)) → (∃y:nat. R(y))",
                 "the theorem under a universal of the same binder")
    _ = bank.committed()


def test_obtain_renamed_under_locals() raises:
    """Obtain of `∃x. φ` whose body mentions a fixed variable, under a goal binding the same `x`: finish fixes the
    renamed variable under that variable's frame (`_fix_under`). Every intermediate goal is checked, and a finish
    refused at any allowance, the rename included, leaves the draft and the session's rows (G9)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dnat = d.declare_type("nat")
    var dS = d.symbol("S", dag_arrow(dnat, dag_arrow(dnat, d.prop_type())))
    var da = d.bound_var("a", dnat)
    var dx = d.bound_var("x", dnat)
    var new = dag_theorem(d, "exists_under",
                          forall(da, implies(dag_exists(dx, dS(da, dx)), dag_exists(dx, dS(da, dx)))))
    assert_equal(new.format(), "exists_under: 1 obligation\n\n"
                               "goal 0 [open] exists_under\n"
                               "  ⊢ ∀a:nat. (∃x:nat. S(a, x)) → (∃x:nat. S(a, x))", "the goal")
    var dfixed = new.intro_var("a")
    assert_equal(dfixed.format(), "a", "the fixed variable")
    assert_equal(new.format(), "exists_under: 1 obligation\n\n"
                               "goal 1 [open] exists_under\n"
                               "  a: nat\n"
                               "  ⊢ (∃x:nat. S(a, x)) → (∃x:nat. S(a, x))", "the goal under the fixed variable")
    var de1 = new.intro("e")
    assert_equal(new.format(), "exists_under: 1 obligation\n\n"
                               "goal 2 [open] exists_under\n"
                               "  a: nat\n"
                               "  e: [local] ⊢ ∃x:nat. S(a, x)\n"
                               "  ⊢ ∃x:nat. S(a, x)", "the goal under the existence")
    var dgot = new.obtain(de1, "w", "hw")
    assert_equal(dgot[1].format(), "hw: [local] ⊢ S(a, w)", "the witness's property")
    assert_equal(new.format(), "exists_under: 1 obligation\n\n"
                               "goal 3 [open] exists_under\n"
                               "  a: nat\n"
                               "  e: [local] ⊢ ∃x:nat. S(a, x)\n"
                               "  w: nat\n"
                               "  hw: [local] ⊢ S(a, w)\n"
                               "  ⊢ ∃x:nat. S(a, x)", "the goal under the witness")
    new.witness(dgot[0])
    assert_equal(new.format(), "exists_under: 1 obligation\n\n"
                               "goal 4 [open] exists_under\n"
                               "  a: nat\n"
                               "  e: [local] ⊢ ∃x:nat. S(a, x)\n"
                               "  w: nat\n"
                               "  hw: [local] ⊢ S(a, w)\n"
                               "  ⊢ S(a, w)", "the witness's goal")
    new.exact(dgot[1])
    assert_equal(new.format(), "exists_under: ready to finish", "the solved draft")
    var text = new.format()
    var rows = _rows(d)
    var budget = UInt64(0)
    var refusals = 0
    var theorem = Optional[Fact]()
    while True:
        d._state[].budget.remaining = budget
        var n = String()
        var exhausted = False
        try:
            theorem = new.finish()
        except e:
            n = _err(e)
            exhausted = e.kind == LibErrorKind.LIMIT or (
                e.kind == LibErrorKind.KERNEL and e.kernel_kind == ErrorKind.LIMIT)
        d._state[].budget.remaining = 1000000
        if n.byte_length() == 0:
            break
        refusals += 1
        assert_true(exhausted, String("exhaustion: ", n))
        assert_equal(new.format(), text, "a refused finish leaves the draft")
        assert_equal(Int(rows), Int(_rows(d)), "a refused finish leaves no row (G9)")
        budget += 1
    assert_true(refusals > 1, "the finish costs more than one unit")
    assert_equal(theorem.value().format(),
                 "⊢ ∀a:nat. (∃x:nat. S(a, x)) → (∃x:nat. S(a, x))", "the theorem by obtain under a fixed variable")
    _ = bank.committed()


def test_definitions_and_rewriting() raises:
    """Refl and rfl, define and defining_eq, rewrite at a focus, truth, false_elim and contradiction."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dab = d.axiom("ab", da == db)
    var drefl = dag_theorem(d, "refl_fa", df(da) == df(da))
    assert_equal(drefl.refl(da).format(), "⊢ a = a", "refl")
    drefl.rfl()
    assert_equal(drefl.finish().format(), "⊢ f(a) = f(a)", "rfl")
    var dwrong = dag_theorem(d, "wrong", df(da) == df(db))
    var n = String()
    var before = _rows(d)
    try:
        dwrong.rfl()
    except e:
        n = String(e.kind)
    assert_equal(n, "KERNEL", "rfl of different sides")
    assert_equal(Int(before), Int(_rows(d)), "a refused rfl leaves no row (G9)")
    # A rewrite at a focus: f a to f b, its equation a claim.
    var dat = dwrong.lhs().at(da)
    assert_equal(dat.expression().format(), "a", "the focused occurrence")
    var dclaim = dwrong.rewrite("ab_eq", dat, db)
    assert_equal(dwrong.format(), "wrong: 2 obligations\n\n"
                                  "goal 1 [open] ab_eq [claim / ab_eq]\n"
                                  "  ⊢ a = b\n\n"
                                  "goal 2 [open] wrong\n"
                                  "  ab_eq: [claim] [local] ⊢ a = b\n"
                                  "  ⊢ f(b) = f(b)", "the rewritten goal and its claim")
    dclaim.exact(dab)
    dwrong.rfl()
    assert_equal(dwrong.finish().format(), "[assuming 1 axiom] ⊢ f(a) = f(b)\n  axioms: ab", "the theorem by rewriting")
    # Define.
    var ddefined = dag_theorem(d, "defined", df(da) == df(da))
    var dc = ddefined.define("c", df(da))
    assert_equal(ddefined.format(), "defined: 1 obligation\n\n"
                                    "goal 1 [open] defined\n"
                                    "  c: T\n"
                                    "  [local] ⊢ c = f(a)\n"
                                    "  ⊢ f(a) = f(a)", "a local definition in context")
    assert_equal(ddefined.defining_eq(dc).format(), "[local] ⊢ c = f(a)", "its equation")
    n = String()
    try:
        _ = ddefined.defining_eq(da)
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: symbol is not a definition in this proof", "defining_eq of a constant")
    ddefined.rfl()
    assert_equal(ddefined.finish().format(), "⊢ f(a) = f(a)", "the theorem through a definition")
    # Contradiction, false_elim and truth.
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dabsurd = dag_theorem(d, "absurd", implies(dP, implies(~dP, dQ)))
    var dhp = dabsurd.intro("hp")
    var dhn = dabsurd.intro("hn")
    assert_equal(dabsurd.truth().format(), "[local] ⊢ True", "truth")
    var dbottom = dabsurd.contradiction(dhn, dhp)
    assert_equal(dbottom.format(), "[local] ⊢ False", "contradiction")
    var dq = dabsurd.false_elim(dbottom, dQ)
    assert_equal(dq.format(), "[local] ⊢ Q", "false_elim")
    dabsurd.exact(dq)
    assert_equal(dabsurd.finish().format(), "⊢ P → ¬P → Q", "the theorem by contradiction")
    _ = bank.committed()


def test_apply_and_suggest() raises:
    """Use and apply with inferred and explicit arguments, premise goals, diagnostics, and suggest."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var dU = d.declare_type("U")
    var da = d.symbol("a", dT)
    var db = d.symbol("b", dT)
    var du = d.symbol("u", dU)
    var df = d.symbol("f", dag_arrow(dT, dT))
    var dg = d.symbol("g", dag_arrow(dU, dU))
    var dP = d.symbol("P", dag_arrow(dT, d.prop_type()))
    var dQ = d.symbol("Q", dag_arrow(dT, d.prop_type()))
    var dx = d.bound_var("x", dT)
    var dstep = d.axiom("step", forall(dx, implies(dP(dx), dQ(dx))))
    var dpa = d.axiom("pa", dP(da))
    # Apply with an inferred argument: the premise becomes a goal.
    var dgoal = dag_theorem(d, "qa", dQ(da))
    var dpremises = dgoal.apply(dstep)
    assert_equal(len(dpremises), 1, "one premise goal")
    assert_equal(dgoal.format(), "qa: 1 obligation\n\ngoal 1 [open] qa [premise_1]\n  ⊢ P(a)", "the premise goal")
    var dobligations = dgoal.obligations()
    assert_equal(_joined(dobligations[0].path()), "premise_1", "the premise goal's path")
    dpremises[0].exact(dpa)
    assert_equal(dgoal.finish().format(), "[assuming 2 axioms] ⊢ Q(a)\n  axioms: step, pa", "the theorem by apply")
    # Use with explicit arguments, and apply with all premises supplied.
    var dused = dag_theorem(d, "used", dQ(da))
    var dinstance = dused.use(dstep, terms=[da], using=[dused.use(dpa)])
    assert_equal(dinstance.format(), "[assuming 2 axioms] ⊢ Q(a)\n  axioms: step, pa", "use with a term and a premise")
    var n = String()
    try:
        _ = dused.use(dstep, using=[dused.use(dpa)])
    except e:
        n = _err(e)
    assert_equal(n,
                 "SHAPE: supply the next universal argument before its premises",
                 "use with a premise before its universal's argument")
    assert_equal(len(dused.apply(dstep, terms=[da], using=[dused.use(dpa)])), 0, "a solved application")
    assert_equal(dused.finish().format(), "[assuming 2 axioms] ⊢ Q(a)\n"
                                          "  axioms: step, pa", "the theorem by a solved application")
    # A conclusion that does not match.
    var dother = dag_theorem(d, "other", dP(db))
    n = String()
    var before = _rows(d)
    try:
        _ = dother.apply(dstep)
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: rigid expression atoms do not match", "apply of another conclusion")
    assert_equal(Int(before), Int(_rows(d)), "a refused apply leaves no row (G9)")
    # Diagnostics: conflicting term and type parameters, and an extra premise.
    var dA = d.type_var("A")
    var dh = d.bound_var("h", dag_arrow(dA, dA))
    var dxa = d.bound_var("xa", dA)
    var dlaw = d.axiom("guarded", forall(dh, forall(dxa, implies(dxa == dxa, dh(dxa) == dxa))))
    var dtarget = dag_theorem(d, "parameters", df(da) == da)
    n = String()
    try:
        _ = dtarget.apply(dlaw, terms=[df, db])
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: apply: conflicting term parameter xa", "a conflicting term parameter")
    n = String()
    try:
        _ = dtarget.apply(dlaw, terms=[dg, du])
    except e:
        n = _err(e)
    assert_equal(n, "NO_MATCH: apply: conflicting type parameter A", "a conflicting type parameter")
    n = String()
    try:
        _ = dtarget.apply(dlaw, using=[dtarget.refl(da), dtarget.refl(da)])
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: apply accepts at most 1 premise facts; supplied 2", "an extra premise")
    assert_equal(len(dtarget.apply(dlaw, using=[dtarget.refl(da)])), 0, "the generic law applied")
    assert_equal(dtarget.finish().format(), "[assuming 1 axiom] ⊢ f(a) = a\n"
                                            "  axioms: guarded", "the theorem by the generic law")
    # Suggest: the registered facts that apply, in registration order, with their premises.
    var dsg = dag_theorem(d, "suggested", dQ(da))
    var dfound = dsg.suggest()
    assert_equal(len(dfound), 3, "the number of suggestions")
    var names: List[String] = ["step", "qa", "used"]
    var premise_counts: List[Int] = [1, 0, 0]
    for i in range(len(dfound)):
        assert_equal(dfound[i].name(), names[i], String("suggestion ", i))
        assert_equal(len(dfound[i].premises()), premise_counts[i], "its premises")
    assert_equal(dfound[0].premises()[0].format(), "P(a)", "a suggested premise")
    var dapplied = dsg.apply(dfound[0])
    assert_equal(dsg.format(), "suggested: 1 obligation\n\n"
                               "goal 1 [open] suggested [premise_1]\n"
                               "  ⊢ P(a)", "a suggestion applied")
    _ = dapplied
    _ = bank.committed()


def test_type_argument_scope() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = dag_proof(d)
    var a = p.type_var("A")
    var b = p.type_var("B")
    var q = dag_proof(d)
    var c = q.type_var("A")
    var plain = d.type_var("Global")
    d.validate_type_arguments([dag_arrow(a, b), plain])
    var refused = False
    try:
        d.validate_type_arguments([dag_arrow(a, plain), dag_arrow(plain, c)])
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a composite argument cannot hide a foreign rigid header")
    var domain = dag_arrow(a, plain)
    var codomain = dag_arrow(plain, c)
    var before = d._marks().ws.counts[T_NODE]
    refused = False
    try:
        _ = dag_arrow(domain, codomain)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the arrow constructor itself checks parameters below both argument roots")
    assert_equal(d._marks().ws.counts[T_NODE], before, "a refused arrow adds no kernel node")
    _ = dag_arrow(domain, dag_arrow(plain, b))
    var tx = d.transaction()
    var r = dag_proof(d)
    var fresh = r.type_var("New")
    var kept = tx.commit(types=[fresh]).types()[0]
    d.validate_type_arguments([kept])
    refused = False
    try:
        d.validate_type_arguments([a, kept])
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a commit preserves a rigid parameter's scope")


def test_forward_scheme() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var number = d.declare_type("value")
    var tx = d.transaction()
    var forward = dag_proof(d)
    _ = forward.type_var("Unused")
    var used = forward.type_var("Used")
    var x = d.bound_var("x", used)
    var identity = dag_lambda(x, x)
    var result = forward.finish(forward.refl(identity))
    var scheme = tx.commit(steps=[result]).steps()[0]
    var check = dag_proof(d)
    var wrong = False
    try:
        _ = check.use(scheme, type_args=[number])
    except e:
        wrong = e.kind == LibErrorKind.SHAPE
    assert_true(wrong, "an unused header parameter still requires an argument")
    var instance = check.use(scheme, type_args=[d.prop_type(), number])
    var z = d.bound_var("z", number)
    var expected = dag_lambda(z, z)
    assert_equal(instance.statement().node(), (expected == expected).node())
    assert_equal(len(instance.axioms()), 0)


def test_declaration_headers() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var scheme = dag_proof(d)
    var b = scheme.type_var("B")
    var a = scheme.type_var("A")
    var x = d.bound_var("x", a)
    var id = dag_lambda(x, x)
    var invalid: List[List[TypeExpr]] = [[a, a], [b], [d.prop_type()]]
    for header in invalid:
        var refused = False
        try:
            _ = d.define("identity", id, header_params=Optional(header.copy()))
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a declaration requires distinct variables covering its body")
    var dh: List[TypeExpr] = [b, a]
    var identity = d.define("identity", id, header_params=Optional(dh^))
    var number = d.declare_type("number")
    var args = identity.equation().type_params()
    assert_equal(len(args), 2)
    assert_equal(args[0].format(), "B")
    assert_equal(args[1].format(), "A")
    var concrete = identity.symbol([d.prop_type(), number])
    assert_equal(concrete.node(), d.import_symbol("identity", [number]).node())
    var ah: List[TypeExpr] = [a, b]
    var h = d.axiom("truth_scheme", d.true_(), header_params=Optional(ah^))
    var fact = dag_proof(d)
    var used = fact.use(h, type_args=[number, d.prop_type()])
    assert_equal(used.statement().node(), d.true_().node())
    assert_true("[A, B] ⊢ " in h.format(), "fact formatting preserves caller order and unused parameters")
    var incomplete = False
    try:
        _ = fact.use(h, type_args=[number])
    except e:
        incomplete = e.kind == LibErrorKind.SHAPE
    assert_true(incomplete, "typed proof use requires even unused arguments")


def test_unfold_explicit_definition_arguments() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var author = dag_proof(d)
    var unused = author.type_var("Unused")
    var used = author.type_var("Used")
    var x = d.bound_var("x", used)
    var header: List[TypeExpr] = [unused, used]
    var identity = d.define("explicit_id", dag_lambda(x, x), header_params=Optional(header^))
    var first = d.declare_type("first")
    var second = d.declare_type("second")
    var p = d.true_()
    var left = identity.symbol([first, d.prop_type()])
    var right = identity.symbol([second, d.prop_type()])
    assert_equal(left.node(), right.node(), "the kernel erases the first parameter")
    var proof = dag_theorem(d, "unfold_identity", left(p) == right(p))
    _ = proof.lhs().unfold(identity)
    _ = proof.rhs().unfold(identity)
    proof.rfl()
    assert_equal(len(proof.finish().axioms()), 0)

    var only_unused: List[TypeExpr] = [unused]
    var truth = d.define("explicit_truth", p, header_params=Optional(only_unused^))
    var transaction = d.transaction()
    var symbol = truth.symbol([first])
    var kept = transaction.commit(exprs=[symbol]).expressions()[0]
    var retained = dag_theorem(d, "unfold_truth", kept == p)
    _ = retained.lhs().unfold(truth)
    retained.rfl()
    assert_equal(len(retained.finish().axioms()), 0)


def test_header_type_order() raises:
    """Positional type arguments follow the header's type_var order, not the statement's order of use."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dT = d.declare_type("T")
    var dU = d.declare_type("U")
    var da = d.symbol("a", dT)
    var du = d.symbol("u", dU)
    var new = dag_theorem(d, "pair_refl")
    var dB = new.type_var("B")
    var dA = new.type_var("A")
    var dx = d.bound_var("x", dA)
    var dy = d.bound_var("y", dB)
    new.goal(forall(dx, forall(dy, (dx == dx) & (dy == dy))))
    assert_equal(new.format(), "pair_refl: 1 obligation\n\n"
                               "goal 0 [open] pair_refl\n"
                               "  type B\n"
                               "  type A\n"
                               "  ⊢ ∀x:A. ∀y:B. x = x ∧ y = y", "a header with its type parameters")
    _ = new.intro_var("x")
    _ = new.intro_var("y")
    var dparts = new.split()
    dparts[0].rfl()
    dparts[1].rfl()
    var df = new.finish()
    assert_equal(new.format_fact(df), "[B, A] ⊢ ∀x:A. ∀y:B. x = x ∧ y = y", "the generic theorem")
    # Header order: B first, then A.
    var dused = dag_theorem(d, "used_pair", (da == da) & (du == du))
    var dinstance = dused.use(df, type_args=[dU, dT], terms=[da, du])
    assert_equal(dinstance.format(), "⊢ a = a ∧ u = u", "use with header-ordered type arguments")
    var n = String()
    try:
        _ = dused.use(df, type_args=[dT, dU], terms=[da, du])
    except e:
        n = String(e.kind)
    assert_equal(n, "KERNEL", "type arguments in the statement's order")
    assert_equal(len(dused.apply(df, type_args=[dU, dT], terms=[da, du])), 0, "apply with header-ordered types")
    assert_equal(dused.finish().format(), "⊢ a = a ∧ u = u", "the instance's theorem")
    _ = bank.committed()


def test_suggest_order_with_import() raises:
    """Suggest lists registered facts in registration order: a theorem, then an import registered after it."""
    # The session over a snapshot holding the axioms `base: a = a` and `dup: a = a`.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    var lib = Session.open(_snapshot(bank^, w, 0, core_end))
    var lt = lib.declare_type("T")
    var la = lib.symbol("a", lt)
    _ = lib.axiom("base", la == la)
    _ = lib.axiom("dup", la == la)
    var d = Session.open(lib.seal())
    _ = d.import_type("T")
    var da = d.import_symbol("a")
    # A theorem, then the import.
    var dthm = dag_theorem(d, "thm", da == da)
    dthm.rfl()
    var dthm_fact = dthm.finish()
    _ = d.import_fact("base")
    var dsg = dag_theorem(d, "suggested", da == da)
    var dfound = dsg.suggest()
    assert_equal(len(dfound), 2, "the theorem and the import")
    var names: List[String] = ["thm", "base"]
    for i in range(len(dfound)):
        assert_equal(dfound[i].name(), names[i], String("suggestion ", i))
    # Importing a registered import again returns it.
    assert_equal(d.import_fact("base").format(), "[axiom] ⊢ a = a\n  axioms: base", "a second import")
    # The session's own registered fact reads as the one it registered; the import as the snapshot's.
    var own = d.fact("thm")
    assert_equal(Int(own._decl), Int(dthm_fact._decl), "a registered theorem by name")
    assert_equal(Int(own._statement), Int(dthm_fact._statement), "its stored statement")
    assert_equal(Int(d.fact("base")._generation), 0, "the import reads as the snapshot's")
    # A name the session registered for its own fact refuses the snapshot's fact of that name.
    _ = d.axiom("dup", da == da)
    var shape = -1
    try:
        _ = d.import_fact("dup")
    except e:
        shape = Int(e.kind.code)
    assert_equal(shape, Int(LibErrorKind.SHAPE.code), "an import under another fact's name")


def test_truncation_drops_header() raises:
    """A truncation that drops a theorem drops its header order and origin: a later theorem reusing its declaration
    id inherits neither (G9)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var c = d.symbol("c", t)
    var marks = _Marks(d._state[].ws[][].mark(), d._state[].engine.mark())
    var generic = dag_theorem(d, "generic")
    var b = generic.type_var("B")
    var a = generic.type_var("A")
    var x = d.bound_var("x", a)
    var y = d.bound_var("y", b)
    generic.goal(forall(x, forall(y, (x == x) & (y == y))))
    _ = generic.intro_var("x")
    _ = generic.intro_var("y")
    var parts = generic.split()
    parts[0].rfl()
    parts[1].rfl()
    var dropped = generic.finish()
    assert_true(Int(dropped._decl) in d._state[].tables.header_params, "the generic theorem's header order is recorded")
    # Measure the same session with and without this one header, independently of the proof's bank rows.
    ref st = d._state[]
    var costs = (d.fork_cost(), st.tables.snapshot_cost(), _remap_cost(st))
    var params = st.tables.header_params.remove(Int(dropped._decl))
    assert_equal(len(params), 2)
    assert_equal(costs[0] - d.fork_cost(), UInt64(3))
    assert_equal(costs[1] - st.tables.snapshot_cost(), UInt64(3))
    assert_equal(costs[2] - _remap_cost(st), UInt64(3))
    st.tables.header_params.set(Int(dropped._decl), [params[0]])
    assert_equal(d.fork_cost(), costs[0] - 1)
    st.tables.header_params.set(Int(dropped._decl), params^)
    assert_equal(d.fork_cost(), costs[0], "replacing an existing header updates its cost once")
    # Exhaustion before remapping leaves the transaction open. The extra unit permits a same-handle retry.
    var remaining = d.work_remaining()
    d.spend(remaining - costs[1] - costs[2] + 1)
    var tx = d.transaction()
    var limited = False
    try:
        _ = tx.commit()
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the commit accounts for the header before touching the parent")
    d.add_work(1)
    _ = tx.commit()
    d.add_work(remaining - d.work_remaining())
    _rollback(d._state[], marks)
    assert_true(Int(dropped._decl) not in d._state[].tables.header_params, "the dropped header order goes")
    assert_true(Int(dropped._decl) not in d._state[].tables.origin, "the dropped origin goes")
    var plain = dag_theorem(d, "plain", c == c)
    plain.rfl()
    var kept = plain.finish()
    assert_equal(Int(kept._decl), Int(dropped._decl), "the later theorem reuses the dropped declaration id")
    assert_true(Int(kept._decl) not in d._state[].tables.header_params, "no inherited header order")
    var gone = -1
    try:
        _ = d.fact("generic")
    except e:
        gone = Int(e.kind.code)
    assert_equal(gone, Int(LibErrorKind.NO_MATCH.code), "the dropped theorem's name goes")
    assert_equal(Int(d.fact("plain")._decl), Int(kept._decl), "the later theorem is found")
    _ = bank.committed()


def test_header_scopes() raises:
    """Each proof's type parameters are its own: two proofs' `A` differ, one is refused in the other, sorts print
    normalized, and a generic axiom over a session type variable is used at a header's `A`."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp1 = dag_theorem(d, "p1")
    var dA1 = dp1.type_var("A")
    var dp2 = dag_theorem(d, "p2")
    var dA2 = dp2.type_var("A")
    assert_true(dA1.node() != dA2.node(), "two proofs' A differ")
    var dx1 = d.bound_var("x1", dA1)
    var n = String()
    try:
        dp2.goal(forall(dx1, dx1 == dx1))
    except e:
        n = _err(e)
    assert_equal(n, "SHAPE: type parameter is outside its owning proof scope", "another proof's type parameter")
    var dx2 = d.bound_var("x2", dA2)
    dp2.goal(forall(dx2, dx2 == dx2))
    assert_equal(dp2.format(), "p2: 1 obligation\n\ngoal 0 [open] p2\n  type A\n  ⊢ ∀x2:A. x2 = x2", "a header's own A")
    # Sorts given out of order and repeated print normalized.
    var dc1 = d.class_("C1")
    _ = dc1.type_var("c")
    var dC1 = dc1.finish(d.true_())
    var dc2 = d.class_("C2")
    _ = dc2.type_var("c")
    var dC2 = dc2.finish(d.true_())
    var dp3 = dag_theorem(d, "p3")
    _ = dp3.type_var("S", [dC2, dC1, dC2])
    var dR = dp3.type_var("R")
    var dy = d.bound_var("y", dR)
    dp3.goal(forall(dy, dy == dy))
    assert_equal(dp3.format(), "p3: 1 obligation\n\n"
                               "goal 0 [open] p3\n"
                               "  type S{C2, C1}\n"
                               "  type R\n"
                               "  ⊢ ∀y:R. y = y", "a sorted header parameter")
    # A generic axiom over the session's type variable A, used at a header's A.
    var sA = d.type_var("A")
    var dz = d.bound_var("z", sA)
    var dgen = d.axiom("gen", forall(dz, dz == dz))
    var dp4 = dag_theorem(d, "p4")
    var dA4 = dp4.type_var("A")
    assert_true(dA4.node() != sA.node(), "a header's A is not the session's A")
    var dv = d.bound_var("v", dA4)
    dp4.goal(forall(dv, dv == dv))
    _ = dp4.intro_var("t")
    var dinst = dp4.use(dgen, type_args=[dA4], terms=[dp4.variable("t")])
    assert_equal(dinst.format(), "[assuming 1 axiom] [local] ⊢ t = t\n  axioms: gen", "a generic axiom at a header's A")
    dp4.exact(dinst)
    assert_equal(dp4.format_fact(dp4.finish()), "[assuming 1 axiom] [A] ⊢ ∀v:A. v = v\n"
                                                "  axioms: gen", "the theorem over the header's A")
    _ = bank.committed()


def test_type_var_limit() raises:
    """A header type parameter is declared whole or not at all (G9): at every allowance below what it needs, `type_var`
    is refused with LIMIT, leaving no parameter and no node behind, until one suffices."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var c = cb.finish(d.true_())
    var p = dag_theorem(d, "limited")
    var full = d._state[].budget.remaining
    var declared = False
    var refused = 0
    for k in range(0, 100_000):
        var params = len(p._state[].params)
        var bank_view = d._state[].ws[][].view()
        var nodes = bank_view.counts_at(bank_view.top())[T_NODE]
        d._state[].budget.remaining = UInt64(k)
        try:
            _ = p.type_var("A", [c])
            declared = True
        except e:
            assert_equal(Int(e.kind.code), Int(LibErrorKind.LIMIT.code), "refused by the allowance")
            assert_equal(len(p._state[].params), params, "no parameter left behind")
            var after = d._state[].ws[][].view()
            assert_equal(Int(after.counts_at(after.top())[T_NODE]), Int(nodes), "no node left behind")
            refused += 1
        d._state[].budget.remaining = full
        if declared:
            break
    assert_true(declared and refused > 0, "declared once the allowance suffices, refused below it")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_have_and_lookups()
    test_cases_and_obtain()
    test_obtain_shared_binder()
    test_obtain_renamed_under_locals()
    test_definitions_and_rewriting()
    test_apply_and_suggest()
    test_declaration_headers()
    test_unfold_explicit_definition_arguments()
    test_header_type_order()
    test_forward_scheme()
    test_type_argument_scope()
    test_suggest_order_with_import()
    test_truncation_drops_header()
    test_header_scopes()
    test_type_var_limit()
    print("test_dag_proof_rules: ok")


def main() raises:
    run()
