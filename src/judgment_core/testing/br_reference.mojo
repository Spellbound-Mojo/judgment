"""The independent reference check of bridge-rule macros (KC1.14; deduction page; sequents page, Theorem Q-25).

`br_verdict` judges one `br_format.Macro`, the expansion that `br_expand`
writes for a proof row, against the bank it was read from. It shares no
code with the checker (`judgment_core.checker*`) or with the generator
(`br_expand`), as ground rule G16 asks: it reads the bank through
`termbank.dag`'s `DagView` alone, and its terms live in the reference
checker's hash-consed arena (`reference_checker._Ref`), whose maps,
typing, β-normal form and sort machinery were written for the reference
row check. The generator's claims are untrusted: every step's judgment is
computed here from its rule, its premises and its operands, and compared
with the claim.

**Judgments.** A step's judgment is `E ⊩ φ` (Definition Q-18): a set of
locals (a local of the bank, or a fresh local of the macro), a set of
hypotheses (canonical propositions) and a canonical conclusion, with the
records of Definitions D-4, D-5 and Y-13 beside it: its declarations, its
home as a version vector, and its sort hypotheses. A premise row is read as
its stored `E(s) ⊩ φ` with its stored records; a natural-deduction premise
only when its entry set is empty (Definition LC-21(2)). Propositions are
read canonically (`N`), as the deduction page reads them, so a claim or an
operand proposition is normalized before it is compared.

**Fresh syntax.** Fresh nodes are certified into the arena children
first; their types and propositions are checked where a rule uses them. A
fresh local (`REF_LOCAL`) gets the arena payload `2³² + k`, above every
`LOCAL` row id, so it never meets a bank local; a fresh node of the local
head names a bank local by its row, which the view must hold.

**The rules** are those of the deduction page, with (Weak) by inclusion
of entries (the deduction page's (Weak)), (Transport) and (InstType) primitive, and
`of_class` (Definition Y-14); `br_format` gives each rule's operand
layout. (Conv) is decided only when both sides have one β-normal form; a
step that needs δ-unfolding, and `unconstrain`, raise `UNSUPPORTED`. A
(Use) step reads the statement of an `Axiom` or `Proven` declaration, or
of a `Definition` (its equation), at part 0; other parts raise
`UNSUPPORTED`.

**Records.** A step's declarations are its premises' with the rule's own
(the declaration (Use) cites, the class of `of_class`, the unfolding set
of (Conv), and the evidence of a membership: `of_class`'s, and the
admissibility of the type arguments of (Use) and (InstType)). Its home is
the join of the root theory, its premises' homes, `T_d⁺` for those own
declarations, and the homes of the terms and types it mentions (its
conclusion, its entries and its operands). Its sort hypotheses are its
premises' with the sort of every sorted type variable that its premises
and operands have and its judgment lacks (Definition Y-13's In); for
(InstType), In is Definition Q-8's: the premise's variables outside
`dom θ`, with those of `θ(α)` for each `α ∈ dom θ` the premise has.

**The final obligation** (Theorems Q-25 and Q-26): the macro's case
fits the row's kind, its step count is within `bound(line, peel)`, the
last step's judgment is the row's `E(s) ⊩ φ`, its declarations are among
the row's, its home is included in the row's, and each of its sort
hypotheses is the row's or redundant for the row (entailed by the sort of a
variable the row keeps, or witnessed in the row's home), with the
evidence of that redundancy among the row's declarations.
"""
from std.collections import Dict

from termbank.dag import (
    DECL_AXIOM, DECL_CLASS, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DECL_PROVEN, DECL_SPECIFICATION,
    DECL_TYPE_DEFINITION, DEP_DECL, DEP_LOCAL, DEP_SORT, DagView, DeclId, HeadId, LocalId, NodeId, ProofId, T_DECL,
    T_HEAD, T_LOCAL, T_NODE, T_PROOF, TheoryId,
)

from .br_format import (
    BR_AND_E1, BR_AND_E2, BR_AND_I, BR_CONG, BR_CONV, BR_FALSE_E, BR_FORALL_E, BR_FORALL_I, BR_HYP, BR_IMP_E,
    BR_IMP_I, BR_INST_TYPE, BR_OF_CLASS, BR_OR_E, BR_OR_I1, BR_OR_I2, BR_REFL, BR_SUBST, BR_SYM, BR_TRANS,
    BR_TRANSPORT, BR_TRUE_I, BR_USE, BR_WEAK_E, BR_XI, CASE_USE, ENTRY_HYP, ENTRY_LOCAL, EntryRef, JRef, J_ROW,
    J_STEP, LocalRef, Macro, REF_BANK, REF_FRESH, REF_LOCAL, Step, TermRef, bound, case_fits,
)
from .reference_checker import _Ref

# Proof node kinds (TD1.8) whose operands name premise rows, imported and pinned by `_pin_codes` (K1.13).
from termbank.dag import (
    RULE_ABS_THM, RULE_APP_THM, RULE_DEDUCT_ANTISYM, RULE_EQ_MP, RULE_LIFT, RULE_PROVE_HYP, RULE_SUBST, RULE_SYM,
    RULE_TRANS,
)


@always_inline
def _pin_codes():
    # K1.13: the reference pins the TD1.8 and TD1.7 codes it imports to their literal values, so an edit to
    # `termbank.dag.kinds` cannot move the checker's numbering and the reference's together.
    comptime assert RULE_ABS_THM == 0x04, "TD1.8 code of RULE_ABS_THM"
    comptime assert RULE_APP_THM == 0x03, "TD1.8 code of RULE_APP_THM"
    comptime assert RULE_DEDUCT_ANTISYM == 0x08, "TD1.8 code of RULE_DEDUCT_ANTISYM"
    comptime assert RULE_EQ_MP == 0x07, "TD1.8 code of RULE_EQ_MP"
    comptime assert RULE_LIFT == 0x20, "TD1.8 code of RULE_LIFT"
    comptime assert RULE_PROVE_HYP == 0x09, "TD1.8 code of RULE_PROVE_HYP"
    comptime assert RULE_SUBST == 0x0A, "TD1.8 code of RULE_SUBST"
    comptime assert RULE_SYM == 0x01, "TD1.8 code of RULE_SYM"
    comptime assert RULE_TRANS == 0x02, "TD1.8 code of RULE_TRANS"
    comptime assert DEP_DECL == 1, "TD1.7 tag of DEP_DECL"
    comptime assert DEP_LOCAL == 3, "TD1.7 tag of DEP_LOCAL"
    comptime assert DEP_SORT == 2, "TD1.7 tag of DEP_SORT"


comptime _NO_LOCAL: UInt64 = UInt64.MAX

comptime FRESH_LOCAL: UInt64 = UInt64(1) << 63
"""In a local's key, the bit of a fresh local: keys are a bank `LocalId` (below 2^32) or `FRESH_LOCAL | k`."""


def _malformed(what: String) -> Error:
    # A declaration that is not of the form its kind names: the checker's theory pass refuses it, so a row never
    # cites it.
    return Error(String("INTERNAL: ", what))


# ----------------------------------------------------------------------------- sorted sets


def _put[T: Comparable & ImplicitlyCopyable](mut xs: List[T], x: T):
    # Insert into a sorted set.
    var i = 0
    while i < len(xs) and xs[i] < x:
        i += 1
    if i < len(xs) and xs[i] == x:
        return
    xs.insert(i, x)


def _has[T: Equatable & ImplicitlyCopyable](xs: List[T], x: T) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False


def _sub[T: Equatable & ImplicitlyCopyable](a: List[T], b: List[T]) -> Bool:
    for x in a:
        if not _has(b, x):
            return False
    return True


def _same[T: Equatable & ImplicitlyCopyable](a: List[T], b: List[T]) -> Bool:
    # Equal as sets, for lists without repeats.
    return len(a) == len(b) and _sub(a, b)


# ----------------------------------------------------------------------------- judgments


struct _J(Copyable, Movable):
    # E ⊩ φ with its records. Locals are keys: a bank `LocalId`, or `FRESH_LOCAL | k` for `fresh_locals[k]`.
    var locals: List[UInt64]
    var hyps: List[Int]
    var concl: Int
    var decls: List[UInt32]
    var home: Dict[UInt32, UInt32]
    var sorts: List[Int]
    """Sort hypotheses: arena nodes whose class atoms are the sort (a sorted type variable, or a stored sort node)."""

    def __init__(out self):
        self.locals = List[UInt64]()
        self.hyps = List[Int]()
        self.concl = -1
        self.decls = List[UInt32]()
        self.home = Dict[UInt32, UInt32]()
        self.sorts = List[Int]()


struct _BR(Movable):
    var r: _Ref
    var fresh: List[Int]
    """The arena nodes of the macro's fresh nodes."""
    var nfresh_locals: Int
    var fresh_payloads: List[UInt64]
    """The arena payload of each fresh local: `2³² + k`, above every `LOCAL` row id, so it names no bank local."""
    var fresh_keys: Dict[UInt64, UInt64]
    """Arena payload → key, for the fresh locals."""
    var row: ProofId
    var theory: Dict[UInt32, UInt32]
    """The version vector of the theory of the row's context: memberships are decided there."""
    var premise_rows: List[UInt32]
    var js: List[_J]
    var why: String

    def __init__(out self, view: DagView, row: ProofId, plain_known: Bool = False) raises:
        self.r = _Ref(view)
        self.r.plain_known = plain_known
        self.fresh = List[Int]()
        self.nfresh_locals = 0
        self.fresh_payloads = List[UInt64]()
        self.fresh_keys = Dict[UInt64, UInt64]()
        self.row = row
        self.theory = Dict[UInt32, UInt32]()
        self.premise_rows = List[UInt32]()
        self.js = List[_J]()
        self.why = String()

    def refuse(mut self, why: String) -> Bool:
        if self.why.byte_length() == 0:
            self.why = why
        return False

    # ------------------------------------------------------------------------- terms and locals

    def term(mut self, t: TermRef) raises -> Int:
        # A bank node or an earlier fresh node, in the arena; -1 for a reference that names neither.
        if t.kind == REF_BANK:
            if t.index >= self.r.view.count[T_NODE]():
                return -1
            return self.r.load(NodeId(t.index))
        if t.kind == REF_FRESH and Int(t.index) < len(self.fresh):
            return self.fresh[Int(t.index)]
        if t.kind == REF_LOCAL and Int(t.index) < self.nfresh_locals:
            return self.lnode(FRESH_LOCAL | UInt64(t.index))
        return -1

    def build_fresh(mut self, m: Macro) raises -> Bool:
        # Certify the macro's fresh nodes into the arena (children before parents), then its fresh locals' types.
        var heads = self.r.view.count[T_HEAD]()
        self.nfresh_locals = len(m.fresh_locals)
        for k in range(self.nfresh_locals):
            var payload = (UInt64(1) << 32) + UInt64(k)
            self.fresh_payloads.append(payload)
            self.fresh_keys[payload] = FRESH_LOCAL | UInt64(k)
        for k in range(len(m.fresh_nodes)):
            ref n = m.fresh_nodes[k]
            if n.head >= heads:
                return self.refuse(String("fresh node ", k, ": no such head"))
            if n.head == self.r.core.local:
                if n.payload >= UInt64(self.r.view.count[T_LOCAL]()) or len(n.children) != 0:
                    return self.refuse(String("fresh node ", k, ": a local node that names no local of the bank"))
            var ks = List[Int]()
            for c in n.children:
                var x = self.term(c)
                if x < 0:
                    return self.refuse(String("fresh node ", k, ": a child that is not a bank node or an earlier fresh node"))
                ks.append(x)
            _ = self.r.classify(n.head)
            self.fresh.append(self.r.make(n.head, n.payload, ks))
        for k in range(len(m.fresh_locals)):
            var ty = self.term(m.fresh_locals[k])
            if ty < 0 or not self.r.is_type(ty):
                return self.refuse(String("fresh local ", k, ": its type is not a type"))
            self.r.fresh_types[self.fresh_payloads[k]] = ty
        return True

    def key(mut self, l: LocalRef) raises -> UInt64:
        # A local's key, or `_NO_LOCAL` when it names no local.
        if l.kind == REF_FRESH:
            if Int(l.index) >= self.nfresh_locals:
                return _NO_LOCAL
            return FRESH_LOCAL | UInt64(l.index)
        if l.kind != REF_BANK or l.index >= self.r.view.count[T_LOCAL]():
            return _NO_LOCAL
        return UInt64(l.index)

    def payload(mut self, key: UInt64) raises -> UInt64:
        # The payload of a local's node in the arena.
        if key & FRESH_LOCAL != 0:
            return self.fresh_payloads[Int(key ^ FRESH_LOCAL)]
        return key

    def lnode(mut self, key: UInt64) raises -> Int:
        return self.r.make(self.r.core.local, self.payload(key), List[Int]())

    def ltype(mut self, key: UInt64) raises -> Int:
        return self.r.local_type(self.payload(key))

    def locals_in(mut self, t: Int) raises -> List[UInt64]:
        # The locals of a term, as keys.
        var out = List[UInt64]()
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [t]
        while len(stack) > 0:
            var n = stack.pop()
            if n in seen:
                continue
            seen[n] = True
            self.r.tick()
            if self.r.head[n] == self.r.core.local:
                var p = self.r.payload[n]
                var fresh = self.fresh_keys.get(p)
                if fresh:
                    _put(out, fresh.value())
                else:
                    if p >= UInt64(self.r.view.count[T_LOCAL]()):
                        raise Error("INTERNAL: a local node whose payload names no local of the view")
                    _put(out, p)
                continue
            for q in range(self.r.count[n]):
                stack.append(self.r.kid(n, q))
        return out^

    def typed(mut self, t: Int, locals: List[UInt64]) raises -> Int:
        # The type of a bound-closed, well-typed term whose locals lie in `locals`; -1 otherwise.
        if t < 0:
            return -1
        var ty = self.r.closed_type(t)
        if ty < 0:
            return -1
        if not _sub(self.locals_in(t), locals):
            return -1
        return ty

    def prop_in(mut self, t: Int, locals: List[UInt64]) raises -> Int:
        # A proposition of a context with these locals, read canonically; -1 otherwise.
        if self.typed(t, locals) != self.r.prop():
            return -1
        return self.r.norm(t)

    def entry_set(mut self, es: List[EntryRef], mut j: _J) raises -> Bool:
        # An entry set (Definition Q-18): its locals and its hypotheses, each hypothesis a proposition over its locals.
        for e in es:
            if e.kind == ENTRY_LOCAL:
                var k = self.key(e.local)
                if k == _NO_LOCAL:
                    return self.refuse("an entry names no local")
                _put(j.locals, k)
            elif e.kind != ENTRY_HYP:
                return self.refuse("an entry of no kind")
        for e in es:
            if e.kind == ENTRY_HYP:
                var a = self.prop_in(self.term(e.prop), j.locals)
                if a < 0:
                    return self.refuse("a hypothesis entry that is not a proposition over the entry set's locals")
                _put(j.hyps, a)
        for l in j.locals:
            if not self.r.is_type(self.ltype(l)):
                return self.refuse("a local entry whose type is not a type")
        return True

    def same_entries(mut self, a: _J, b: _J) -> Bool:
        return _same(a.locals, b.locals) and _same(a.hyps, b.hyps)

    # ------------------------------------------------------------------------- records

    def tv(mut self, j: _J, mut out: List[Int]) raises:
        # Definition Y-13's tv of a judgment: the sorted type variables of its conclusion, hypotheses and locals' types.
        self.r.sorted_tvars(j.concl, out)
        for h in j.hyps:
            self.r.sorted_tvars(h, out)
        for l in j.locals:
            self.r.sorted_tvars(self.ltype(l), out)

    def all_tvars(mut self, j: _J) raises -> List[Int]:
        # Every type variable of a judgment, sorted or not (Definition Q-8's TV).
        var out = List[Int]()
        var terms: List[Int] = [j.concl]
        for h in j.hyps:
            terms.append(h)
        for l in j.locals:
            terms.append(self.ltype(l))
        for t in terms:
            for a in self.r.tvars_first(t):
                if not _has(out, a):
                    out.append(a)
        return out^

    def add_sort(mut self, mut j: _J, s: Int) raises:
        var cs = self.r.sort_classes(s)
        for x in j.sorts:
            if self.r.sort_classes(x) == cs:
                return
        j.sorts.append(s)

    def records(mut self, mut j: _J, premises: List[_J], extra: List[UInt32], operands: List[Int],
                tv_in: List[Int]) raises:
        # The step's declarations, home and sort hypotheses (Definitions D-4, D-5, Y-13), from its premises, its own
        # declarations, the terms it mentions, and In (the sorted variables of its premises and operands).
        var home = self.r.vector(TheoryId(self.r.core.root))
        for p in premises:
            for d in p.decls:
                _put(j.decls, d)
            self.r.join_into(home, p.home)
            for s in p.sorts:
                self.add_sort(j, s)
        for d in extra:
            _put(j.decls, d)
        var named = List[UInt32]()
        for d in extra:
            _put(named, d)
        var seen = Dict[Int, Bool]()
        self.r.decls_of(j.concl, named, seen)
        for h in j.hyps:
            self.r.decls_of(h, named, seen)
        for l in j.locals:
            self.r.decls_of(self.lnode(l), named, seen)
        for o in operands:
            self.r.decls_of(o, named, seen)
        for d in named:
            self.r.join_into(home, self.r.after(DeclId(d)))
        j.home = home^
        var out = List[Int]()
        self.tv(j, out)
        for a in tv_in:
            if not _has(out, a):
                self.add_sort(j, a)

    def tv_premises(mut self, premises: List[_J], operands: List[Int]) raises -> List[Int]:
        var out = List[Int]()
        for p in premises:
            self.tv(p, out)
        for o in operands:
            self.r.sorted_tvars(o, out)
        return out^

    # ------------------------------------------------------------------------- premises

    def row_premise(mut self, p: UInt32) raises -> Optional[_J]:
        # A premise row read as its stored E(s) ⊩ φ (a natural-deduction row only with an empty entry set).
        if not _has(self.premise_rows, p):
            _ = self.refuse(String("row ", p, " is not a premise of the row"))
            return None
        var row = self.r.view.proof(ProofId(p))
        var j = _J()
        var nd = row.rule >= 0x40
        for i in range(self.r.view.dset_count(row.deps)):
            var item = self.r.view.dset_item(row.deps, i)
            var tag = item >> 32
            var id = UInt32(item & 0xFFFF_FFFF)
            if tag == DEP_DECL:
                _put(j.decls, id)
            elif tag == DEP_SORT:
                j.sorts.append(self.r.load(NodeId(id)))
            elif tag == DEP_LOCAL and not nd:
                _put(j.locals, UInt64(id))
            elif nd:
                _ = self.refuse("a natural-deduction premise with a hypothesis or a local (Definition LC-21(2))")
                return None
            else:
                raise Error("UNSUPPORTED: a premise whose dependency set is not a sequent row's")
        if not nd:
            for i in range(self.r.view.hset_count(row.hyps)):
                _put(j.hyps, self.r.load(self.r.view.hset_item(row.hyps, i)))
        j.concl = self.r.load(row.conclusion)
        j.home = self.r.vector(row.home)
        return j^

    def premise(mut self, at: Int, ref_: JRef) raises -> Optional[_J]:
        if ref_.kind == J_STEP:
            if ref_.index >= UInt64(at):
                _ = self.refuse(String("step ", at, " cites a step that is not earlier"))
                return None
            return self.js[Int(ref_.index)].copy()
        if ref_.kind == J_ROW and ref_.index < UInt64(UInt32.MAX):
            return self.row_premise(UInt32(ref_.index))
        _ = self.refuse(String("step ", at, " cites no judgment"))
        return None

    # ------------------------------------------------------------------------- statements

    def at_own_params(mut self, h: UInt32, ty: Int, var args: List[Int]) raises -> Int:
        # c[ᾱ](args) for a constant of type ty: its type arguments are its type's variables in order of first
        # occurrence (Definition S-3).
        var ks = self.r.tvars_first(ty)
        for a in args:
            ks.append(a)
        return self.r.make(h, 0, ks)

    def forall(mut self, ty: Int, body: Int) raises -> Int:
        # forall[τ](λ:τ. body).
        var lam = self.r.lam(ty, body)
        return self.r.make(self.r.core.forall_, 0, [ty, lam])

    def part_head(mut self, d: UInt32, part: UInt16) raises -> UInt32:
        var h = self.r.view.head_of(DeclId(d), part)
        if not h:
            raise Error("UNREADY: a declaration part without its head in the view")
        return h.value().index

    def statement(mut self, d: UInt32, part: UInt32) raises -> Int:
        # The statement (Use) cites (Definition I-1's parts): part 0 of an `Axiom` or `Proven` declaration, of a
        # `Definition` (its equation) or of an instance definition (`Eq(c[τ̄], t)`); facts 3 and 4 of a type definition;
        # fact k + 1 of a specification of k constants; part 1 of a class, its predicate's definition.
        var k = self.r.view.decl_kind(DeclId(d))
        if k == DECL_TYPE_DEFINITION and (part == 3 or part == 4):
            return self.type_definition_fact(d, part)
        if k == DECL_SPECIFICATION:
            return self.specification_fact(d, part)
        if k == DECL_CLASS and part == 1:
            # The class predicate's definition (Definition Y-8), built as the reference checker builds it.
            var eq = self.r.class_equation(DeclId(d))
            if not eq:
                raise _malformed("a class whose predicate's definition cannot be formed")
            return eq.value()
        if part != 0:
            raise Error(String("UNSUPPORTED: (Use) of part ", part, " of a declaration of kind ", k))
        if k == DECL_INSTANCE_DEFINITION:
            # `D*T;R`: the constant c, its type arguments τ̄, the body t.
            var c = self.r.view.decl_operand(DeclId(d), 0)
            var n = Int(self.r.view.decl_operand(DeclId(d), 1))
            var ks = List[Int]()
            for i in range(n):
                ks.append(self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 2 + i))))
            var lhs = self.r.make(self.part_head(c, 0), 0, ks)
            var ty = self.r.closed_type(lhs)
            if ty < 0:
                raise _malformed("an instance definition whose constant is ill-typed at its arguments")
            return self.r.eq(ty, lhs, self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 2 + n))))
        if k == DECL_AXIOM or k == DECL_PROVEN:
            return self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 1)))
        if k == DECL_DEFINITION:
            var h = self.r.view.head_of(DeclId(d), 0)
            if not h:
                raise Error("UNREADY: the definition has no head in the view")
            var ps = List[Int]()
            for q in range(Int(self.r.view.decl(DeclId(d)).params)):
                ps.append(self.r.load(self.r.view.decl_param(DeclId(d), q)))
            var c = self.r.make(h.value().index, 0, ps)
            return self.r.eq(self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 1))), c,
                             self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 2))))
        raise Error(String("UNSUPPORTED: (Use) of a declaration of kind ", k))

    def type_definition_fact(mut self, d: UInt32, part: UInt32) raises -> Int:
        # `SSS*T;RD` (Definition I-1): with P : σ → Prop, abs : σ → κ(ᾱ) and rep : κ(ᾱ) → σ at the declaration's own
        # parameters, fact 3 is ∀a:κ(ᾱ). abs(rep a) = a and fact 4 is ∀r:σ. P r = (rep(abs r) = r).
        var n = Int(self.r.view.decl_operand(DeclId(d), 3))
        var params = List[Int]()
        for i in range(n):
            params.append(self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 4 + i))))
        var pred = self.r.load(NodeId(self.r.view.decl_operand(DeclId(d), 4 + n)))
        var pt = self.r.closed_type(pred)
        if pt < 0 or self.r.head[pt] != self.r.core.arrow or self.r.count[pt] != 2:
            raise _malformed("a type definition whose predicate is not a function")
        var sigma = self.r.kid(pt, 0)
        var kt = self.r.make(self.part_head(d, 0), 0, params)
        var abs_t = self.r.arrow(sigma, kt)
        var rep_t = self.r.arrow(kt, sigma)
        var abs_h = self.part_head(d, 1)
        var rep_h = self.part_head(d, 2)
        var b0 = self.r.bvar(0)
        if part == 3:
            var rep_a = self.at_own_params(rep_h, rep_t, [b0])
            var abs_rep = self.at_own_params(abs_h, abs_t, [rep_a])
            return self.forall(kt, self.r.eq(kt, abs_rep, b0))
        var p_r = self.r.norm(self.r.make(self.r.core.app, 0, [pred, b0]))
        var abs_r = self.at_own_params(abs_h, abs_t, [b0])
        var rep_abs = self.at_own_params(rep_h, rep_t, [abs_r])
        var inner = self.r.eq(sigma, rep_abs, b0)
        return self.forall(sigma, self.r.eq(self.r.prop(), p_r, inner))

    def specification_fact(mut self, d: UInt32, part: UInt32) raises -> Int:
        # `*S;D` (Definition I-1): the witness W = ∀v₁ ⋯ ∀v_k. Eq(v₁, t₁) → ⋯ → Eq(v_k, t_k) → φ of a specification of
        # c₁ … c_k; fact k + 1 is N(φ[c̄/v̄]), each c_i at its own parameters.
        var k = Int(self.r.view.decl_operand(DeclId(d), 0))
        if part != UInt32(k + 1):
            raise Error(String("UNSUPPORTED: (Use) of part ", part, " of a specification"))
        var w = self.r.view.decl_operand(DeclId(d), 1 + k)
        var wk = self.r.view.decl_kind(DeclId(w))
        if wk != DECL_PROVEN and wk != DECL_AXIOM:
            raise _malformed("a specification whose witness is not a theorem or an axiom")
        var x = self.r.load(NodeId(self.r.view.decl_operand(DeclId(w), 1)))
        for i in range(k):
            if self.r.head[x] != self.r.core.forall_ or self.r.count[x] != 2:
                raise _malformed("a specification witness with too few quantifiers")
            var tau = self.r.kid(x, 0)
            var lam = self.r.kid(x, 1)
            if self.r.head[lam] != self.r.core.lam or self.r.count[lam] != 2:
                raise _malformed("a specification witness with too few quantifiers")
            var c = self.at_own_params(self.part_head(d, UInt16(i + 1)), tau, List[Int]())
            x = self.r.instantiate(self.r.kid(lam, 1), 0, c)
        for _ in range(k):
            if self.r.head[x] != self.r.core.imp or self.r.count[x] != 2:
                raise _malformed("a specification witness with too few antecedents")
            x = self.r.kid(x, 1)
        return self.r.norm(x)

    # ------------------------------------------------------------------------- one step

    def step(mut self, at: Int, s: Step) raises -> Bool:
        var ps = List[_J]()
        for x in s.premises:
            var p = self.premise(at, x)
            if not p:
                return False
            ps.append(p.take())
        var rule = s.rule
        var j = _J()
        var extra = List[UInt32]()
        var operands = List[Int]()
        var tv_in = List[Int]()
        var core = self.r.core
        var what = String("step ", at, " (rule ", Int(rule), "): ")

        if rule == BR_HYP or rule == BR_TRUE_I or rule == BR_REFL or rule == BR_USE or rule == BR_OF_CLASS:
            if len(ps) != 0:
                return self.refuse(what + "premises")
            if not self.entry_set(s.entries, j):
                return False
            if rule == BR_HYP:
                if len(s.terms) != 1:
                    return self.refuse(what + "operands")
                var a = self.prop_in(self.term(s.terms[0]), j.locals)
                if a < 0 or not _has(j.hyps, a):
                    return self.refuse(what + "the proposition is not a hypothesis of the entry set")
                j.concl = a
            elif rule == BR_TRUE_I:
                if len(s.terms) != 0:
                    return self.refuse(what + "operands")
                j.concl = self.r.load(NodeId(core.true_))
            elif rule == BR_REFL:
                if len(s.terms) != 1:
                    return self.refuse(what + "operands")
                var t = self.term(s.terms[0])
                var ty = self.typed(t, j.locals)
                if ty < 0:
                    return self.refuse(what + "the term is not a term of the entry set")
                var n = self.r.norm(t)
                j.concl = self.r.eq(ty, n, n)
                operands.append(t)
            elif rule == BR_USE:
                if not self.use(s, j, extra, operands, what):
                    return False
            else:
                if len(s.terms) != 1 or len(s.decls) != 1:
                    return self.refuse(what + "operands")
                var tau = self.term(s.terms[0])
                var c = s.decls[0]
                if tau < 0 or not self.r.is_type(tau) or c >= self.r.view.count[T_DECL]():
                    return self.refuse(what + "operands")
                if self.r.view.decl_kind(DeclId(c)) != DECL_CLASS:
                    return self.refuse(what + "not a class")
                var ev = List[UInt32]()
                var cs: List[UInt32] = [c]
                if not self.r.member(tau, cs, self.theory, ev):
                    return self.refuse(what + "the type is not of the class")
                extra.append(c)
                for d in ev:
                    extra.append(d)
                var pred = self.r.view.head_of(DeclId(c), 1)
                if not pred:
                    raise Error("UNREADY: the class has no predicate head in the view")
                var type_tau = self.r.make(core.type_, 0, [tau])
                j.concl = self.r.make(pred.value().index, 0, [tau, type_tau])
                operands.append(tau)
            tv_in = self.tv_premises(ps, operands)
        elif rule == BR_WEAK_E:
            if len(ps) != 1 or len(s.terms) != 0:
                return self.refuse(what + "operands")
            if not self.entry_set(s.entries, j):
                return False
            if not _sub(ps[0].locals, j.locals) or not _sub(ps[0].hyps, j.hyps):
                return self.refuse(what + "the premise's entries are not among the target's")
            j.concl = ps[0].concl
            tv_in = self.tv_premises(ps, operands)
        elif rule == BR_TRANSPORT:
            if not self.transport(s, ps, j, operands, what):
                return False
            tv_in = self.tv_premises(ps, operands)
        elif rule == BR_INST_TYPE:
            if not self.inst_type(s, ps, j, extra, operands, tv_in, what):
                return False
        else:
            # The rules whose entry set is their premises'.
            if len(ps) == 0:
                return self.refuse(what + "no premise")
            for i in range(1, len(ps)):
                if not self.same_entries(ps[0], ps[i]):
                    return self.refuse(what + "premises in different entry sets")
            j.locals = ps[0].locals.copy()
            j.hyps = ps[0].hyps.copy()
            if not self.local_rule(s, ps, j, extra, operands, what):
                return False
            tv_in = self.tv_premises(ps, operands)
        self.records(j, ps, extra, operands, tv_in)
        # The claim, read canonically.
        var claim = _J()
        if not self.entry_set(s.claim.entries, claim):
            return self.refuse(what + "the claim's entry set is malformed")
        var cc = self.term(s.claim.conclusion)
        if cc < 0:
            return self.refuse(what + "the claim's conclusion names no term")
        if self.r.norm(cc) != j.concl:
            return self.refuse(what + "the claimed conclusion differs from the rule's")
        if not self.same_entries(claim, j):
            return self.refuse(what + "the claimed entry set differs from the rule's")
        self.js.append(j^)
        return True

    def use(mut self, s: Step, mut j: _J, mut extra: List[UInt32], mut operands: List[Int], what: String) raises -> Bool:
        # (Use) of a statement at type arguments (none: at its own parameters), then its quantifiers at the term
        # arguments (the deduction page's (Use) with term arguments).
        if len(s.decls) != 3:
            return self.refuse(what + "operands")
        var d = s.decls[0]
        var nt = Int(s.decls[2])
        if d >= self.r.view.count[T_DECL]() or nt > len(s.terms):
            return self.refuse(what + "operands")
        var stmt = self.statement(d, s.decls[1])
        extra.append(d)
        if nt > 0:
            var np = Int(self.r.view.decl(DeclId(d)).params)
            if nt != np:
                return self.refuse(what + "type arguments that are not one per parameter")
            var vars = List[Int]()
            var values = List[Int]()
            for q in range(np):
                var a = self.r.load(self.r.view.decl_param(DeclId(d), q))
                var t = self.term(s.terms[q])
                if t < 0 or not self.r.is_type(t):
                    return self.refuse(what + "a type argument that is not a type")
                var ev = List[UInt32]()
                if not self.r.member(t, self.r.sort_classes(a), self.theory, ev):
                    return self.refuse(what + "an inadmissible type argument")
                for e in ev:
                    extra.append(e)
                vars.append(a)
                values.append(t)
                operands.append(t)
            stmt = self.r.type_subst(stmt, vars, values)
        # The cited statement at its type arguments counts as a premise's for its sorted variables (Definition Y-13).
        operands.append(stmt)
        var x = self.r.norm(stmt)
        for q in range(nt, len(s.terms)):
            var t = self.term(s.terms[q])
            var ty = self.typed(t, j.locals)
            if ty < 0:
                return self.refuse(what + "a term argument that is not a term of the entry set")
            if self.r.head[x] != self.r.core.forall_ or self.r.count[x] != 2 or self.r.kid(x, 0) != ty:
                return self.refuse(what + "a term argument with no quantifier of its type")
            x = self.r.norm(self.r.make(self.r.core.app, 0, [self.r.kid(x, 1), t]))
            operands.append(t)
        j.concl = x
        return True

    def local_rule(mut self, s: Step, ps: List[_J], mut j: _J, mut extra: List[UInt32], mut operands: List[Int],
                   what: String) raises -> Bool:
        # The rules of the deduction page whose conclusion stays in their premises' entry set, or drops one entry.
        var rule = s.rule
        var core = self.r.core
        var a = ps[0].concl
        if rule == BR_FALSE_E:
            if len(ps) != 1 or len(s.terms) != 1 or not self.r.is_false(a):
                return self.refuse(what + "not False")
            var phi = self.prop_in(self.term(s.terms[0]), j.locals)
            if phi < 0:
                return self.refuse(what + "the target is not a proposition of the entry set")
            j.concl = phi
            operands.append(phi)
            return True
        if rule == BR_IMP_I:
            if len(ps) != 1 or len(s.terms) != 1:
                return self.refuse(what + "operands")
            var h = self.prop_in(self.term(s.terms[0]), j.locals)
            if h < 0 or not _has(j.hyps, h):
                return self.refuse(what + "the discharged proposition is not a hypothesis of the premise")
            var rest = List[Int]()
            for x in j.hyps:
                if x != h:
                    rest.append(x)
            j.hyps = rest^
            j.concl = self.r.make(core.imp, 0, [h, a])
            return True
        if rule == BR_IMP_E:
            if len(ps) != 2 or len(s.terms) != 0:
                return self.refuse(what + "operands")
            if self.r.head[a] != core.imp or self.r.count[a] != 2 or self.r.kid(a, 0) != ps[1].concl:
                return self.refuse(what + "not an implication from the second premise")
            j.concl = self.r.kid(a, 1)
            return True
        if rule == BR_AND_I:
            if len(ps) != 2 or len(s.terms) != 0:
                return self.refuse(what + "operands")
            j.concl = self.r.make(core.and_, 0, [a, ps[1].concl])
            return True
        if rule == BR_AND_E1 or rule == BR_AND_E2:
            if len(ps) != 1 or len(s.terms) != 0 or self.r.head[a] != core.and_ or self.r.count[a] != 2:
                return self.refuse(what + "not a conjunction")
            j.concl = self.r.kid(a, 0 if rule == BR_AND_E1 else 1)
            return True
        if rule == BR_OR_I1 or rule == BR_OR_I2:
            if len(ps) != 1 or len(s.terms) != 1:
                return self.refuse(what + "operands")
            var other = self.prop_in(self.term(s.terms[0]), j.locals)
            if other < 0:
                return self.refuse(what + "the other disjunct is not a proposition of the entry set")
            operands.append(other)
            if rule == BR_OR_I1:
                j.concl = self.r.make(core.or_, 0, [a, other])
            else:
                j.concl = self.r.make(core.or_, 0, [other, a])
            return True
        if rule == BR_OR_E:
            if len(ps) != 3 or len(s.terms) != 0 or self.r.head[a] != core.or_ or self.r.count[a] != 2:
                return self.refuse(what + "not a disjunction")
            var b = ps[1].concl
            var c = ps[2].concl
            if self.r.head[b] != core.imp or self.r.count[b] != 2 or self.r.head[c] != core.imp or self.r.count[c] != 2:
                return self.refuse(what + "the cases are not implications")
            if self.r.kid(b, 0) != self.r.kid(a, 0) or self.r.kid(c, 0) != self.r.kid(a, 1) or self.r.kid(b, 1) != self.r.kid(c, 1):
                return self.refuse(what + "the cases do not match the disjunction")
            j.concl = self.r.kid(b, 1)
            return True
        if rule == BR_FORALL_I or rule == BR_XI:
            if len(ps) != 1 or len(s.terms) != 0 or len(s.entries) != 1 or s.entries[0].kind != ENTRY_LOCAL:
                return self.refuse(what + "operands")
            var l = self.key(s.entries[0].local)
            if l == _NO_LOCAL or not _has(j.locals, l):
                return self.refuse(what + "the generalized local is not a local of the premise")
            # It can be the last entry: no hypothesis mentions it.
            for h in j.hyps:
                if _has(self.locals_in(h), l):
                    return self.refuse(what + "a hypothesis mentions the generalized local")
            var rest = List[UInt64]()
            for x in j.locals:
                if x != l:
                    rest.append(x)
            j.locals = rest^
            var tl = self.ltype(l)
            var serial = self.payload(l)
            if rule == BR_FORALL_I:
                var body = self.r.lam(tl, self.r.abstract(a, serial, 0))
                j.concl = self.r.make(core.forall_, 0, [tl, body])
                return True
            if not self.r.is_eq(a):
                return self.refuse(what + "not an equation")
            var lhs = self.r.lam(tl, self.r.abstract(self.r.kid(a, 1), serial, 0))
            var rhs = self.r.lam(tl, self.r.abstract(self.r.kid(a, 2), serial, 0))
            j.concl = self.r.eq(self.r.arrow(tl, self.r.kid(a, 0)), lhs, rhs)
            return True
        if rule == BR_FORALL_E:
            if len(ps) != 1 or len(s.terms) != 1 or self.r.head[a] != core.forall_ or self.r.count[a] != 2:
                return self.refuse(what + "not a universal")
            var t = self.term(s.terms[0])
            var ty = self.typed(t, j.locals)
            if ty < 0 or ty != self.r.kid(a, 0):
                return self.refuse(what + "the instance is not a term of the quantifier's type")
            operands.append(t)
            j.concl = self.r.norm(self.r.make(core.app, 0, [self.r.kid(a, 1), t]))
            return True
        if rule == BR_SYM:
            if len(ps) != 1 or len(s.terms) != 0 or not self.r.is_eq(a):
                return self.refuse(what + "not an equation")
            j.concl = self.r.eq(self.r.kid(a, 0), self.r.kid(a, 2), self.r.kid(a, 1))
            return True
        if rule == BR_TRANS:
            var b = ps[1].concl if len(ps) == 2 else -1
            if len(ps) != 2 or len(s.terms) != 0 or not self.r.is_eq(a) or not self.r.is_eq(b):
                return self.refuse(what + "not two equations")
            if self.r.kid(a, 0) != self.r.kid(b, 0) or self.r.kid(a, 2) != self.r.kid(b, 1):
                return self.refuse(what + "the equations do not chain")
            j.concl = self.r.eq(self.r.kid(a, 0), self.r.kid(a, 1), self.r.kid(b, 2))
            return True
        if rule == BR_CONG:
            if len(ps) < 2 or len(s.terms) != 0 or not self.r.is_eq(a):
                return self.refuse(what + "operands")
            var ty = self.r.kid(a, 0)
            var lhs: List[Int] = [self.r.kid(a, 1)]
            var rhs: List[Int] = [self.r.kid(a, 2)]
            for i in range(1, len(ps)):
                var e = ps[i].concl
                if not self.r.is_eq(e):
                    return self.refuse(what + "an argument premise that is not an equation")
                ty = self.r.peel_arrow(ty, self.r.kid(e, 0))
                if ty < 0:
                    return self.refuse(what + "an argument of the wrong type")
                lhs.append(self.r.kid(e, 1))
                rhs.append(self.r.kid(e, 2))
            j.concl = self.r.eq(ty, self.r.norm(self.r.make(core.app, 0, lhs)), self.r.norm(self.r.make(core.app, 0, rhs)))
            return True
        if rule == BR_SUBST:
            if len(ps) != 2 or len(s.terms) != 1 or not self.r.is_eq(a):
                return self.refuse(what + "operands")
            var motive = self.term(s.terms[0])
            var ty = self.typed(motive, j.locals)
            if ty < 0 or ty != self.r.arrow(self.r.kid(a, 0), self.r.prop()):
                return self.refuse(what + "the motive is not a predicate on the equation's type")
            operands.append(motive)
            var pa = self.r.norm(self.r.make(core.app, 0, [motive, self.r.kid(a, 1)]))
            if pa != ps[1].concl:
                return self.refuse(what + "the second premise is not the motive at the left side")
            j.concl = self.r.norm(self.r.make(core.app, 0, [motive, self.r.kid(a, 2)]))
            return True
        if rule == BR_CONV:
            if len(ps) != 1 or len(s.terms) != 1:
                return self.refuse(what + "operands")
            var b = self.prop_in(self.term(s.terms[0]), j.locals)
            if b < 0:
                return self.refuse(what + "the target is not a proposition of the entry set")
            if b != a:
                raise Error("UNSUPPORTED: (Conv) that needs δ-unfolding")
            for d in s.decls:
                if d >= self.r.view.count[T_DECL]():
                    return self.refuse(what + "an unfolding set that names no declaration")
                extra.append(d)
            j.concl = b
            return True
        raise Error(String("UNSUPPORTED: rule ", Int(rule)))

    def transport(mut self, s: Step, ps: List[_J], mut j: _J, mut operands: List[Int], what: String) raises -> Bool:
        # (Transport): each local of the premise, in increasing order, to its image, a term of the target of the
        # local's type; each hypothesis to its image, an entry of the target.
        if len(ps) != 1 or len(s.decls) != 0:
            return self.refuse(what + "operands")
        ref p = ps[0]
        if len(s.terms) != len(p.locals):
            return self.refuse(what + "not one image per local of the premise")
        if not self.entry_set(s.entries, j):
            return False
        var serials = List[UInt64]()
        var images = List[Int]()
        for i in range(len(p.locals)):
            var u = self.term(s.terms[i])
            var ty = self.typed(u, j.locals)
            if ty < 0 or ty != self.ltype(p.locals[i]):
                return self.refuse(what + String("the image of local ", i, " is not a term of its type in the target"))
            serials.append(self.payload(p.locals[i]))
            images.append(u)
            operands.append(u)
        for h in p.hyps:
            var image = self.r.norm(self.r.replace_locals(h, serials, images))
            if not _has(j.hyps, image):
                return self.refuse(what + "a hypothesis whose image is not an entry of the target")
        j.concl = self.r.norm(self.r.replace_locals(p.concl, serials, images))
        return True

    def inst_type(mut self, s: Step, ps: List[_J], mut j: _J, mut extra: List[UInt32], mut operands: List[Int],
                  mut tv_in: List[Int], what: String) raises -> Bool:
        # (InstType) at θ: each local ℓ of the premise, in increasing order, renamed to a fresh local ℓ^θ : τ_ℓθ (the
        # target's local entries, in the order listed), each hypothesis B to N(Bθ[ℓ := ℓ^θ]); θ admissible.
        if len(ps) != 1 or len(s.decls) != 0 or len(s.terms) % 2 != 0:
            return self.refuse(what + "operands")
        ref p = ps[0]
        var vars = List[Int]()
        var values = List[Int]()
        for i in range(len(s.terms) // 2):
            var a = self.term(s.terms[2 * i])
            var t = self.term(s.terms[2 * i + 1])
            if a < 0 or t < 0 or self.r.head[a] != self.r.core.tvar or not self.r.is_type(a) or not self.r.is_type(t):
                return self.refuse(what + "a pair that is not a type variable and a type")
            if _has(vars, a):
                return self.refuse(what + "a type variable instantiated twice")
            var ev = List[UInt32]()
            if not self.r.member(t, self.r.sort_classes(a), self.theory, ev):
                return self.refuse(what + "an inadmissible substitution")
            for d in ev:
                extra.append(d)
            vars.append(a)
            values.append(t)
            operands.append(t)
        var renamed = List[UInt64]()
        for e in s.entries:
            if e.kind == ENTRY_LOCAL:
                var k = self.key(e.local)
                if k == _NO_LOCAL or k & FRESH_LOCAL == 0 or _has(renamed, k) or _has(p.locals, k):
                    return self.refuse(what + "a renamed local that is not a fresh local of its own")
                renamed.append(k)
        if len(renamed) != len(p.locals):
            return self.refuse(what + "not one fresh local per local of the premise")
        var serials = List[UInt64]()
        var images = List[Int]()
        for i in range(len(p.locals)):
            if self.ltype(renamed[i]) != self.r.type_subst(self.ltype(p.locals[i]), vars, values):
                return self.refuse(what + String("the fresh local for local ", i, " is not of its instantiated type"))
            serials.append(self.payload(p.locals[i]))
            images.append(self.lnode(renamed[i]))
        for l in renamed:
            _put(j.locals, l)
        for h in p.hyps:
            _put(j.hyps, self.r.norm(self.r.replace_locals(self.r.type_subst(h, vars, values), serials, images)))
        j.concl = self.r.norm(self.r.replace_locals(self.r.type_subst(p.concl, vars, values), serials, images))
        var target = _J()
        if not self.entry_set(s.entries, target):
            return False
        if not self.same_entries(target, j):
            return self.refuse(what + "the target is not the premise's entries instantiated")
        # In (Definition Q-8): the premise's sorted variables outside dom θ, and those of θ(α) for each α ∈ dom θ
        # that the premise has. A variable θ moves is instantiated, not lost.
        var mine = List[Int]()
        self.tv(p, mine)
        for a in mine:
            if not _has(vars, a):
                tv_in.append(a)
        var all = self.all_tvars(p)
        for i in range(len(vars)):
            if _has(all, vars[i]):
                self.r.sorted_tvars(values[i], tv_in)
        return True

    # ------------------------------------------------------------------------- the row

    def final(mut self, m: Macro) raises -> Bool:
        # Theorem Q-25's obligation on the last step.
        var row = self.r.view.proof(self.row)
        var j = self.js[len(self.js) - 1].copy()
        var locals = List[UInt64]()
        var decls = List[UInt32]()
        var sorts = List[List[UInt32]]()
        for i in range(self.r.view.dset_count(row.deps)):
            var item = self.r.view.dset_item(row.deps, i)
            var tag = item >> 32
            var id = UInt32(item & 0xFFFF_FFFF)
            if tag == DEP_DECL:
                _put(decls, id)
            elif tag == DEP_LOCAL:
                _put(locals, UInt64(id))
            elif tag == DEP_SORT:
                sorts.append(self.r.sort_classes(self.r.load(NodeId(id))))
            else:
                raise Error("UNSUPPORTED: a row whose dependency set is not a sequent row's")
        var hyps = List[Int]()
        for i in range(self.r.view.hset_count(row.hyps)):
            _put(hyps, self.r.load(self.r.view.hset_item(row.hyps, i)))
        if j.concl != self.r.load(row.conclusion):
            return self.refuse("the last judgment's conclusion is not the row's")
        if not _same(j.locals, locals) or not _same(j.hyps, hyps):
            return self.refuse("the last judgment's entry set is not the row's E(s)")
        for d in j.decls:
            if not _has(decls, d):
                return self.refuse(String("declaration ", d, " is not among the row's"))
        var stored_home = self.r.vector(row.home)
        if not self.r.included(j.home, stored_home):
            return self.refuse("the home is not included in the row's")
        # Each sort hypothesis is the row's, or redundant for it, with its evidence among the row's declarations.
        var kept = List[Int]()
        self.tv(j, kept)
        for s in j.sorts:
            var cs = self.r.sort_classes(s)
            var found = False
            for x in sorts:
                if x == cs:
                    found = True
            if found:
                continue
            for b in kept:
                var ev = List[UInt32]()
                if self.r.entails_ev(self.r.sort_atoms(b), self.r.sort_atoms(s), stored_home, ev):
                    var inside = True
                    for d in ev:
                        inside = inside and _has(decls, d)
                    if inside:
                        found = True
                        break
            if not found:
                var ev = List[UInt32]()
                if self.r.witnessed(cs, stored_home, ev):
                    found = True
                    for d in ev:
                        found = found and _has(decls, d)
            if not found:
                return self.refuse("a sort hypothesis that is neither the row's nor redundant for it")
        return True

    def run(mut self, m: Macro) raises -> Bool:
        var row = self.r.view.proof(self.row)
        var k = row.rule
        if not case_fits(m.line, k):
            return self.refuse(String("case ", Int(m.line), " does not fit kind ", Int(k)))
        var peel = Int(self.r.view.hset_count(row.hyps)) if m.line == CASE_USE else 0
        if m.peel != peel:
            return self.refuse("the peel is not the row's hypothesis count")
        if len(m.steps) == 0 or len(m.steps) > bound(m.line, m.peel):
            return self.refuse(String(len(m.steps), " steps; the bound is ", bound(m.line, m.peel)))
        # The premise rows: the operands of the row's layout that name rows (TD1.8).
        var slots = List[Int]()
        if k == RULE_SYM or k == RULE_SUBST or k == RULE_LIFT:
            slots.append(0)
        elif k == RULE_TRANS or k == RULE_APP_THM or k == RULE_EQ_MP or k == RULE_DEDUCT_ANTISYM or k == RULE_PROVE_HYP:
            slots = [0, 1]
        elif k == RULE_ABS_THM:
            slots.append(1)
        for i in slots:
            var p = self.r.view.proof_operand(self.row, i)
            if p >= self.row.index:
                raise Error("INTERNAL: a premise that is not below its row")
            self.premise_rows.append(p)
        self.r.plain()
        self.theory = self.r.vector(self.r.view.context(row.context).theory)
        if not self.build_fresh(m):
            return False
        for i in range(len(m.steps)):
            if not self.step(i, m.steps[i]):
                return False
        return self.final(m)


def br_verdict(view: DagView, m: Macro, plain_known: Bool = False) raises -> String:
    """Judge a bridge-rule macro against the row it expands (KC1.14, Theorems Q-25 and Q-26; G16).

    Each step's judgment and records are computed from its rule, its
    premises and its operands, and compared with the generator's claim;
    the last step must then meet Theorem Q-25's obligation for the row (see
    the module docstring).

    Args:
        view: A view of the bank that holds the row.
        m: The macro, as `br_expand` wrote it.
        plain_known: The caller has established `reference_plain(view)` already (a batch): the scan of every
            declaration is not repeated.

    Returns:
        The empty string when the macro is a derivation of the row's
        judgment with records within the row's; otherwise the first reason
        it is not.

    Raises:
        Error: `UNSUPPORTED: …` for a rule, statement, bank or term outside
            the supported scope, `LIMIT: …` when the arena's bounds are
            exhausted, and the view's errors.
    """
    _pin_codes()
    var where = view.locate(m.row)
    if where.table != T_PROOF:
        return String("sequence number ", m.row, " is not a proof row")
    var b = _BR(view, ProofId(where.index), plain_known)
    try:
        if b.run(m):
            return String()
        return b.why
    except e:
        var text = String(e)
        if text.startswith("REFUSED: "):
            return text
        raise e^


def br_reference(view: DagView, m: Macro) raises -> Bool:
    """Whether a bridge-rule macro derives its row's judgment within the row's records (see `br_verdict`).

    Args:
        view: A view of the bank that holds the row.
        m: The macro.

    Returns:
        True when `br_verdict` finds nothing wrong.

    Raises:
        Error: What `br_verdict` raises.
    """
    return br_verdict(view, m).byte_length() == 0
