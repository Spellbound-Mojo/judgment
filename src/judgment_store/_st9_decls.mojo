"""Declarations of a proof-DAG partition: `DECL` rows to ST1.4 bytes and back.

**Writing.** `_dag_declaration_bytes` serializes a `DECL` row of a
`termbank.dag` view as ST1.4's version-one declaration: a form tag, the
reference table, the node table and the fields. The node table
holds the field roots' nodes in post-order, children before parents, a
type variable's classes as references; references are numbered in order
of first citation, the node table's first, then the fields'. The fields
follow `decl_layout`, the row's operand grammar, which is ST1.4's field
order. So a declaration's bytes, and the identity they hash to, are ST1.4's.

**Reading.** `_rebuild_declaration` parses those bytes, interns the node
table through a `DagWriter`, declares the row with `declare` and
registers the head of a new constant or type constructor.

**Parts.** References are (identity, part), Definition I-1's numbering:
a type definition's `abs` and `rep` are parts 1 and 2 over the type's
parameters; a specification's constant `cᵢ` is part `i` over the type
variables of the type of its witness's `vᵢ`; a class's predicate
`of_class_c` is part 1 with one type parameter. A rebuilt declaration
registers the heads of its constant parts (and a class's sort atom).

**Keyed theorems.** A `Proven` with one to six type parameters is written
by its statement's key (Definitions I-1 and I-5). The bank holds it as
declared, so it is written only when it is declared as its key: its
statement equal to judgment_core's `statement_key` of it and its type
parameters the key's own, in first-occurrence order (Definition S-3), as
the store's identity writes them (theory/identity.md, item 3). Its bytes are then the same
either way and a load rebuilds the same row. Otherwise it is refused
(`LIBRARY`); the construction engine declares keyed theorems so.
"""
from std.collections import Array as InlineArray, Dict
from std.memory import Pointer
from fp.adt import GraphFoldHandler, GraphScratch, GraphVisitor, dag_fold, dag_visit_memoized
from termbank import BankError, BankErrorKind, Budget
from ._dag_graph import _BankDagNodeGraph
from termbank.dag import (
    T_NODE, T_POOL, DagView, DagWriter, DeclId, HeadId, NONE, NodeId, PoolId, SegId, TheoryId, decl_layout,
    DECL_AXIOM, DECL_CLASS, DECL_CONSTANT, DECL_DEFINITION, DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_SPECIFICATION,
    DECL_LITERAL_KIND, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, PAYLOAD_POOLED,
)
from judgment_core import DagCheckView, PERMUTED, Scratch, ScratchLimits, statement_key, type_params
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity, identity



# Node kinds (`NodeKind` codes, the heads' classes).
comptime _N_BVAR: UInt8 = 0
comptime _N_LOCAL: UInt8 = 1
comptime _N_LAMBDA: UInt8 = 2
comptime _N_LET: UInt8 = 3
comptime _N_APP: UInt8 = 4
comptime _N_TVAR: UInt8 = 5
comptime _N_CONST: UInt8 = 6
comptime _N_TYPE: UInt8 = 7
comptime _N_LITERAL: UInt8 = 8
comptime _N_CLASS: UInt8 = 9

from ._declaration_input import (
    _DeclarationReader, _FieldInput, _FieldWalker, _malformed,
    _E_TVAR, _E_TCON, _E_ARROW, _E_BVAR, _E_CONST, _E_APP, _E_LAM, _E_LET, _E_LIT,
    _S, _N, _T, _R, _D, _J, _STAR, _FLAG, _SEMI,
)


@always_inline
def _refuse(message: StaticString) -> BankError:
    return BankError(BankErrorKind.PAYLOAD, message)


def _bank(error: BankError) -> StoreError:
    if error.kind == BankErrorKind.LIMIT or error.kind == BankErrorKind.CAPACITY:
        return StoreError(StoreErrorKind.LIMIT, error.message)
    if error.kind == BankErrorKind.ARITY:
        return StoreError(StoreErrorKind.FORMAT, String("declaration bytes: ", error.message))
    return StoreError(StoreErrorKind.LIBRARY, String("declaration: ", error.message))


@always_inline
def _u32(mut out: List[UInt8], v: Int):
    var x = UInt64(v)
    for i in range(4):
        out.append(UInt8((x >> UInt64(8 * i)) & 0xFF))


struct _DeclIds(Movable):
    """The identity of each declaration of a bank, by `DeclId`: the logic core's by name, the rest from their bytes."""

    var ids: List[Identity]
    var known: List[Bool]
    var notes: Dict[Int, String]
    """Why a declaration has no identity, when a writer knows: a left-out restatement it could not resolve."""

    def __init__(out self):
        self.ids = List[Identity]()
        self.known = List[Bool]()
        self.notes = Dict[Int, String]()

    def set(mut self, decl: UInt32, id: Identity):
        var i = Int(decl)
        while len(self.ids) <= i:
            self.ids.append(Identity(InlineArray[UInt8, 32](fill=0)))
            self.known.append(False)
        self.ids[i] = id
        self.known[i] = True

    def note(mut self, decl: UInt32, reason: String):
        """Record why `decl` gets no identity, for the error of a later citation."""
        self.notes[Int(decl)] = reason

    def get(self, decl: UInt32) raises StoreError -> Identity:
        var i = Int(decl)
        if i >= len(self.known) or not self.known[i]:
            var why = self.notes.get(i)
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("declaration ", decl, " has no identity yet",
                                                                       String(": ", why.value()) if why else String()))
        return self.ids[i]


def _param_count(view: DagView, d: DeclId, part: UInt16, mut budget: Budget) raises BankError -> Int:
    """A constant's type parameters, from its declaration's operands (Definition I-1's parts).

    A type definition's parts 1 and 2, `abs` and `rep`, take the type's
    parameters. A specification's constant `cᵢ` (part `i`) takes the type
    variables of the type of `vᵢ`, its witness's `i`-th quantified variable.
    A class's predicate (part 1) has exactly one.
    """
    var kind = view.decl_kind(d)
    if part == 0 and (kind == DECL_CONSTANT or kind == DECL_OVERLOADED_CONSTANT):
        return Int(view.decl_operand(d, 2))
    if part == 0 and kind == DECL_DEFINITION:
        return Int(view.decl_operand(d, 4))
    if kind == DECL_TYPE_DEFINITION and (part == 1 or part == 2):
        return Int(view.decl_operand(d, 3))
    if kind == DECL_CLASS and part == 1:
        return 1
    if kind == DECL_SPECIFICATION and part >= 1 and UInt32(part) <= view.decl_operand(d, 0):
        var witness = DeclId(view.decl_operand(d, Int(view.decl_operand(d, 0)) + 1))
        return _type_vars(view, _quantified_type(view, witness, Int(part), budget), budget)
    raise _refuse("a node head names a part of a declaration that is not a constant")


def _quantified_type(view: DagView, witness: DeclId, i: Int, mut budget: Budget) raises BankError -> NodeId:
    """The type of `vᵢ`, `i ≥ 1`, in a specification's witness `∀v₁ … vₖ. v₁ = t₁ → … → vₖ = tₖ → φ` (Definition Y-2)."""
    var prefix = _WitnessTypes(view, witness)
    return prefix.at(view, i, budget)


struct _WitnessTypes(Movable):
    # One view's witness prefix, extended on demand without inspecting later parts.
    var types: List[NodeId]
    var next: NodeId

    def __init__(out self, view: DagView, witness: DeclId) raises BankError:
        self.types = List[NodeId]()
        self.next = NodeId(view.decl_operand(witness, 1))

    def at(mut self, view: DagView, i: Int, mut budget: Budget) raises BankError -> NodeId:
        if i < 1:
            raise _refuse("a specification's part 0 is not a constant")
        var forall_ = view.core().forall_
        while len(self.types) < i:
            budget.charge(1)
            var row = view.node(self.next)
            if row.head.index != forall_ or row.arity != 2:
                raise _refuse("a specification's witness lacks a quantifier")
            var lam = view.child(self.next, 1)
            if view.head_class(view.node(lam).head) != _N_LAMBDA:
                raise _refuse("a specification's witness lacks a quantifier")
            var type = view.child(lam, 0)
            var next = view.child(lam, 1)
            self.types.append(type)
            self.next = next
        return self.types[i - 1]


struct _PartMetadata(Movable):
    # Call-scoped: neither row ids nor cached types escape the serialization view.
    var counts: Dict[UInt64, Int]
    var witnesses: Dict[UInt32, Int]
    var prefixes: List[_WitnessTypes]

    def __init__(out self):
        self.counts = Dict[UInt64, Int]()
        self.witnesses = Dict[UInt32, Int]()
        self.prefixes = List[_WitnessTypes]()

    def count(mut self, view: DagView, d: DeclId, part: UInt16, mut budget: Budget) raises BankError -> Int:
        budget.charge(1)
        var key = (UInt64(d.index) << 32) | UInt64(part)
        var known = self.counts.get(key)
        if known:
            return known.value()
        var count: Int
        if view.decl_kind(d) == DECL_SPECIFICATION and part >= 1 and UInt32(part) <= view.decl_operand(d, 0):
            var witness = view.decl_operand(d, Int(view.decl_operand(d, 0)) + 1)
            var at = self.witnesses.get(witness).or_else(-1)
            if at < 0:
                at = len(self.prefixes)
                self.prefixes.append(_WitnessTypes(view, DeclId(witness)))
                self.witnesses[witness] = at
            count = _type_vars(view, self.prefixes[at].at(view, Int(part), budget), budget)
        else:
            count = _param_count(view, d, part, budget)
        self.counts[key] = count
        return count


struct _TypeVarsVisitor[bo: Origin[mut=True]](GraphVisitor):
    comptime Node = UInt32
    comptime Error = BankError

    var view: DagView
    var budget: Pointer[Budget, Self.bo]
    var count: Int

    def __init__(out self, view: DagView, budget: Pointer[Budget, Self.bo]):
        self.view = view.copy()
        self.budget = budget
        self.count = 0

    def visit(mut self, node: UInt32) raises BankError -> Bool:
        self.budget[].charge(1)
        var row = self.view.node(NodeId(node))
        if self.view.head_class(row.head) == _N_TVAR:
            self.count += 1
            return False
        return True


def _type_vars(view: DagView, t: NodeId, mut budget: Budget) raises BankError -> Int:
    """How many distinct type variables a type has; a type variable's classes are not entered."""
    var graph = _BankDagNodeGraph(view)
    var visitor = _TypeVarsVisitor(view, Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, t.index, visitor, scratch)
    return visitor.count


def _key_scratch() -> Scratch:
    """The scratch a writer keeps for its keyed theorems' statement keys, reset before each."""
    return Scratch(ScratchLimits(1 << 12, 1 << 24))


def _in_key_form(view: DagView, d: DeclId, n: Int, mut s: Scratch, mut budget: Budget) raises BankError -> Bool:
    """Whether a `Proven`'s statement is its own key and its type parameters the key's, in first-occurrence order.

    Such a declaration's bytes as declared are its bytes by key (Definition
    I-1), so a load rebuilds the same row. The key is judgment_core's
    `statement_key` in the declaration's parent theory, which needs that
    theory's signature verdict; its work is charged. The statement keyed
    as its own key is a bank node; a key the bank lacks is a scratch node,
    never equal to it.
    """
    var statement = UInt64(view.decl_operand(d, 1))
    var params = List[UInt64]()
    for i in range(n):
        params.append(UInt64(view.decl_operand(d, 3 + i)))
    var sig = view.decl(d).parent.index
    var v = DagCheckView(view)
    s.reset()
    s.steps = budget.remaining
    var same: Bool
    var computed = True
    try:
        s.below_node = v.count(T_NODE, v.top())
        s.below_pool = v.count(T_POOL, v.top())
        var key = statement_key(v, s, sig, statement)
        same = key.node == statement and key.count == n
        var first = len(s.words)
        _ = type_params(v, s, statement)
        for i in range(n):
            same = same and s.words[first + i] == params[i]
    except:
        same = False
        computed = False
    budget.charge(s.charged)
    if not computed:
        raise _refuse("a theorem's statement key: its theory has no signature verdict, or the checker refused")
    return same


struct _DagTablesRootFold[to: Origin[mut=True], bo: Origin[mut=True]](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = NoneType
    comptime State = NoneType
    comptime Error = BankError

    var view: DagView
    var tables: Pointer[_DagTables, Self.to]
    var budget: Pointer[Budget, Self.bo]

    def __init__(out self, view: DagView, tables: Pointer[_DagTables, Self.to], budget: Pointer[Budget, Self.bo]):
        self.view = view.copy()
        self.tables = tables
        self.budget = budget

    def enter(mut self, node: UInt32, state: NoneType) raises BankError -> Optional[NoneType]:
        self.budget[].charge(1)
        if node in self.tables[].positions:
            return Optional(NoneType())
        var row = self.view.node(NodeId(node))
        if self.view.head_class(row.head) == _N_TVAR:
            self.tables[].positions[node] = len(self.tables[].nodes)
            self.tables[].nodes.append(node)
            return Optional(NoneType())
        return None

    def fold(mut self, node: UInt32, state: NoneType, children: Span[NoneType, _]) raises BankError -> NoneType:
        self.budget[].charge(1)
        if node not in self.tables[].positions:
            self.tables[].positions[node] = len(self.tables[].nodes)
            self.tables[].nodes.append(node)
        return NoneType()


struct _DagTables(Movable):
    """The node and reference tables of one serialization (Definition I-1's order)."""

    var nodes: List[UInt32]
    var positions: Dict[UInt32, Int]
    var refs: List[UInt64]
    """`decl << 32 | part`, in order of first citation."""
    var ref_positions: Dict[UInt64, Int]

    def __init__(out self):
        self.nodes = List[UInt32]()
        self.positions = Dict[UInt32, Int]()
        self.refs = List[UInt64]()
        self.ref_positions = Dict[UInt64, Int]()

    def root(mut self, view: DagView, node: UInt32, mut budget: Budget) raises BankError:
        """Add a root's nodes in post-order; a type variable's classes are not nodes."""
        var graph = _BankDagNodeGraph(view)
        var handler = _DagTablesRootFold(view, Pointer(to=self), Pointer(to=budget))
        _ = dag_fold(graph, node, handler)

    def reference(mut self, decl: UInt32, part: UInt32 = 0) -> Int:
        var key = (UInt64(decl) << 32) | UInt64(part)
        var found = self.ref_positions.get(key)
        if found:
            return found.value()
        var position = len(self.refs)
        self.ref_positions[key] = position
        self.refs.append(key)
        return position

    def position(self, node: UInt32) raises BankError -> Int:
        var p = self.positions.get(node)
        if not p:
            raise _refuse("a field names a node outside the declaration's table")
        return p.value()

    def write_nodes(mut self, view: DagView, arrow: UInt32, mut out: List[UInt8], mut budget: Budget) raises BankError:
        _u32(out, len(self.nodes))
        var bytes = List[UInt8]()
        var metadata = _PartMetadata()
        for n in self.nodes:
            budget.charge(1)
            var row = view.node(NodeId(n))
            var kind = view.head_class(row.head)
            var head = view.head(row.head)
            var arity = Int(row.arity)
            if kind == _N_TVAR:
                out.append(_E_TVAR)
                bytes.clear()
                view.append_bytes(PoolId(UInt32(row.payload)), bytes)
                _u32(out, len(bytes))
                out.extend(bytes[:])
                _u32(out, arity)
                for i in range(arity):
                    var class_head = view.head(view.node(view.child(NodeId(n), i)).head)
                    _u32(out, self.reference(class_head.decl, UInt32(class_head.part)))
            elif kind == _N_TYPE:
                if head.decl == arrow:
                    out.append(_E_ARROW)
                else:
                    out.append(_E_TCON)
                    _u32(out, self.reference(head.decl, UInt32(head.part)))
                    _u32(out, arity)
                for i in range(arity):
                    _u32(out, self.position(view.child(NodeId(n), i).index))
            elif kind == _N_BVAR:
                out.append(_E_BVAR)
                _u32(out, Int(row.payload))
            elif kind == _N_APP:
                out.append(_E_APP)
                _u32(out, self.position(view.child(NodeId(n), 0).index))
                _u32(out, arity - 1)
                for i in range(1, arity):
                    _u32(out, self.position(view.child(NodeId(n), i).index))
            elif kind == _N_LAMBDA or kind == _N_LET:
                out.append(_E_LAM if kind == _N_LAMBDA else _E_LET)
                for i in range(arity):
                    _u32(out, self.position(view.child(NodeId(n), i).index))
            elif kind == _N_CONST:
                var params = metadata.count(view, DeclId(head.decl), head.part, budget)
                out.append(_E_CONST)
                _u32(out, self.reference(head.decl, UInt32(head.part)))
                _u32(out, params)
                for i in range(params):
                    _u32(out, self.position(view.child(NodeId(n), i).index))
                _u32(out, arity - params)
                for i in range(params, arity):
                    _u32(out, self.position(view.child(NodeId(n), i).index))
            elif kind == _N_LITERAL:
                out.append(_E_LIT)
                _u32(out, self.reference(head.decl, UInt32(head.part)))
                bytes.clear()
                view.append_bytes(PoolId(UInt32(row.payload)), bytes)
                _u32(out, len(bytes))
                out.extend(bytes[:])
            elif kind == _N_LOCAL:
                raise _refuse("a declaration's terms are closed")
            else:
                raise _refuse("a class or foreign node cannot be a declaration's node")


def _fields(view: DagView, d: DeclId, kind: UInt8, mut tables: _DagTables, collecting: Bool,
            mut out: List[UInt8], mut budget: Budget, redirect: Dict[UInt32, UInt32] = Dict[UInt32, UInt32]()) raises BankError:
    """Walk the row's operands by `decl_layout`: collect the roots, or write ST1.4's fields."""
    var layout = decl_layout(kind).as_bytes()
    var at = 0
    var bytes = List[UInt8]()
    var i = 0
    while i < len(layout):
        var c = layout[i]
        if c == _STAR or c == _FLAG:
            var n = Int(view.decl_operand(d, at))
            at += 1
            if not collecting:
                if c == _STAR:
                    _u32(out, n)
                else:
                    out.append(UInt8(n))
            var end = i + 1
            while layout[end] != _SEMI:
                end += 1
            for _ in range(n):
                for j in range(i + 1, end):
                    at = _field(view, d, kind, layout[j], at, tables, collecting, out, bytes, budget, redirect)
            i = end + 1
            continue
        at = _field(view, d, kind, c, at, tables, collecting, out, bytes, budget, redirect)
        i += 1


def _dag_declaration_names(view: DagView, d: DeclId, name: Optional[String] = None) raises BankError -> List[UInt8]:
    """A `DECL` row's ST1.4 name fields as section 7 lists them (ST7.3): each `S` field by `decl_layout`, a later
    one after a zero byte; `name`, when given, in place of the first (a provider's canonical name, as
    `_dag_declaration_bytes` writes it). Read from the row's operands, not from the written bytes."""
    var layout = decl_layout(view.decl_kind(d)).as_bytes()
    # The fields in operand order, a repeated group expanded by its count.
    var letters = List[UInt8]()
    var at = 0
    var i = 0
    while i < len(layout):
        var c = layout[i]
        if c == _STAR or c == _FLAG:
            var n = Int(view.decl_operand(d, at))
            at += 1
            letters.append(0)  # the count's operand
            var end = i + 1
            while layout[end] != _SEMI:
                end += 1
            for _ in range(n):
                for j in range(i + 1, end):
                    letters.append(layout[j])
            i = end + 1
            continue
        letters.append(c)
        i += 1
    var out = List[UInt8]()
    var first = True
    for k in range(len(letters)):
        if letters[k] != _S:
            continue
        if not first:
            out.append(0)
        if first and name:
            out.extend(name.value().as_bytes())
        else:
            view.append_bytes(PoolId(view.decl_operand(d, k)), out)
        first = False
    return out^


def _field(view: DagView, d: DeclId, kind: UInt8, letter: UInt8, at: Int, mut tables: _DagTables, collecting: Bool,
           mut out: List[UInt8], mut bytes: List[UInt8], mut budget: Budget,
           redirect: Dict[UInt32, UInt32] = Dict[UInt32, UInt32]()) raises BankError -> Int:
    """One field at operand `at`; returns the next operand."""
    budget.charge(1)
    if letter == _J:
        return at + 1  # a `Proven`'s proof: the export table carries it
    var v = view.decl_operand(d, at)
    if letter == _T or letter == _R:
        if collecting:
            tables.root(view, v, budget)
        else:
            _u32(out, tables.position(v))
    elif not collecting:
        if letter == _S:
            bytes.clear()
            view.append_bytes(PoolId(v), bytes)
            _u32(out, len(bytes))
            out.extend(bytes[:])
        elif letter == _N:
            # A type constructor's arity is a u32; every other immediate is a u8 code or flag.
            if kind == DECL_TYPE_CONSTRUCTOR:
                _u32(out, Int(v))
            else:
                out.append(UInt8(v))
        elif letter == _D:
            var target = redirect.get(v, v) if len(redirect) > 0 else v
            _u32(out, tables.reference(target))
    return at + 1


def _dag_declaration_bytes(view: DagView, d: DeclId, ids: _DeclIds, mut keys: Scratch, mut budget: Budget,
                           name: Optional[String] = None,
                           redirect: Dict[UInt32, UInt32] = Dict[UInt32, UInt32]()) raises StoreError -> List[UInt8]:
    """A `DECL` row as ST1.4's version-one declaration bytes; its identity is `identity` of them (Definition I-2).

    `name`, when given, replaces the row's own name, the first field of
    the forms that start with one: a library writes a `Proven` or `Axiom`
    provider under its canonical name (theory/library.md). `redirect`, when
    nonempty, remaps cited declaration operands (e.g. a dropped Rule-L1
    restatement to its earlier provider during snapshot transcription).

    Raises:
        StoreError: `MISSING_DEPENDENCY` for a cited declaration with no identity yet; `LIBRARY` for a `Proven`
            with one to six type parameters not declared as its key, a part that is not a constant as a head, an
            open term or a malformed row; `LIMIT` for budget.
    """
    var tables = _DagTables()
    var nodes = List[UInt8]()
    var fields = List[UInt8]()
    var kind: UInt8
    try:
        kind = view.decl_kind(d)
        if kind == DECL_PROVEN:
            var params = Int(view.decl_operand(d, 2))
            if params >= 1 and params <= PERMUTED and not _in_key_form(view, d, params, keys, budget):
                raise _refuse("a theorem with one to six type variables is declared as its statement's key")
        var arrow = view.head(HeadId(view.core().arrow)).decl
        _fields(view, d, kind, tables, True, fields, budget, redirect)
        tables.write_nodes(view, arrow, nodes, budget)
        _fields(view, d, kind, tables, False, fields, budget, redirect)
    except e:
        raise _bank(e)
    if name:
        if decl_layout(kind).byte_length() == 0 or decl_layout(kind).as_bytes()[0] != _S:
            raise StoreError(StoreErrorKind.LIBRARY, "a declaration form without a leading name cannot be renamed")
        var old = Int(fields[0]) | (Int(fields[1]) << 8) | (Int(fields[2]) << 16) | (Int(fields[3]) << 24)
        var renamed = List[UInt8](capacity=len(fields) - old + name.value().byte_length())
        _u32(renamed, name.value().byte_length())
        renamed.extend(name.value().as_bytes())
        renamed.extend(fields[4 + old:])
        fields = renamed^
    var out = List[UInt8](capacity=1 + 4 + 36 * len(tables.refs) + len(nodes) + len(fields))
    out.append(UInt8(32) + kind)
    _u32(out, len(tables.refs))
    for r in tables.refs:
        var id = ids.get(UInt32(r >> 32))
        for i in range(32):
            out.append(id.bytes[i])
        _u32(out, Int(r & 0xFFFF_FFFF))
    out.extend(nodes[:])
    out.extend(fields[:])
    return out^


# ---------------------------------------------------------------------------
# Reading: ST1.4 bytes back into a bank.


struct _CoreHeads(ImplicitlyCopyable, Movable):
    """The structural heads a rebuilt node table uses, from the bank's `CoreIds`."""

    var bvar: UInt32
    var tvar: UInt32
    var app: UInt32
    var lam: UInt32
    var let_: UInt32
    var arrow: UInt32

    def __init__(out self, view: DagView):
        var c = view.core()
        self.bvar = c.bvar
        self.tvar = c.tvar
        self.app = c.app
        self.lam = c.lam
        self.let_ = c.let_
        self.arrow = c.arrow


@fieldwise_init
struct _Rebuilt(ImplicitlyCopyable, Movable):
    var decl: DeclId
    var kind: UInt8


def _rebuild_declaration(data: Span[UInt8, _], refs: Dict[Identity, UInt32], heads: _CoreHeads, view: DagView,
                         mut w: DagWriter, segment: SegId, parent: TheoryId, proof: UInt32,
                         mut budget: Budget, as_axiom: Bool = False,
                         local: Dict[Identity, UInt32] = Dict[Identity, UInt32]()) raises StoreError -> _Rebuilt:
    """Intern a declaration's node table, declare its row and register a new constant's, type constructor's or literal
    kind's head.

    Args:
        data: The ST1.4 bytes.
        refs: Earlier declarations, borrowed without copying the accumulated table.
        heads: The bank's structural heads.
        view: A view of the bank that holds every cited declaration, for their heads.
        w: The bank's writer.
        segment: The partition's segment.
        parent: The theory the declaration is declared in.
        proof: For a `Proven`, the proof node the export table names; otherwise ignored.
        budget: Charged per byte, entry and operand.
        as_axiom: Declare a `Proven` as an `Axiom` with the same fields, without its proof: a statement-only
            import's stand-in (ST9.8). The bytes, and so the identity, are the `Proven`'s.
        local: Current partition declarations; these shadow an earlier identity (I4b).

    Raises:
        StoreError: `FORMAT` for malformed bytes; `MISSING_DEPENDENCY` for an unknown identity; `LIBRARY` for a
            refused row; `LIMIT` for budget.
    """
    var r = _DeclarationReader(data)
    var decls = List[UInt32]()
    var parts = List[UInt16]()
    var kind: UInt8
    try:
        kind = r.kind()
        if as_axiom and kind == DECL_PROVEN:
            # The statement-only form has the same bytes and omits the zero-byte proof field.
            kind = DECL_AXIOM
        for _ in range(r.count(36)):
            var cited = r.reference()
            var id = cited[0]
            var part = cited[1]
            var found = local.get(id)
            if not found:
                found = refs.get(id)
            if not found:
                raise BankError(BankErrorKind.UNKNOWN_ID, String("a declaration cites an identity the session lacks, at byte ", r.at - 36))
            decls.append(found.value())
            parts.append(part)
    except e:
        if e.kind == BankErrorKind.UNKNOWN_ID:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, e.message)
        raise _bank(e)
    var nodes = List[NodeId]()
    var children = List[NodeId]()
    try:
        var n = r.count(1)
        for _ in range(n):
            budget.charge(1)
            var entry = r.node()
            var e = entry.tag
            children.clear()
            var head: UInt32
            var payload: UInt64 = 0
            if e == _E_TVAR:
                payload = UInt64(w.intern_bytes(entry.bytes, budget).index)
                for i in range(len(entry.first)):
                    var at = entry.first[i]
                    var cls = _ref(decls, at)
                    children.append(w.intern_node(_head_of(view, cls, parts[at]), 0, Span(List[NodeId]()), budget))
                head = heads.tvar
            elif e == _E_TCON or e == _E_CONST:
                head = _head_of(view, _ref(decls, entry.value), parts[entry.value]).index
                for i in range(len(entry.first)):
                    children.append(_node(nodes, entry.first[i]))
                for i in range(len(entry.second)):
                    children.append(_node(nodes, entry.second[i]))
            elif e == _E_BVAR:
                head = heads.bvar
                payload = UInt64(entry.value)
            elif e == _E_LIT:
                head = _head_of(view, _ref(decls, entry.value), parts[entry.value]).index
                payload = UInt64(w.intern_bytes(entry.bytes, budget).index)
            else:
                if e == _E_APP:
                    head = heads.app
                    children.append(_node(nodes, entry.value))
                else:
                    head = heads.arrow if e == _E_ARROW else (heads.lam if e == _E_LAM else heads.let_)
                for i in range(len(entry.first)):
                    children.append(_node(nodes, entry.first[i]))
            nodes.append(w.intern_node(HeadId(head), payload, Span(children), budget))
        # Fields, by the form's operand grammar.
        var ops = List[UInt32]()
        var name = List[UInt8]()
        var fields = _FieldWalker(kind)
        while True:
            var field = fields.next(r)
            if not field:
                break
            var entry = field.value()
            if entry.letter == _STAR or entry.letter == _FLAG:
                ops.append(UInt32(entry.value))
            else:
                _read_field(entry, decls, nodes, proof, w, ops, name, budget)
        r.finish()
        var d = w.declare(kind, segment, parent, Span(ops))
        # A new constant or type constructor gets its head; parts' heads come with their part field.
        # Heads are not published: any name unique in the bank serves.
        var names = _split(name)
        if kind == DECL_TYPE_CONSTRUCTOR:
            _ = w.register_head(Span(_label("type:", names[0])), ops[1], False, 0, 0, False, 0, d, budget, kind=_N_TYPE)
        elif kind == DECL_CONSTANT or kind == DECL_OVERLOADED_CONSTANT or kind == DECL_DEFINITION:
            var params = ops[2] if kind != DECL_DEFINITION else ops[4]
            _ = w.register_head(Span(_label("const:", names[0])), params, True, 0, 0, False, 0, d, budget, kind=_N_CONST)
        elif kind == DECL_TYPE_DEFINITION:
            # Part 0 the type, 1 `abs`, 2 `rep` (Definition I-1), each over the type's parameters.
            var params = ops[3]
            _ = w.register_head(Span(_label("type:", names[0])), params, False, 0, 0, False, 0, d, budget, kind=_N_TYPE)
            _ = w.register_head(Span(_label("const:", names[1])), params, True, 0, 0, False, 0, d, budget, kind=_N_CONST, part=1)
            _ = w.register_head(Span(_label("const:", names[2])), params, True, 0, 0, False, 0, d, budget, kind=_N_CONST, part=2)
        elif kind == DECL_SPECIFICATION:
            # Part i, 1 ≤ i ≤ k, the constant cᵢ over the type variables of vᵢ's type; part k + 1 is its fact.
            var witness = DeclId(ops[len(ops) - 1])
            var prefix = _WitnessTypes(view, witness)
            for i in range(Int(ops[0])):
                var params = _type_vars(view, prefix.at(view, i + 1, budget), budget)
                _ = w.register_head(Span(_label("const:", names[i])), UInt32(params), True, 0, 0, False, 0, d, budget,
                                    kind=_N_CONST, part=UInt16(i + 1))
        elif kind == DECL_LITERAL_KIND:
            # The kind's head `lit:<name>`, over a pooled encoding, as `Constructor.declare_literal_kind` registers it.
            _ = w.register_head(Span(_label("lit:", names[0])), 0, False, PAYLOAD_POOLED, 0, False, 0, d, budget,
                                kind=_N_LITERAL)
        elif kind == DECL_CLASS:
            # Part 0 the class, a sort atom; part 1 its predicate `of_class_c : itself(α) → Prop` (K2.8).
            _ = w.register_head(Span(_label("class:", names[0])), 0, False, 0, 0, False, 0, d, budget, kind=_N_CLASS)
            _ = w.register_head(Span(_label("const:class.", names[0])), 1, True, 0, 0, False, 0, d, budget, kind=_N_CONST, part=1)
        return _Rebuilt(d, kind)
    except e:
        raise _bank(e)


def _split(joined: List[UInt8]) -> List[List[UInt8]]:
    var out = List[List[UInt8]]()
    out.append(List[UInt8]())
    for b in joined:
        if b == 0:
            out.append(List[UInt8]())
        else:
            out[len(out) - 1].append(b)
    return out^


def _label(prefix: StaticString, name: List[UInt8]) -> List[UInt8]:
    var out = List[UInt8]()
    out.extend(prefix.as_bytes())
    out.extend(name[:])
    return out^


@always_inline
def _ref(decls: List[UInt32], position: Int) raises BankError -> UInt32:
    if position >= len(decls):
        raise _refuse("a reference position outside the table")
    return decls[position]


@always_inline
def _node(nodes: List[NodeId], position: Int) raises BankError -> NodeId:
    if position >= len(nodes):
        raise _refuse("a node position that is not earlier")
    return nodes[position]


def _head_of(view: DagView, decl: UInt32, part: UInt16 = 0) raises BankError -> HeadId:
    var h = view.head_of(DeclId(decl), part)
    if not h:
        raise _refuse("a cited declaration has no head")
    return h.value()


def _read_field(field: _FieldInput, decls: List[UInt32], nodes: List[NodeId], proof: UInt32,
                mut w: DagWriter, mut ops: List[UInt32], mut name: List[UInt8], mut budget: Budget) raises BankError:
    budget.charge(1)
    if field.letter == _S:
        if len(name) > 0:
            name.append(0)
        name.extend(field.bytes)
        ops.append(w.intern_bytes(field.bytes, budget).index)
    elif field.letter == _N:
        ops.append(UInt32(field.value))
    elif field.letter == _T or field.letter == _R:
        ops.append(_node(nodes, field.value).index)
    elif field.letter == _D:
        ops.append(_ref(decls, field.value))
    elif field.letter == _J:
        ops.append(proof)
