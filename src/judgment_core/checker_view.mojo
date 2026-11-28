"""The read-only view the checker reads through.

`CheckView` is the checker's side of `termbank.dag`'s `DagView`
(`checker/dag_view.mojo` adapts one to the other): in-place
reads of single fields (KC1.2, item 2), exact read-only lookups bounded by
a row (item 3), verified facts (item 4) and the checked theory snapshot's
answers (item 5). A view is cheap to copy: an implementation holds
an `ArcPointer` to the bank's storage and a few scalars, so a copy costs a
reference-count increment (KC1.13, item 6).

Every method may raise `CheckFail`: an implementation maps a spilled block
that fails its digest to `STORAGE` and a broken storage invariant to
`INTERNAL` (KC1.9, item 1). A method never allocates per call, and none
returns a whole record.

Methods marked *snapshot* are answers the theory pass publishes (KC1.11,
TD1.6).
"""
from termbank.dag import CoreIds

from .checker_base import CheckFail, Fact, SortAnswer


trait CheckView(Copyable):
    """An immutable snapshot of `termbank.dag` as the checker reads it."""

    # ------------------------------------------------------------ the sequence

    def top(self) -> UInt64:
        """Give the sequence number below which rows are readable.

        Returns:
            `top()` of KC1.2.
        """
        ...

    def theory_mark(self) -> UInt64:
        """Give the sequence number below which the theory pass has accepted every declaration and theory row.

        Returns:
            The theory mark.
        """
        ...

    def locate(self, seq: UInt64) raises CheckFail -> UInt64:
        """Find the table and id of a sequence number (TD1.1, item 4).

        Args:
            seq: A sequence number below `top()`.

        Returns:
            `table << 32 | id`.

        Raises:
            CheckFail: `STORAGE`; `INTERNAL`.
        """
        ...

    def count(self, table: Int, seq: UInt64) raises CheckFail -> UInt32:
        """Count the rows of a table below a sequence number (TD1.1, item 4).

        Args:
            table: The table (`T_*`).
            seq: A sequence number at most `top()`.

        Returns:
            The count; every id below it is a row before `seq`.

        Raises:
            CheckFail: `STORAGE`; `INTERNAL`.
        """
        ...

    def core(self) -> CoreIds:
        """Give the core prefix's rows.

        Returns:
            The core ids.
        """
        ...

    # ------------------------------------------------------------------ heads

    def head_key(self, h: UInt32) raises CheckFail -> UInt64:
        """Read a head's key: `fnv1a64` of its name.

        Args:
            h: A head.

        Returns:
            The key.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_name(self, h: UInt32) raises CheckFail -> UInt32:
        """Read a head's name.

        Args:
            h: A head.

        Returns:
            The name's `POOL` row.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_payload(self, h: UInt32) raises CheckFail -> UInt8:
        """Read a head's payload kind.

        Args:
            h: A head.

        Returns:
            `PAYLOAD_NONE`, `PAYLOAD_IMMEDIATE` or `PAYLOAD_POOLED`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_binder(self, h: UInt32) raises CheckFail -> UInt8:
        """Read how many variables a head binds over its last argument.

        Args:
            h: A head.

        Returns:
            0 or 1.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_flags(self, h: UInt32) raises CheckFail -> UInt8:
        """Read a head's flags.

        Args:
            h: A head.

        Returns:
            Its flags.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_class(self, h: UInt32) raises CheckFail -> UInt8:
        """Classify a head: the kind of every node it heads (`K_*`).

        Args:
            h: A head.

        Returns:
            The kind.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_decl(self, h: UInt32) raises CheckFail -> UInt32:
        """Read the declaration a head belongs to.

        Args:
            h: A head.

        Returns:
            The declaration, or `NONE` for a structural head.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_head(self, d: UInt32) raises CheckFail -> UInt32:
        """Find the head of a declaration (TD1.10, head by declaration).

        Args:
            d: A declaration.

        Returns:
            Its head, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ------------------------------------------------------------------- pool

    def pool_length(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a pooled string's length.

        Args:
            p: A `POOL` row.

        Returns:
            Its byte count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def pool_fnv(self, p: UInt32) raises CheckFail -> UInt64:
        """Read a pooled string's `fnv1a64`.

        Args:
            p: A `POOL` row.

        Returns:
            The hash.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def pool_read(self, p: UInt32, mut out: List[UInt8]) raises CheckFail:
        """Append a pooled string's bytes to a caller's buffer.

        Args:
            p: A `POOL` row.
            out: The buffer.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lookup_bytes(self, bytes: List[UInt8], below: UInt32) raises CheckFail -> UInt32:
        """Find the pooled string with these bytes.

        Args:
            bytes: The bytes.
            below: Only rows below this id count.

        Returns:
            The row, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ------------------------------------------------------------------ nodes

    def node_head(self, n: UInt32) raises CheckFail -> UInt32:
        """Read a node's head.

        Args:
            n: A node.

        Returns:
            Its head.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_payload(self, n: UInt32) raises CheckFail -> UInt64:
        """Read a node's payload; a `POOL` row under a pooled head.

        Args:
            n: A node.

        Returns:
            Its payload.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_arity(self, n: UInt32) raises CheckFail -> UInt32:
        """Read a node's child count.

        Args:
            n: A node.

        Returns:
            The count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_child(self, n: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read one child of a node.

        Args:
            n: A node.
            i: A position below its arity.

        Returns:
            The child.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_shash(self, n: UInt32) raises CheckFail -> UInt64:
        """Read a node's structural hash.

        Args:
            n: A node.

        Returns:
            The hash.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_loose(self, n: UInt32) raises CheckFail -> UInt32:
        """Read a node's loose bound.

        Args:
            n: A node.

        Returns:
            One more than its greatest loose index, or 0.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def node_flags(self, n: UInt32) raises CheckFail -> UInt8:
        """Read a node's flags.

        Args:
            n: A node.

        Returns:
            Its flags.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lookup_node(self, head: UInt32, payload: UInt64, children: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """Find the node with this content, by an exact comparison.

        Args:
            head: Its head.
            payload: Its payload.
            children: Its children.
            below: Only nodes below this id count (KC1.2, item 6).

        Returns:
            The node, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ----------------------------------------------------------------- locals

    def local_depth(self, l: UInt32) raises CheckFail -> UInt32:
        """Read a local's binding depth: the depth of the frame that fixes it.

        Args:
            l: A `LOCAL` row.

        Returns:
            Its binding depth.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def local_name(self, l: UInt32) raises CheckFail -> UInt32:
        """Read a local's name.

        Args:
            l: A `LOCAL` row.

        Returns:
            Its name, a `POOL` row.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def local_type(self, l: UInt32) raises CheckFail -> UInt32:
        """Read a local's type.

        Args:
            l: A `LOCAL` row.

        Returns:
            Its type node.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def local_frame(self, l: UInt32) raises CheckFail -> UInt32:
        """Find the frame that fixes a local (K1.5; TD1.7).

        Args:
            l: A `LOCAL` row.

        Returns:
            The `CONTEXT` row whose entry fixes it, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # --------------------------------------------------------------- contexts

    def ctx_parent(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's parent.

        Args:
            c: A frame.

        Returns:
            Its parent, `NONE` for the empty frame.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_theory(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's theory.

        Args:
            c: A frame.

        Returns:
            Its theory.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_entry_kind(self, c: UInt32) raises CheckFail -> UInt8:
        """Read a frame's entry kind.

        Args:
            c: A frame.

        Returns:
            `ENTRY_NONE`, `ENTRY_FIX` or `ENTRY_ASSUME`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_entry(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's entry.

        Args:
            c: A frame.

        Returns:
            A `LOCAL` for a fix, a `NODE` for an assume, `NONE` for a rebase.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_depth(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's depth.

        Args:
            c: A frame.

        Returns:
            The frames on the chain below it.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_jump(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's jump pointer.

        Args:
            c: A frame.

        Returns:
            Its jump frame.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_sorts(self, c: UInt32) raises CheckFail -> UInt32:
        """Read a frame's sorted type variables, a `DSET` of tag-6 items (TD1.7, Definition LC-7(5)).

        Args:
            c: A frame.

        Returns:
            The set.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def ctx_ancestor(self, c: UInt32, depth: UInt32, mut steps: UInt64) raises CheckFail -> UInt32:
        """Find the frame at a depth on a frame's chain, by its jump pointers.

        Args:
            c: A frame.
            depth: A depth at most `ctx_depth(c)`.
            steps: Increased by the links followed: from a frame deeper than `depth`, its jump when that is not
                shallower than `depth`, else its parent.

        Returns:
            The ancestor of `c` (or `c`) at that depth.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ------------------------------------------------------------------- sets

    def hset_count(self, h: UInt32) raises CheckFail -> UInt32:
        """Read a hypothesis set's size.

        Args:
            h: An `HSET` row.

        Returns:
            Its item count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def hset_item(self, h: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read an item of a hypothesis set; items strictly increase.

        Args:
            h: An `HSET` row.
            i: A position.

        Returns:
            The proposition's node.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lookup_hset(self, items: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """Find the hypothesis set with these items.

        Args:
            items: Strictly increasing node ids.
            below: Only rows below this id count.

        Returns:
            The row, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def dset_count(self, d: UInt32) raises CheckFail -> UInt32:
        """Read a dependency set's size.

        Args:
            d: A `DSET` row.

        Returns:
            Its item count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def dset_item(self, d: UInt32, i: UInt32) raises CheckFail -> UInt64:
        """Read an item of a dependency set; items strictly increase.

        Args:
            d: A `DSET` row.
            i: A position.

        Returns:
            The item, `tag << 32 | id`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lookup_dset(self, items: List[UInt64], below: UInt32) raises CheckFail -> UInt32:
        """Find the dependency set with these items.

        Args:
            items: Strictly increasing items.
            below: Only rows below this id count.

        Returns:
            The row, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # --------------------------------------------------------------- theories

    def theory_count(self, t: UInt32) raises CheckFail -> UInt32:
        """Read a theory's version-vector length.

        Args:
            t: A `THEORY` row.

        Returns:
            Its entry count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def theory_entry(self, t: UInt32, i: UInt32) raises CheckFail -> UInt64:
        """Read an entry of a theory's version vector; segments strictly increase.

        Args:
            t: A `THEORY` row.
            i: A position.

        Returns:
            `segment << 32 | count`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lookup_theory(self, entries: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """Find the theory with this version vector.

        Args:
            entries: Entries as (segment, count) pairs, segments strictly increasing.
            below: Only rows below this id count.

        Returns:
            The row, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def theory_published(self, t: UInt32) -> Bool:
        """Decide whether the theory pass has published its decision on a theory, so its snapshot entries may be read.

        Args:
            t: A theory.

        Returns:
            True when the theory row is below the theory mark.
        """
        ...

    def signature_of(self, t: UInt32) raises CheckFail -> UInt32:
        """Give a theory's signature theory (*snapshot*, `SIGNATURE`).

        Args:
            t: A theory.

        Returns:
            Its signature theory, or `NONE` when the snapshot has no answer.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ----------------------------------------------------------- declarations

    def decl_kind(self, d: UInt32) raises CheckFail -> UInt8:
        """Read a declaration's kind (`DECL_*`).

        Args:
            d: A declaration.

        Returns:
            Its kind.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def head_part(self, h: UInt32) raises CheckFail -> UInt32:
        """Read which part of its declaration a head names: 0 for a declaration's own head.

        Args:
            h: A head.

        Returns:
            The part.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def part_head(self, d: UInt32, part: UInt32) raises CheckFail -> UInt32:
        """Find the head of a part of a declaration: a type definition's `abs` (1) and `rep` (2), a specification's
        constants (1 to k), a class's predicate (1); part 0 is `decl_head` (TD1.10, head by declaration).

        Args:
            d: A declaration.
            part: The part.

        Returns:
            Its head, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_operand_count(self, d: UInt32) raises CheckFail -> UInt32:
        """Read how many operands a declaration has, in its form's grammar (TD1.7, `decl_layout`).

        Args:
            d: A declaration.

        Returns:
            The operand count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_operand(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read one operand of a declaration, in its form's grammar (TD1.7, `decl_layout`).

        Args:
            d: A declaration.
            i: A position below `decl_operand_count`.

        Returns:
            The operand.

        Raises:
            CheckFail: `STORAGE`; `MISMATCH` for a position out of range.
        """
        ...

    def decl_segment(self, d: UInt32) raises CheckFail -> UInt32:
        """Read a declaration's segment.

        Args:
            d: A declaration.

        Returns:
            Its segment.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_position(self, d: UInt32) raises CheckFail -> UInt32:
        """Read a declaration's position in its segment, from 1.

        Args:
            d: A declaration.

        Returns:
            Its position.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_parent(self, d: UInt32) raises CheckFail -> UInt32:
        """Read the theory a declaration is declared in.

        Args:
            d: A declaration.

        Returns:
            The theory.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_type(self, d: UInt32) raises CheckFail -> UInt32:
        """Read a declaration's type: a constant's or definition's type, a literal kind's carrier.

        Args:
            d: A declaration.

        Returns:
            The type node, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_params(self, d: UInt32) raises CheckFail -> UInt32:
        """Read a declaration's type-parameter count (`s_params`): a constant's type arguments.

        Args:
            d: A declaration.

        Returns:
            The count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def decl_param(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read a declaration's type parameter.

        Args:
            d: A declaration.
            i: A position below `decl_params`.

        Returns:
            The type variable's node.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def acu_targs(self, d: UInt32) raises CheckFail -> UInt32:
        """Read an ACU operator's type-argument count (`s_ntargs`).

        Args:
            d: An ACU operator declaration.

        Returns:
            The count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def acu_targ(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read an ACU operator's type-argument pattern.

        Args:
            d: An ACU operator declaration.
            i: A position.

        Returns:
            The type node.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def acu_unit(self, d: UInt32) raises CheckFail -> UInt32:
        """Read an ACU operator's unit pattern.

        Args:
            d: An ACU operator declaration.

        Returns:
            The unit's node, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lit_impl(self, kind: UInt32) raises CheckFail -> UInt8:
        """Read a literal kind's implementation code (`LITBIND.implementation`).

        Args:
            kind: A literal-kind declaration.

        Returns:
            The `LiteralImpl` code.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lit_base(self, kind: UInt32) raises CheckFail -> UInt32:
        """Read a literal kind's base kind (`LITBIND.base`).

        Args:
            kind: A literal-kind declaration.

        Returns:
            The base kind, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def lit_bind(self, kind: UInt32, op: Int) raises CheckFail -> UInt32:
        """Read the instance a literal kind binds to an operation (`LITBIND.bind`).

        Args:
            kind: A literal-kind declaration.
            op: A `LiteralOp` code.

        Returns:
            The instance's node, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ------------------------------------------------- signatures (*snapshot*)

    def sig_acu_count(self, sig: UInt32, constant: UInt32) raises CheckFail -> UInt32:
        """Count the ACU operator declarations of a constant in a signature (*snapshot*; TD1.6 `ACU_OPERATORS`).

        Args:
            sig: A signature theory.
            constant: A constant's declaration.

        Returns:
            The count.

        Raises:
            CheckFail: `STORAGE`; `UNREADY` when the snapshot has no answer.
        """
        ...

    def sig_acu(self, sig: UInt32, constant: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read one ACU operator declaration of a constant in a signature, in the snapshot's fixed order (*snapshot*).

        Args:
            sig: A signature theory.
            constant: A constant's declaration.
            i: A position.

        Returns:
            The ACU operator's declaration.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def sig_binding(self, sig: UInt32, instance: UInt32) raises CheckFail -> UInt32:
        """Find the literal operation an instance is bound to in a signature (*snapshot*; TD1.6 `BINDING`).

        Args:
            sig: A signature theory.
            instance: A constant instance's node.

        Returns:
            `kind << 4 | op`, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def sig_carrier(self, sig: UInt32, type: UInt32) raises CheckFail -> UInt32:
        """Find the literal kind whose carrier a type is in a signature (*snapshot*; TD1.6 `CARRIER`).

        Args:
            sig: A signature theory.
            type: A type node.

        Returns:
            The literal kind, or `NONE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def visible(self, theory: UInt32, d: UInt32) raises CheckFail -> Bool:
        """Decide whether a declaration is visible in a theory.

        Args:
            theory: A theory.
            d: A declaration.

        Returns:
            True when it is.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def member(self, theory: UInt32, type: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """Read whether a type has a sort in a theory, with the declarations used (*snapshot*, `MEMBER`; Definition Y-9).

        Args:
            theory: A theory.
            type: A type node.
            sort: A sort node.

        Returns:
            The published answer, if any: its verdict, its `DSET` of instance and class-relation declarations, its weight.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def witness(self, theory: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """Read whether a sort is witnessed in a theory, with the witness's declarations (*snapshot*, `WITNESS`; Definition Y-12a).

        Args:
            theory: A theory.
            sort: A sort node.

        Returns:
            The published answer, if any.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def entails(self, theory: UInt32, sort: UInt32, other: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """Read whether a sort entails another in a theory, with the class relations used (*snapshot*, `ENTAILS`; Definitions Y-9, Y-10a).

        Args:
            theory: A theory.
            sort: A sort node.
            other: Another sort node.

        Returns:
            The published answer, if any.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def sort_declarations(self, kind: UInt8, key: UInt32, mut out: List[UInt32]) raises CheckFail:
        """Append, in commit order, every instance (`kind` `DECL_INSTANCE`) of a type constructor or class relation (`DECL_CLASS_RELATION`) from a subclass; `key` `NONE` for all of the kind.

        The list is not filtered to a theory: the caller keeps the ones its theory includes.

        Args:
            kind: `DECL_INSTANCE` or `DECL_CLASS_RELATION`.
            key: The type constructor or subclass, or `NONE`.
            out: Receives the declarations.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ----------------------------------------------------------------- proofs

    def proof_rule(self, p: UInt32) raises CheckFail -> UInt8:
        """Read a proof row's kind.

        Args:
            p: A `PROOF` row.

        Returns:
            Its kind (TD1.8).

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_ops(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's operand count.

        Args:
            p: A `PROOF` row.

        Returns:
            The count.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_op(self, p: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's operand.

        Args:
            p: A `PROOF` row.
            i: A position.

        Returns:
            The operand.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_conclusion(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's conclusion.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `NODE`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_hyps(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's hypothesis set.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `HSET`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_deps(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's dependency set.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `DSET`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_context(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's context.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `CONTEXT`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_signature(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's signature theory.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `THEORY`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    def proof_home(self, p: UInt32) raises CheckFail -> UInt32:
        """Read a proof row's home theory.

        Args:
            p: A `PROOF` row.

        Returns:
            Its `THEORY`.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...

    # ------------------------------------------------------------------ facts

    def fact(self, node: UInt32, sig: UInt32) raises CheckFail -> Optional[Fact]:
        """Find a published verified fact (KC1.2, item 4).

        Args:
            node: A node.
            sig: A signature theory.

        Returns:
            The fact with the smallest origin, or None.

        Raises:
            CheckFail: `STORAGE`.
        """
        ...
