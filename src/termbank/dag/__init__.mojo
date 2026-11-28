"""The trusted DAG storage of the stateless kernel (docs/content/spec/dag-storage.md, TD1.x).

`termbank.dag` stores every row of the checked logic in one commit
sequence: chunked columns that never move and are read without a lock
(TD1.3), compact ids assigned in commit order (TD1.1), references only to
smaller sequence numbers (TD1.2), exact deduplication through
segment-local, pre-sized open-addressing indexes (TD1.10), views as
published sequence numbers (TD1.4), and a verified watermark that only a
`Verdict` advances (TD1.5), with the verified facts and snapshot answers it
carries (TD1.6). Spill blocks keep a SHA-256 in RAM and are verified on
read (TD1.11). Workspaces overlay a frozen prefix, nest, truncate to marks
and commit with an id translation (TD1.12).
"""
from .bank import DagBank
from .column import Column
from .ids import (
    AnswerId, CtxId, DSetId, DagLimits, DeclId, FactId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId,
    RowId, SegId, Seq, TABLES, T_ANSWER, T_CONTEXT, T_DECL, T_DSET, T_FACT, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL,
    T_PROOF, T_SEGMENT, T_THEORY, TheoryId,
)
from .kinds import (
    ANSWER_ACU_OPERATORS, ANSWER_AFTER, AUTHORING_RULES, ANSWER_BINDING, ANSWER_CARRIER, ANSWER_CLOSURE, ANSWER_ENTAILS,
    ANSWER_INCLUDES, ANSWER_JOIN, ANSWER_KINDS, ANSWER_MEMBER, ANSWER_SIGNATURE, ANSWER_WITNESS, DECL_ACU_OPERATOR,
    DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_CONSTANT, DECL_DEFINITION, DECL_FACT, DECL_INSTANCE,
    DECL_INSTANCE_DEFINITION, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_SPECIFICATION,
    DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DEP_DECL, DEP_HYP, DEP_LOCAL, DEP_SORT, DEP_TVAR, ENTRY_ASSUME,
    ENTRY_FIX, ENTRY_NONE, K_APPLY, K_BOUND, K_CLASS, K_CONSTANT, K_FOREIGN, K_LAMBDA, K_LET, K_LITERAL, K_LOCAL,
    K_TVAR, K_TYPE_CONSTRUCTOR, LITERAL_LAWS, LITERAL_OPS, LOCAL_FLAG, PAYLOAD_IMMEDIATE, PAYLOAD_NONE,
    PAYLOAD_POOLED, RULE_ABS_THM, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM, RULE_ASSUME,
    RULE_AXIOM, RULE_BETA_CONV, RULE_CLASS_RELATION, RULE_CONVERT, RULE_DEDUCT_ANTISYM, RULE_DEFINE_CONST,
    RULE_DEFINE_CONST_LIST, RULE_DEFINE_INSTANCE, RULE_DEFINE_SORTED_TYPE_OP, RULE_DEFINE_TYPE_OP, RULE_EQ_ABSTRACT,
    RULE_EQ_APPLY, RULE_EQ_MP, RULE_EQ_REFL, RULE_EQ_SUBST, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT,
    RULE_FALSE_ELIM, RULE_FIRST_AUTHORING, RULE_FIRST_DECLARATION, RULE_FORALL_ELIM, RULE_FORALL_INTRO,
    RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_INSTANCE, RULE_LAST_AUTHORING, RULE_LAST_DECLARATION,
    RULE_LIFT, RULE_ND_LIFT, RULE_ND_OF_CLASS, RULE_OF_CLASS, RULE_OR_ELIM, RULE_OR_LEFT, RULE_OR_RIGHT,
    RULE_PROVE_HYP, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_THM, RULE_TRANS, RULE_TRANSPORT, RULE_TRUTH,
    RULE_UNCONSTRAIN, RULE_USE, TVAR_FLAG, decl_layout, dependency_tag_table, layout_letter_table, operand_tables,
    proof_layout,
)
from .spill import MIN_BLOCK
from .verdict import VERDICT_ROWS, VERDICT_THEORY, Verdict
from .store import CoreIds, WorkspaceMark
from .view import AnswerKey, AnswerRow, ContextRow, FactKey, ReaderEpoch, DagView, DeclRow, LiteralRow, FactRow, HeadRow, LocalRow, NodeRow, ProofRow, RowRef
from .writer import INTERN_CHARGE, DagWriter
from .workspace import Translation, Workspace
