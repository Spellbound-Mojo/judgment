# judgment_core reference

The public API of the `judgment_core` stateless checking kernel: every name
`src/judgment_core/__init__.mojo` exports, rendered from the sources'
docstrings. The design is on the stateless checker page,
the kernel page, and the
conversion page. Names that begin with `_` are not
part of the public API (see [the trusted base](../architecture/trusted-base.md)).

Application and proof-authoring code works through `Session`
([proof-authoring guide](../library/guides/proof-authoring.md)) and the
[API guide](../guides/api.md).

## The stateless checker

Pure local checks of `termbank.dag` rows against their children's verified
facts, chunk checking (`check_chunk`, `check_dag_chunk`), declaration and
theory verification (`check_declaration`, `check_theory`), the construction
engine (`Constructor`) and its derived rules (`Derivations`), statement keys,
and the logic core prefix (KC1,
K1.12).

<!-- api: src/judgment_core/checker_base.mojo Answer -->

<!-- api: src/judgment_core/checker_base.mojo Chunk -->

<!-- api: src/judgment_core/checker_base.mojo CheckFail -->

<!-- api: src/judgment_core/checker_base.mojo Fact -->

<!-- api: src/judgment_core/checker_base.mojo Facts -->

<!-- api: src/judgment_core/checker_base.mojo FACT_CANONICAL -->

<!-- api: src/judgment_core/checker_base.mojo Info -->

<!-- api: src/judgment_core/checker_base.mojo Refusal -->

<!-- api: src/judgment_core/checker_base.mojo RefusalKind -->

<!-- api: src/judgment_core/checker_base.mojo DETAIL_CONTEXT -->

<!-- api: src/judgment_core/checker_facts.mojo term_info -->

<!-- api: src/judgment_core/checker_facts.mojo th_includes -->

<!-- api: src/judgment_core/checker_engine.mojo member_answer -->

<!-- api: src/judgment_core/checker_view.mojo CheckView -->

<!-- api: src/judgment_core/checker_scratch.mojo Scratch -->

<!-- api: src/judgment_core/checker_scratch.mojo ScratchLimits -->

<!-- api: src/judgment_core/checker_rules.mojo check_proof -->

<!-- api: src/judgment_core/checker_chunk.mojo ChunkVerdict -->

<!-- api: src/judgment_core/checker_chunk.mojo check_chunk -->

<!-- api: src/judgment_core/checker_chunk.mojo chunk_allowance -->

<!-- api: src/judgment_core/checker_keys.mojo PERMUTED -->

<!-- api: src/judgment_core/checker_keys.mojo StatementKey -->

<!-- api: src/judgment_core/checker_keys.mojo statement_key -->

<!-- api: src/judgment_core/checker_terms.mojo type_params -->

<!-- api: src/judgment_core/checker_terms.mojo compare_refs -->

<!-- api: src/judgment_core/checker/dag_view.mojo DagCheckView -->

<!-- api: src/judgment_core/checker/dag_view.mojo check_dag_chunk -->

<!-- api: src/judgment_core/checker/construct.mojo Constructor -->

`ConstructorWithError` and `DerivationsWithError` accept a
`ConstructionFailure` implementation to select the error type reported to
their caller. `ConclusionWork` owns a prepared inference computation that
can run on a worker before its result is integrated in source order.

<!-- api: src/judgment_core/checker/construct.mojo ConstructorWithError -->

<!-- api: src/judgment_core/checker/construct.mojo ConclusionWork -->

<!-- api: src/judgment_core/checker/construct.mojo ConstructorMark -->

<!-- api: src/judgment_core/checker/construct.mojo WriterSource -->

<!-- api: src/judgment_core/checker/construct.mojo WorkspaceSlot -->

<!-- api: src/judgment_core/checker/construct.mojo Produced -->

<!-- api: src/judgment_core/checker/construct.mojo UNKNOWN -->

<!-- api: src/judgment_core/checker/derived.mojo Derivations -->

<!-- api: src/judgment_core/checker/derived.mojo DerivationsWithError -->

<!-- api: src/judgment_core/checker/theory.mojo TheoryVerdict -->

<!-- api: src/judgment_core/checker/theory.mojo check_declaration -->

<!-- api: src/judgment_core/checker/theory.mojo check_theory -->

<!-- api: src/judgment_core/checker/core_prefix.mojo core_prefix -->

<!-- api: src/judgment_core/checker/verdict.mojo refusal_code -->

<!-- api: src/judgment_core/checker/verdict.mojo rows_verdict -->

## Declarations

Core names, exact literal values, canonical byte codecs, and law codes used
by theory declarations (K1.3,
C1.4).

<!-- api: src/judgment_core/literal_values.mojo LiteralImpl -->

<!-- api: src/judgment_core/literal_values.mojo LiteralValue -->

<!-- api: src/judgment_core/literal_values.mojo PolyValue -->

<!-- api: src/judgment_core/literal_values.mojo PolyTerm -->

<!-- api: src/judgment_core/literals.mojo decode -->

<!-- api: src/judgment_core/literals.mojo encode -->

<!-- api: src/judgment_core/literals.mojo encoded_length -->

<!-- api: src/judgment_core/law_codes.mojo law_code -->

<!-- api: src/judgment_core/inspect.mojo LiteralOp -->

<!-- api: src/judgment_core/inspect.mojo LiteralLaw -->

<!-- api: src/judgment_core/inspect.mojo CoreName -->

## Limits and proofs

The limits of a literal operation
(K1.1), and the rule
tags with their operand layouts
(K1.10): `rule_layout`
gives a tag's operand grammar.

<!-- api: src/judgment_core/limits.mojo Limits -->

<!-- api: src/judgment_core/inspect.mojo RuleTag -->

<!-- api: src/judgment_core/layout.mojo rule_layout -->

## Errors

Typed kernel error values and error kinds
(K1.1).

`ConstructionFailure` lets construction clients choose how to report bank,
checker, and constructor refusals. `KernelError` preserves their typed causes
for kernel clients; Store uses its own `StoreError` implementation.

<!-- api: src/judgment_core/errors.mojo ConstructionFailure -->

<!-- api: src/judgment_core/errors.mojo KernelError -->

<!-- api: src/judgment_core/errors.mojo ErrorKind -->
