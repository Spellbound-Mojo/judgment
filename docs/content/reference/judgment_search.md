# judgment_search reference

The public API of the optional concurrent proof-search and lemma-checking package: every name
its `__init__.mojo` exports, rendered from the sources' docstrings. The
contract is on the [concurrent proof search page](judgment_search.md). Build
the package with `pixi run build-search`.

## Example

<!-- example: docs/examples/search/first.mojo -->

## Running a search

<!-- api: src/judgment_search/_dag_first_io.mojo first -->

<!-- api: src/judgment_search/_search_common.mojo SearchLimits -->

<!-- api: src/judgment_search/_search_common.mojo SearchResult -->

<!-- api: src/judgment_search/_search_common.mojo SearchEvidence -->

## The three steps

<!-- api: src/judgment_search/_dag_first_io.mojo prepare_first -->

<!-- api: src/judgment_search/_dag_first_io.mojo SearchPlan -->

<!-- api: src/judgment_search/_dag_first_io.mojo first_io -->

<!-- api: src/judgment_search/_search_common.mojo SearchOutcome -->

<!-- api: src/judgment_search/_dag_first_io.mojo commit_first -->

## Checking lemmas

<!-- example: docs/examples/search/lemmas.mojo -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo check_lemmas -->

<!-- api: src/judgment_search/_dag_lemmas.mojo LemmaJob -->

<!-- api: src/judgment_search/_dag_lemmas.mojo LemmaProof -->

<!-- api: src/judgment_search/_dag_lemmas.mojo LemmaReport -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo prepare_lemmas -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo LemmaPlan -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo lemmas_io -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo LemmaOutcomes -->

<!-- api: src/judgment_search/_dag_lemmas_io.mojo commit_lemmas -->

## Capacities

<!-- api: src/judgment_search/_search_common.mojo MAX_WORKERS -->

<!-- api: src/judgment_search/_search_common.mojo MAX_CANDIDATES -->

<!-- api: src/judgment_search/_dag_lemmas.mojo MAX_JOBS -->

## Additional session and checked exports

<!-- api: src/judgment_search/_dag_lemmas.mojo LemmaStatement -->
