# Developing Judgment

Use Mojo 1.2.0 (`2016d0cd`) and the `fp_mojo` nightly revision recorded in
`dependencies.toml`. FP is part of the trusted base. Requalify affected
kernel, ownership and execution contracts before changing its revision.

## Environment and source identity

Run `pixi install --locked` from the repository root. Default-environment
activation fetches the exact FP commit once, verifies its clean source,
and compiles it through the existing immutable artifact cache. It installs
the module, license and checked provenance under the environment's `lib/mojo`.
All ordinary Pixi compiler entry points use this artifact, including direct
source imports, documentation examples and bindings. Cache keys include the
compiler and dependency artifact hashes. The documentation and reference
environments have their own dependencies and skip this activation.

An interrupted installation is repaired on the next activation. A changed
cached source checkout is reported so local work can be preserved. Refresh
the environment with `pixi install --locked` after removing an old packaged
FP dependency. The activation hook refuses to overwrite a Conda-managed FP.

## Development standards

Apply the vendored functional development skill at
`.agents/skills/mojo-fp-development/SKILL.md` and the Mojo syntax skill at
`.agents/skills/mojo-syntax/SKILL.md`.
The functional skill's exact upstream commit is in `dependencies.toml`.
The syntax copy records its source and digests in its `SOURCE.md`.
Read the selection table, relevant contracts and executable examples before
changing a mechanism. Record justified exceptions beside their contract.

Each Cloud task has an isolated workspace. Use its existing checkouts and
create a Git worktree only when explicitly requested.

## Qualification

Run `pixi run scripts-test`, `pixi run layering`, `pixi run kernel-isolation`
and the complete gate for each affected component. For search changes use
`pixi run test-search`, then run the search documentation examples with
`pixi run docs-test --with-search --only docs/examples/search/ --output .cache/search-docs`.
The output directory must be fresh. The ordinary system gate is `pixi run test`.

Documentation example reports use the same non-passing `skipped` and `incomplete`
outcomes as the suite. An unmatched `--only` filter fails before compilation.
Missing Python cores and `--skip-python` leave selected examples skipped and the
run non-passing; `--require-python` blocks setup if a required core is unavailable.
Use `--only .mojo` for an explicitly scoped Mojo gate, as CI does. The separate
`pixi run core-test` gate requires the Python documentation examples.
Reports are published atomically before setup and after each settled example,
including out-of-order completions. Interruptions cancel queued checks and drain
running checks under their existing deadlines, preserving completed results and
marking the run incomplete. Setup errors also retain a non-passing report.

For a Store run, fetch its pinned inputs explicitly with
`python scripts/store/fetch_opentheory.py`, then run
`python scripts/suite.py --with-store --report .cache/store-suite.json tests/store/`.
The direct suite command checks the selected programs' required fixtures before
building packages or starting the compiler. It checks archive hashes and compares
extracted articles with the authenticated archive members. Missing or corrupt
inputs produce a nonzero exit and a `blocked` report with affected checks and
repair instructions. Path filters and shards check only their own requirements;
`--plan` remains an inventory operation. The reference scripts also require the
complete accepted corpus from `table.tsv` when invoked directly.

Suite reports distinguish `passed`, `failed`, `skipped` and `incomplete` program
outcomes. Python contracts report unittest counts and skip reasons as structured
data. Skips, expected failures, empty discovery and empty shards do not qualify
as passes. A report's `complete` status means execution finished; `passed: true`
requires a passing outcome for every selected check. Reports are published
atomically during execution, so an interrupted run retains settled outcomes
without becoming a passing report.

The early fixture check applies to the direct suite entry point. `pixi run
test-all` also runs its declared fixture-download and documentation-build
dependencies before entering the suite.

The pinned skill's examples can be checked with the activated compiler using
`python .agents/skills/mojo-fp-development/scripts/check_examples.py --fp-root PATH`,
where PATH is a clean FP checkout at the pinned commit with its nightly
ancestry available locally. Report the actual compiler, dependency commit,
test outcomes and material unverified guarantees.
