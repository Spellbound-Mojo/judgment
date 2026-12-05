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

The pinned skill's examples can be checked with the activated compiler using
`python .agents/skills/mojo-fp-development/scripts/check_examples.py --fp-root PATH`,
where PATH is a clean FP checkout at the pinned commit with its nightly
ancestry available locally. Report the actual compiler, dependency commit,
test outcomes and material unverified guarantees.
