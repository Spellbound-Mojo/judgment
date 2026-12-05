# Working on judgment

Read `docs/content/contributing/development.md` before changing the packages.
For Mojo library changes, apply `.agents/skills/mojo-fp-development/SKILL.md`
and `.agents/skills/mojo-syntax/SKILL.md`. Start with the selection table,
adapt the linked example, read each applicable contract, and run the checks
appropriate to the change. Record justified exceptions beside the affected
contract. Skill revisions are recorded in `dependencies.toml` and the vendored
syntax skill's `SOURCE.md`.
Start end-user documentation at `docs/content/guides/getting-started.md`.

## Scope and contracts

This is the unified Mojo 1.2 repository for the `judgment` public API,
`judgment_core` trusted kernel, `termbank`, `judgment_shell`, `scalar`, and
optional `judgment_store`. They share one version and one toolchain.
`scripts/packages.py` owns package imports and build order. Pixi installs APN
from `modular-community`. Its default environment activation compiles fp_mojo
from the exact nightly revision in `dependencies.toml` using the pinned compiler.
fp_mojo is part of the trusted base.

The system architecture and kernel contracts are in `docs/content/architecture/`
and `docs/content/spec/`. Component specifications and normative theory live
under `docs/content/library/`, `docs/content/scalar/`, and `docs/content/store/`.
Read the affected ground rules and cite their mathematical requirements.

## Code design

- Only `judgment_core` creates checked judgments. Authoring, profiles,
  persistence, and external engines establish results through its public rules.
- Keep imports downward. No implementation package imports the public facade.
  Scalar and the default facade do not depend on Store or polynomial algorithms.
- Do not access private kernel or termbank storage from other components.
  The import checker is not a type system or an in-process security sandbox;
  ownership and private-member use in implementation packages require review.
- Preserve G1–G16, LG1–LG6, XG1–XG7, and SG1–SG6: deterministic results,
  bounded work, explicit capacities, checked handles, atomic failure, and
  independently implemented reference checks.
- Do not change profile axioms, mathematical definitions, or serialized formats
  as part of package maintenance. Review implementation phases with an agent
  that tries to break their assumptions.

## Working agreements

- Existing user authorization takes precedence. Discuss changes that depart
  from agreed public API or mathematical contracts before implementing them.
- Commit or push only when asked. Push to `main` directly; do not create PRs.
  Run relevant gates locally; do not monitor CI unless asked.
- Treat external APN and polynomial sources as read-only unless separately
  authorized. Do not run Pixi in an APN checkout.
- Keep maintained documentation in `docs/content/`, public API documentation in
  source docstrings, and executable examples in `docs/examples/` and its manifest.
  Do not add completed implementation plans or chronological work logs.
- Report failures and omitted gates plainly. Use targeted checks while editing;
  run the relevant complete component gate before reporting it qualified.
