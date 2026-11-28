"""The independent reference checks, outside the trusted base.

`reference_checker.mojo` re-checks sequent rows of a `termbank.dag` bank
independently of the checker (G16). `br_expand.mojo` writes the
bridge-rule expansion of a proof row in `br_format.mojo`'s format, and
`br_reference.mojo` checks it independently, for the bridge-rule gate.
Only tests import this package; no other module of `judgment_core` does,
which `pixi run layering` checks. It exports nothing.
"""
