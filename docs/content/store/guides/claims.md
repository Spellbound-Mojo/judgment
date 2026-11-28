# External claims

A result can rest on an answer from an external tool, such as a computer
algebra system or a solver. `judgment_shell` keeps such an answer as a
*claim*: a hypothesis with its provenance (the query, the decider, its
version), never an axiom. A library holds closed theorems only, so a claim
reaches a library as an explicit antecedent of the theorem that rests on it.

## Tracking a claim in a session

```text
var claims = ClaimTable(s)
var h = assume_claim(s, claims, frame, proposition, "x = x?", "solver", "1", budget)
var guarded = export_claims(s, claims, step, [h, frame], budget)
var report = label(s, claims, guarded, budget)
```

- `assume_claim(session, claims, parent, proposition, query, decider,
  version, budget)` assumes the proposition over `parent` and records the
  claim, with its provenance, on the assumption frame. Assuming one
  proposition twice over one frame gives one frame, and claims are kept per
  frame and decider: a second decider's claim on that frame is kept beside
  the first.
- `export_claims(session, claims, step, frames, budget)` exports a checked
  step across the claimed frames: each claim becomes an explicit antecedent,
  a *guard*, of the exported step, and the table keeps its provenance.
- `label(session, claims, step, budget)` computes the step's evidence label:
  its level (`EvidenceLevel.CHECKED` for a checked step) and the external
  claims it rests on.
- `discharge(session, claims, guarded, proof, budget)` discharges a claimed
  premise of a guarded step with a proof of it.

## Publishing a guarded theorem

Prove the guarded step as a theorem (`prove_step`), export it, and add it to
a change like any other session theorem ([changing a library](changing.md)).
The library stores the theorem and its proof rows; it stores no claim
table. Its statement carries every claim as an implication antecedent, so
the theorem is true whatever the tool said.

## Citing it again

A session opened over the library's snapshot (`Session.open(lib.snapshot(budget))`)
cites the theorem with `import_fact`. The cited step's label has no external
claims: its antecedents are explicit implications, and a proof that
discharges one with an ordinary hypothesis stays conditional on it.

## Example

<!-- example: docs/examples/store/records_and_claims.mojo -->

## See also

- [Loading a library](loading.md)
- [Publishing a library](publishing.md)
