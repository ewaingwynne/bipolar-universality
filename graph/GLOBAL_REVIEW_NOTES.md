# Records no fresh agent has reviewed in their final form (orchestrator)

Appended after each slice review is applied. The global reviewer checks every record listed here.

## After slice A review (reviewer-A/sonnet)
- `def:1.1`, `def:1.2`, `rem:2.4` and items `inv:definition:1.1`, `inv:definition:1.2`, `inv:remark:2.4`: added by reviewer-A
  (fixes F8, F13); not self-reviewable.
- `inv:remark:2.2`: reviewer-A proposed a node `rem:2.2` (ERRATA R2). A node with no dependents feeds no frozen root
  (graph invariant), so the orchestrator covers Remark 2.2 by `thm:1.9.va#eq1.14`, whose conclusion is the relation
  (paper L3381 "as claimed in Remark 2.2"); ERRATA AUTO-15.
- `rem:2.4` gained its source consumer: `thm:1.9.vb#step1-notation` (slice D) now depends on it (L4432–L4434
  "as in Remark 2.4"). The slice D reviewer sees this edge.
- reviewer-A: Slices B–E nodes using LDP/SDP vocabulary may need a `def:1.2` edge (global pass).
