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

## After slice B review (reviewer-B/sonnet)
- Route X record range corrected from `funceq-design.md` L5–L20 to L5–L27 (steps 8–10, the first-step analysis and the
  divided forms, are at L23–L27; reviewer-B was limited to L5–L20 and could not validate F3/F4).
- `prop:4.3.ldp#route-x`, `prop:4.3.sdp#route-x`: orchestrator answer to F3/F4 — DEPS kept (first-step analysis with
  M_{1,inf}, Prop 4.5/4.6 laws, independence of Y and X on Z>=0, choice of r), locators re-pointed to record L23–L27, NOTE
  explains that the case bridges are proved directly (packet P7) instead of via `eq:4.21`, `eq:4.22`,
  `prop:4.3#case1-Eless`. Not reviewed in final form.

## After slice E review (reviewer-E/sonnet)
- `cor:1.13#skipfree-first-passage`: new SOURCE_GAP step added by reviewer-E (F4); not self-reviewable.
- `cor:1.13#route-skipfree`: after the review the orchestrator replaced the wrong "S4 T5 / ruling R4" label by ERRATA
  AUTO-16 (S4 §2.2 item 2 / G7) in TITLE, NOTE and the `bg25:lem7.6#regularity` EDGE label; EXTRACTION_SPEC §3 corrected.

## After global review part 1 (reviewer-global-1/sonnet)
- New records from fixes F1, F2, F4 (`prop:4.3#route-x-case-bridge`, `prop:4.3#route-x-combine`, `prop:4.6#route-x-locality`,
  `ext:standard-stable-domain-scale`) were proposed in abbreviated form; the orchestrator completed the template fields
  (contract, source-statement fields, EDGE lines with the record locators, NOTE) and added them to the coverage items
  `inv` of Props 4.3, 4.6 and the (7.21) item. Not reviewed in final form.
- Part 1 skimmed the `lem:3.5` chain and some `def:7.2#*`, `cor:1.11#*`, `def:1.10.wd#*` nodes (its own report); a residual
  fresh pass covers them.

## After global review part 2 (reviewer-global-2/sonnet)
- F1–F4 applied. New SOURCE_GAP steps `lem:5.9#step-laplace-to-pgf-adapter`, `lem:6.11#step-one-plus-nu-glue` were proposed in
  abbreviated form; the orchestrator completed the template fields (contract IDs, PROOF_SOURCE = the source-audit gap
  locators S2 G14 / S3 G11, NOTE prefixed SOURCE_GAP) and added them to the Lemma 5.9 / 6.11 coverage items.
- F5 (optional separate `rem:2.2` node) not applied: it would feed no root; part 2 itself judged the AUTO-15 coverage sound.

## After global review part 3 (reviewer-global-3/sonnet, residual)
- Fixes F1–F13, F15, F16 applied (multi-target headings F9–F12 split per target). Records PASSed by part 3 and unchanged
  were marked REVIEWED by reviewer-global-3. Every record part 3 created or changed is left PROPOSED for a final distinct
  check (part 4): see `grep -n PROPOSED DEPGRAPH*.md`.
- Orchestrator adjudication of part 3's questions: (1) Remark 2.2 coverage by `thm:1.9.va#eq1.14` stays (AUTO-15; a node
  would feed no root). (2) `ext:standard-stable-domain-scale` stays one external leaf (the stable FCLT is proved in Lean,
  `Infrastructure/StableFCLT`). (3) Steps 8/9 of the Route X record: step 9 is the reading that reproduces the printed
  (4.5)/(4.6) (first step east gives S = 0, face gives the shifted walk); F2 follows it. (4) The entry formula and the
  L-A2/L-A3 bridges are SOURCE_GAP steps of the AUTO-10 re-route (a re-route that keeps the statements; the paper route
  remains in the graph). (5) `ext:bgw26a-lem4.2` as the Claim R input is checked at Lean level (P2 used `contain_arrows`).
