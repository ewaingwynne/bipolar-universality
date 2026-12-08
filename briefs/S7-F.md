# Brief S7-F (+H prep) — §7: SDP lower bound of Cor 1.13 (bullet 3) and bullet 2 from bullet 1 by reversal

Design: `review/plans/section7-design.md` §0, §1.2, §2.2 items 1 and 3, §4.1 rows **S7-F** and **S7-H**; paper §7
(`source/paper.txt` L4570–L5222) and BG25 §7 Lemmas 7.5, 7.6 (`source/secondary/`); ERRATA AUTO-16. Template (read,
never import): DLQG1 `Paper/Section7/{SdpTri,CellSDPLower*,SdpFluctuation}`. Frozen target: `Frozen/Anchors/cor_1_13.lean`
(DRAFT_SORRY — never import; read its three conjuncts).

## Part 1 — bullet 3 (`Internal/Section7/CellSdpLower*.lean`)
Prove `cellSdpLower (W) (δ) … : ∃ C > 1, ∀ n ≥ 1, 1 − δ/3 ≤ W.lawZ.real {ξ | <third conjunct of cor_1_13, verbatim>}`.
Route: committed `Section7.sdpRegular` (`SdpRegular.lean`: P(∃ r ≤ k, X(r) ≤ −a k^{2/dS}) ≥ 1 − ε for the SDP Busemann
function), ladder/hitting-time tails and tightness (`StepWalkTails.lean`, `Infrastructure/Walk7/*`), the LR boundary
times (`BdyTimes.lean`: `LR_entry_eta`, `lt_LRn_iff_eta_le`), reachability (`CellReach.lean`:
`lr_head_reachable_root` — x₀ reaches every LR head with finite sdp), embeddings with SDP monotonicity
(`stageEmb_sdp_ge`, `planeEmb_sdp_ge`), the live-index identities (`LiveIndex.lean`) and the deterministic long-path
technique of `LongPath*.lean` adapted to SDP (BG25 Lemma 7.5: an SDP lower bound via the Busemann function along the east
boundary: sdp(x₀, x_r) ≥ −X(r) type inequality within the cell). Small n: enlarge C.

## Part 2 — bullet 2 from bullet 1 (`Internal/Section7/Cor113Rev.lean`)
Using the committed reversal (`Reversal*.lean`: `revIso_stage`, `RevIso.dist_eq`, the boundary/`HasOutEdge`↔`HasInEdge`
swaps, `lawN_rev_stage`/`lawN_map_revSeq` : `W.lawN.map (revSeq n) = W.dual.lawN`), prove: **if** the first conjunct of
`cor_1_13` holds (as a probability bound `1 − δ' ≤ P(...)`, for all n ≥ 1, some C) for the weights `W.dual`, **then** the
second conjunct holds with the same bound for `W`. Check the transfer from `stage ξ 0 n` under `W.lawZ` to
`stageN ζ n` under `W.lawN` and back (the stage depends only on the first n steps); check that `W.dual` has the same
γ, dL, dS (`gammaOf W.dual = gammaOf W`; prove it from the frozen definitions — `rho`/`sigma` under `dual`).
State this as `bullet2_of_bullet1_dual` with explicit hypotheses (it is a conditional helper with a distinct name; the
final assembly will feed it bullet 1 for `W.dual`).

Files: new only, each ≤ 1500 lines; drafts in `.lake/probes/s7f/`. Another worker concurrently writes
`Internal/Section7/{CellLdpUpper*,Cor112}.lean` — do not touch. Probe axioms of every new public theorem; run
`python3 -I tools/name_clash.py`. If it does not fit, land a clean prefix and report exact statements of what remains.
Report as hard rule 10 requires.

## Hard rules (verbatim)
## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarUniversality/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarUniversality/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarUniversality/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check). Objects defined in
    `BipolarBusemann/Frozen/` are reused, never redefined.

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.

