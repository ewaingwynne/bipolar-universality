# Brief S7-G — §7: SDP upper bound, Cor 1.13 bullet 1 (exit map), and the Cor 1.13 assembly

Design: `review/plans/section7-design.md` §0, §1.2, §2.2 item 2, §4.1 rows **S7-G1, S7-G2, S7-H**, §5; paper §7
(`source/paper.txt` L4570–L5222, the SDP cell argument and (7.27)–(7.28)) and BG25 §7 Lemmas 7.7, 7.8
(`source/secondary/`). Template (read, never import): DLQG1 `Paper/Section7/CellSDPUpper*`.
Frozen target: `Frozen/Anchors/cor_1_13.lean` (DRAFT_SORRY — never import).

## Goal
1. `cellSdpUpper1 (W : Weights) (δ) (hδ : 0 < δ) : ∃ C > 1, ∀ n ≥ 1, 1 − δ/3 ≤ W.lawZ.real {ξ | <first conjunct of
   cor_1_13, verbatim>}` — for **every** `W : Weights` (it is applied to `W.dual` below).
2. `cor_1_13_proof`, binders and conclusion textually identical to the anchor: bullet 1 from (1); bullet 2 from the
   committed `Section7.bullet2_of_bullet1_dual W δ' (cellSdpUpper1 W.dual …)` (`Cor113Rev.lean`; it uses
   `gammaOf_dual`); bullet 3 from the committed `Section7.cellSdpLower` (`CellSdpLower.lean`, failure δ/3); union bound,
   common C = max, and measurability of the three prefix-dependent events (see `Meas.measurableSet_stage_dep`).

## Route for (1) (design §2.2 item 2; BG25 Lemma 7.8 with the changed Step 3)
Steps 1–2 as in the LDP case: Busemann sup-tightness `Section7.busemannSup_sdp` (`BusemannSup.lean`) for X and for the
shifted X_n (stationarity), boundary lengths (`stageN_boundary_length_le`, `sigma_le_of_bound`, `lawN_maximal_L/R`).
Step 3 (G9, the exit map): from a lower-boundary vertex x with an outgoing non-missing edge, follow the leftmost SDP
geodesic of M_{0,∞}; let z be its exit vertex on the upper boundary of the cell; the suffix after z stays in M_{n,∞}
(the left boundary of M_{n,∞} has no incoming edges: sealed busemann `lemma_2_13_*` + Remark 2.12); pick w on the suffix
with both Busemann identities (7.28) (coalescence in both maps: busemann `qGeod*`, `coalescence?`); then
sdp(x, z) ≤ |X(·)| + |X_n(·)| terms ≤ 2K on the good event. Use the committed boundary dictionaries:
`CellLdpUpperBdy.lean` (`upper_target`, `ur_eq_lamId`, `head_ur_eq_endId`, `xk_pos_head` — upper boundary ↔ x^n_k of
M_{n,∞}), `BdyTimes.lean`, `LiveIndex.lean` (merge identities `left/right_merge_time`, `planeVtx_*_merge`),
`CellReach.lean` (`exists_upper_reachable_of_hasOut`, `dist_sdp_eq_top_iff`), embeddings (`halfEmb`, `planeEmb`,
SDP monotonicity), SDP half-plane Busemann inequality `sdp_busemann_le_length` (`CellSdpLowerDet.lean`), FuncEq locality
(`FutureOnlyFrom`, `SamePlaneVtx`, `half_fin_eq_of_futureOnlyFrom`, `east_match`, `ae_futureOnlyFrom_xk`).

Another worker is concurrently finishing Cor 1.12 in `Internal/Section7/{CellLdpUpper*,Cor112}.lean` (lower-boundary
dictionary, plane identification of upper targets, a `{n ≤ t}` → `{0 ≤ t}` distance prefunctor). Do NOT edit their files;
if you need the same lemma, write your own SDP version under a distinct name (or import theirs once committed — check
`git log` for new commits before duplicating).

Files: new only, `Internal/Section7/{CellSdpExit*,CellSdpUpper*,Cor113}.lean`, each ≤ 1500 lines; drafts in
`.lake/probes/s7g/`. Probe axioms of every new public theorem; run `python3 -I tools/name_clash.py`; whitespace-normalized
diff of `cor_1_13_proof` against the anchor. If it does not fit, land a clean prefix (the deterministic exit lemma first)
and report exact statements of what remains. Report as hard rule 10 requires.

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

