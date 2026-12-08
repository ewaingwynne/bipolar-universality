# Brief S7-R — §7: finite-map reversal correspondence (G10)

Design: `review/plans/section7-design.md` §0, §1.2, §2.0 item **I5**, §2.2 (Cor 1.13 bullet 2 from bullet 1 by reversal),
§2.8 (Lemma 7.8 Step 2, reversal+reflection), §4.1 row **S7-R**. Internal infrastructure only; no anchor.

Goal: for the finite KMSW stage map (`stage ξ 0 n` / `stageN ζ n`, busemann `Internal/KMSW/*`), the map with **all
edges reversed** is (isomorphic, as a quiver with its boundary structure and root) to the stage map of the reversed
walk Z̃(·) = (R(n−·) − R(n), L(n−·) − L(n)) with steps transformed by `Step.swap` (dual weights `Weights.dual`,
`nuDual`, frozen in bipolar-busemann), root correspondence λ̃₀ ↔ λ_n^{rev}; consequences: `XDPKind.dist` in the
reversed map equals `dist` with arguments swapped in the original (LDP and SDP), the lower/upper boundaries swap
(`IsLowerBdyVtx` ↔ `IsUpperBdyVtx`, `HasOutEdge` ↔ `HasInEdge`), and the law statement: under `W.lawN` the reversed
n-step walk has the law of the `W.dual` walk (exact time-reversal of i.i.d. steps). Both flavours of the design
(`revDual` and the reflection `revRefl` used in §2.8, class-level, with the weight `U(ℓ)c^s∏ω^f` invariant) — do
`revDual` first; `revRefl` only if time permits.

Templates (read, never import): DLQG1 `.lake/packages/DirectedDistances/DirectedDistances/**/KMSW/StageReversalPhi.lean`
(`kmswStage_exists_reversal_phi`, `kmswReversalPhi_present/upper/inverse/lower_preimage`, `kmswSlotLink_mirror`) and
`Section7/CellSDPRevCorr*` (`cellSdpRevCorr`) — they are triangulation-only (faces (2,2)); here faces are arbitrary
`Step.face x y`. Check busemann for existing pieces first (`Internal/Mirror/*` transfers laws of finite maps under
mirroring — maybe exactly the needed map-level statement in another guise; sealed `lemma_2_14`; `Weights.dual`).

Committed API to reuse: `Internal/Section7/{Cell,CellEmbed}.lean` (boundary lists, embeddings). Another worker
concurrently writes `Internal/Section7/{CellReach,LiveIndex,BdyTimes}.lean` — do not touch those.

Files: new only, `Internal/Section7/Reversal*.lean`, each ≤ 1500 lines; drafts in `.lake/probes/s7r/`. Probe axioms of
every new public theorem; run `python3 -I tools/name_clash.py`. If it does not fit, land a clean prefix and report
exact statements of what remains. Report as hard rule 10 requires.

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

