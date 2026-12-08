# Brief S7-Z1+T — §7 wave 1: cell basics and generic walk estimates

Design: `review/plans/section7-design.md` — read §0 (decisions), §1.2 (the cell M_{0,n}), §2.0 (I1, I2, I4) and §4.1
packet rows **S7-Z1** and **S7-T**. The frozen surface already exists: `Frozen/Defs/{StageVtx,instQuiverStageVtx,
IsLowerBdyVtx,IsUpperBdyVtx,IsRightBdyVtx,IsLRHeadVtx,HasOutEdge,HasInEdge}.lean` and the anchors
`Frozen/Anchors/{cor_1_12,cor_1_13,cor_7_3,cor_1_11}.lean` (DRAFT_SORRY: read them, never import them). ERRATA AUTO-9,
AUTO-16 (skip-free route for Cor 1.13 bullet 3) apply. These packets prove internal infrastructure only; no anchor.

## S7-Z1 (cell basics; `Internal/Section7/Cell.lean`, `CellEmbed.lean`, more files if needed)
Boundary lists of `stage ξ 0 n` as vertex lists matching the frozen boundary predicates; the sub-map embedding
`stage ξ 0 n ↪ stage ξ 0 n'` (n ≤ n′) as a quiver hom injective on vertices, and into the infinite map
(`Vtx ξ`/`HalfPlane`); monotonicity of `XDPKind.dist` under such embeddings (paths map to paths; for LDP lengths are
preserved, for SDP give the inequality that holds); `stageN` versions; a.s. every vertex of the cell is reachable
from x₀ (or the exact reachability statement the cell corollaries need — check §2.1/§2.2 Step 1 of the design).
Reuse bipolar-busemann (`QEmb`, `RestrQ`, `OutClosed`, `HalfToPlaneAt`, `Internal/KMSW/*`, `Internal/Infinite/*`)
and this project's `Internal/FuncEq/{ReachClosed,Locality,StageTau,LeftBoundary}.lean` before writing new code.

## S7-T (generic walk estimates; `Infrastructure/Walk7/*.lean`)
I1 and I2 of §2.0: P(τ_{−m} > n) ≤ C m n^{−1/2}; τ_{±r}/r² tight (upper and lower, `∀ε ∃A ∀r`); Kolmogorov/Doob maximal
bound `P(max_{j≤n}|Z(j)| > a√n) ≤ C/a²`; the `σ ≤ 2 max|Z| + 1` boundary-length bound if it is a walk statement.
**Much already exists — reuse it:** `Infrastructure/WalkTail/{Persistence,Kolmogorov,Moments,AbsMoment}.lean`
(`negProb_le`: first strict ladder time tail ≤ C/√n for skip-free centred walks; `kolmogorov_skipFree`), busemann
`Infrastructure/Walk/Fluct/*`, `Internal/Walk/Renewal.lean`, and `Internal/Sec7Base/{WaldStep,Stopping}.lean`.

Files: new only, each ≤ 1500 lines; drafts in `.lake/probes/s7z/`. Another worker writes `Internal/Sec6/`
concurrently — do not touch it. State every main lemma so that the later packets S7-D/E/F/G can consume it (write a
short API list at the top of each file's docstring). Report as hard rule 10 requires, with the exact statements of
all main lemmas.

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

