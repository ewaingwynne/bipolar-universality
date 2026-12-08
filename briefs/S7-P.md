# S7-P — planar separation on the upper-left boundary of a stage (for Lemma 7.8)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Paper: `source/universality.pdf`, proof of
Lemma 7.8 (`source/paper.txt` L4946–5017), which follows [BG25, Lemma 7.13]
(`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L6048–6120). Design: `review/plans/section7-design.md`
§2.8 and risk R2.

## Goal
The last paragraph of Lemma 7.8 uses: "the vertices x0, y′, ẑ′(r), ẑ(r), y, x_r are ordered along the left boundary
of M̂(r). By planarity, any two paths in M̂(r) from x0 to y and from y′ to x_r must have a vertex in common."
In Lean the hat cell is `stageN ζ k` (`k + 1 = hatTauR r ζ`), and its left boundary from the source to the sink is
the upper-left chain: `ulVtx s i`, `0 ≤ i ≤ |UL|` (`Internal/Section7/HatPairDef.lean`), with `ẑ` at index
`zHatIdx ζ s`.

Prove, in a new file `BipolarUniversality/Internal/Section7/PlanarSeparation.lean` (split into more files if
needed, ≤ 1500 lines each), a **general deterministic statement for every stage** `s = stageN ζ k` (any
`ζ : ℕ → Step`, any `k`):

> For indices `a ≤ b ≤ (stageN ζ k).UL.length` and vertices `u0 u1 ua ub : StageVtx (stageN ζ k)` with
> `ulVtx s 0 = some u0.1`, `ulVtx s b = some ub.1`, `ulVtx s a = some ua.1`, `ulVtx s |UL| = some u1.1`,
> every quiver path `P : Quiver.Path u0 ub` and every `Q : Quiver.Path ua u1` (in `instQuiverStageVtx`) share a
> vertex (state it with an explicit support/vertex-list predicate you define, or as
> `∃ w, w ∈ P.support ∧ w ∈ Q.support`-style using whatever path-vertex API the project already has; check
> `Internal/Section7/LongPath*.lean`, `CellSdpExitPath.lean`, `CellLdpUpperPlane.lean` for existing path API).

Then a corollary in the form Lemma 7.8 consumes: from `XDPKind.sdp.dist u0 ub ≤ N₁` and `XDPKind.sdp.dist ua u1 ≤ N₂`
(both finite) deduce `XDPKind.sdp.dist u0 u1 ≤ N₁ + N₂` (concatenate the prefix of a geodesic P up to the common
vertex with the suffix of Q). Look at how `XDPKind.dist` is defined (Frozen) and at `cellUp_dist_of_fin`,
`sdpExit_dist_of_fin` for patterns.

(The statement is the discrete Jordan fact: chords (0,b) and (a,|UL|) of the boundary cycle interlace.) The degenerate cases
`a = 0` or `b = |UL|` are trivial (shared endpoint).

## Suggested routes (pick after studying the KMSW step semantics in the bipolar-busemann dependency
`KState`, `stageN`, step functions, and the invariants `KState.good_stageN`, `KState.WfP`)
1. **Induction on `k`** (the KMSW construction step by step): show how `UL` and the edge set change in one step
   (S7-G2 just proved one-step `UL` facts: `Internal/Section7/CellSdpDictStep.lean`, `CellSdpDictUL.lean`), and
   prove the separation property is preserved. A path in stage `k+1` either avoids the new edge(s)/vertex or
   passes through the new active vertex/face; reduce to stage `k`.
2. **Time/exit decomposition** as in `CellSdpExitPath.lean` (`sdpExit_decomp`, `sdpExit_futureTail_upper`):
   take the stage at an intermediate time and split paths at the first future arrow.
3. DLQG1 templates (read only, do not import): `.lake/packages/DirectedDistances/.../PaperProofs/Section7/
   BoltzmannSDPUpperCutCrossing*`, `...StrictCrossing*`, `...OuterCorner*`, `...Intersection*` (triangulation
   specific; general faces here).
Before proving, sanity-check the statement on small stages (e.g. by `decide`-free reasoning or a short Python
simulation of the KMSW construction in `.lake/probes/`), in particular whether `ulVtx s 0` and `ulVtx s |UL|` are
the source/sink of the stage for the stages that matter, and whether paths in the stage quiver can leave the
boundary disc (they cannot if the stage is a planar bipolar map with UL on its outer face).

If a serious attempt stalls, stop and report the exact remaining sub-lemma(s) as Lean statements plus what you
verified; land only finished, sorry-free files.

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

