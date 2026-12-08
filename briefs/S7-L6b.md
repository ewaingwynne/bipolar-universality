# S7-L6b — Lemma 7.6 (hat LDP lower bound) via the plane coupling and a stopping-time restart

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Read `briefs/S7-L6.md` (target statement, available
files). A first worker found that the naive coupling route fails: `cellLdpLower`'s long path starts at a left-boundary
vertex `x_{-l}` (`l ≥ 1`) of the plain cell, which is not reachable from `x_0`. **This brief gives a corrected route
that avoids the paper's Radon–Nikodym / h-transform step. Implement it; do not stop at analysis.** Land every
finished, sorry-free sub-lemma file even if the whole lemma is not done, and report the exact remaining statements.

## Route (plane coupling; Ẑ = `Zhat (shiftSeq ξ 0)` under `W.lawZ` has law μ, `hat_lawZ_le`)
Let `s := τ_{⌊r/2⌋}` = the plain hitting time of level `-⌊r/2⌋` by R (= `Ŝ_{τ̂_{⌊r/2⌋}}` by `jdict_eta_Zhat`, so at
time `s` the active vertex and the hat cell `M̂(⌊r/2⌋)`'s upper-left chain are hat vertices). Let `N := ⌊r²/C⌋`.
1. **Past event** (Brownian, from `lemma_3_11` / `HatFcltPort.lean` / `HatBrownian*.lean`): w.p. ≥ 1-δ, the
   hat cell `M̂(⌊r/2⌋)` has upper-left boundary length `≥ c r` (this is `L̂(τ̂_{⌊r/2⌋}) ≥ c r`; relate it to
   `(stageN Ẑ k').UL.length` via the KMSW invariants), and those UL vertices are, in the plain map, the boundary
   vertices `x^s_{-l}`, `0 ≤ l ≤ c r`, of `M_{s,∞}` (dictionary: compare `lower_dict`, `CellSdpDict*.lean`
   (S7-G2's UL tracking), `HatDict.lean`). Each is reached from `x_0` inside the hat cell along the UL chain.
2. **Future event**: apply `cellLdpLower` (and the R-tail/maximal bounds already used in Cor 1.12) to the shifted
   sequence `shiftSeq ξ s`: w.p. ≥ 1-δ, there is `1 ≤ l < K` with `K ≤ c r` (choose C large so the cell's left
   boundary length at time N is ≤ c r w.h.p.) and a directed path in `M_{s,s+N}` from `x^s_{-l}` to the upper
   boundary of that cell of length ≥ c' N^{1/dL} ≍ r^{2/dL}; and `R` does not drop by another `⌈r/2⌉` within
   `N` steps, so `s + N < τ_r`.
3. **Restart (strong Markov for the i.i.d. two-sided walk at a stopping time)**: P(past ∩ future∘shift_s) ≥
   P(past)·P(future) — prove `W.lawZ (A ∩ {s = m} ∩ shift_m⁻¹ B) = W.lawZ (A ∩ {s = m}) * W.lawZ B` for
   `A ∩ {s = m}` measurable w.r.t. coordinates `≤ m` (use the product structure of `W.lawZ`, the `iIndepFun`
   pattern in `BusemannSup.lean`/`CellLdpLowerTail.lean`, `lawZ_map_shiftZ`/`ae_shiftZ` in
   `CellLdpUpperShift.lean`, and `IsCoordStoppingTime` in `Internal/Sec7Base/Stopping.lean`), then sum over `m`.
   Keep it generic (an `Infrastructure/Walk7/` file is fine).
4. **Deterministic core**: on past ∩ future: `x_0 → x^s_{-l}` (UL chain of the hat cell) `→` long path `→` upper
   boundary of `M_{s,s+N}` `→` the sink `x_r`, all inside `M̂(r)`. Needed facts:
   (a) a plain path starting at a hat vertex stays in the hat map and lifts to a hat path of the same length
   (out-closure of the hat map; see bipolar-busemann `Internal/Section4/BR2QEmb.lean`, `BR2QRestr.lean`,
   `BR2QDict.lean`, `CommonCut*.lean`, and `DictB`/`canonQ_all`; `dictPrefunctor` in `HatDict.lean` is the
   other direction);
   (b) the long path lies in `M_{0,τ_r}`, hence in `M̂(r)` (`hat_cell_ldp_det`-style inclusion);
   (c) every vertex of the hat cell `stageN Ẑ k` (`k+1 = τ̂_r`) reaches the sink `endId Ẑ k true` (the hat cell is
   a bipolar map; prove via the KMSW invariants, cf. `LowReach`/`UpReach`, `lr_head_reachable_root`).
   Then `LDP(x_0, x_r) ≥ length`.
5. **Assembly** of `lemma_7_6` (exact target in `briefs/S7-L6.md`), absorbing small r into A as `lemma_7_7` does.

Order of work: 4(c), 4(a), 3, then 1–2, then 5. Files: `Internal/Section7/HatLdpLower*.lean`, generic pieces in
`Infrastructure/Walk7/`. If you find a step of this route false, say exactly which and why, with a concrete
counter-configuration, and propose the minimal repair.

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

