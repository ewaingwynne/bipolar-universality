# S7-L6c — finish Lemma 7.6 (hat LDP lower bound)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Read `briefs/S7-L6.md` (target statement) and
`briefs/S7-L6b.md` (route). The previous worker landed (commit 8e0651c, all green):
- `Internal/Section7/HatLdpLowerSink.lean`: `hat_ur_nil`, `hat_reach_sink` (every vertex with a present edge in
  the hat cell reaches the sink), `preach_active_head_of_UR_nil`.
- `CellLdpLowerFrom.lean`, `CellLdpLowerFromProb.lean`: `long_path_det_from`, `exists_pair_from_increment`,
  `LongFromEv n L0 N0`, `cellLdpLowerFrom` (long path from a pinned `x_{-l}`, `0 ≤ l ≤ ⌊θ√n⌋`, `n > C^dL`).
- `HatLdpLowerRestart.lean`: `lawN_restart_ge` (restart at a stopping time, via bipolar-busemann
  `Infrastructure/Walk/StrongMarkov.lean` `strongMarkov_inter`), `cellLdpLowerFrom_lawN`, `depsBelow_longFromEv`.

## Remaining (do in this order; land each finished piece in its own file `Internal/Section7/HatLdpLower*.lean`)
1. **Out-closure lift (4(a))**: a present edge of the plain stage `stageN ω N0` whose tail is a hat vertex
   `ν v̂` lies in the dictionary domain (`S1c`), hence a plain path from a hat vertex lifts (via `DictB`
   `surj`/`erec`/`νinj`, `dictPrefunctor` in `HatDict.lean`) to a hat path of the same length. Available at plane
   level in bipolar-busemann: `hatReach_outClosed` (`Internal/Section4/BR2QTransfer.lean`; hypotheses supplied
   a.s. by `hat_ctx_ae` at `n = 0`), `RestrQ.lift_path`, `RestrQ.dist_eq`, `hat_dist_half0` (`BR2QFinal.lean`),
   `halfToPlaneAt`, `hatPlaneVtx`, `hatVtxSet` vs `hatReachSet`. A stage-level statement under the a.s. good event
   is enough. This lemma is also needed by Lemma 7.8 Step 1, so state it cleanly and generally
   (e.g. `hat_lift_path`: a quiver path in `stageN ω N0` starting at `ν v̂` is the image of a path in the hat stage
   `stageN (Zhat ω) (nS ω N0)` of the same length).
2. **Plane glue**: identify the start `x^s_{-l}` (`endId ω' (Tk ω' l) false`, `ω' = shiftN s ω`, `s = η(ω,⌊r/2⌋)`)
   of the restarted cell with a hat vertex on the upper-left chain of `M̂(⌊r/2⌋)` for `l ≤` (hat UL length), and
   embed the restarted cell `stageN ω' n` into `stageN ω (s+n)` (plane `Vtx ξ` / `halfToPlaneAt`; S7-G2's
   `sdpDict_plane_eq`, `CellSdpDict*.lean`; hat UL = suffix of plain UL: `blockH_all`/`ul_stack` in bipolar-busemann
   `Lemma413Color`/`Lemma413UL`). Note `l = 0` is allowed (`x'_0` = active vertex at time s, a hat vertex since s is a
   hat time).
3. **Past event**: `P(hat UL length at τ̂_{⌊r/2⌋} ≥ c r) ≥ 1-δ` from `lemma_3_11` (sealed in bipolar-busemann) via
   the portmanteau tools in `HatFcltPort.lean`/`HatBrownian*.lean` (`hatLowerGE`, `hat_w4_*`), plus a
   `DepsBelow` lemma (the hat prefix up to `τ̂_{⌊r/2⌋}` is determined by `ω` below `η(ω,⌊r/2⌋)`).
4. **Assembly** of `lemma_7_6` (choose `C` so `θ√N ≤ c r`; `s + N < τ_r` w.h.p. from `lawN_tauS_lower`-type
   bounds; small `r` absorbed into `A` as `lemma_7_7` does with `hat_root_pair`; transfer with `hat_lawZ_le`).

Implement; do not stop after analysis. If something stalls, land finished files and report the exact remaining
Lean statements. Another worker writes `Internal/Section7/HatRevRefl*.lean` concurrently: do not touch it.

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

