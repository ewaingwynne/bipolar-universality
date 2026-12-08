# S7-L6d — finish Lemma 7.6 (continuation of S7-L6c)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Read `briefs/S7-L6.md` (target), `briefs/S7-L6b.md`
(route), `briefs/S7-L6c.md`. Landed and green: `HatLdpLowerSink.lean` (`hat_reach_sink`, `hat_ur_nil`),
`CellLdpLowerFrom*.lean` (`cellLdpLowerFrom`, `LongFromEv`), `HatLdpLowerRestart.lean` (`lawN_restart_ge`),
`HatLdpLowerLift.lean` (`hat_lift_path`, `HatRid`, `hatRid_of_preach`, `plain_edge_S1c`, under a.s. `CmpCtx ξ n`
from `cmpCtx_zero_ae`), `HatLdpLowerShift.lean` (`shift_cell_prefunctor`, `shift_cell_ldp_le`).

## Correction found by S7-L6c (use it)
The ladder index `l` of `x^s_{-l}` is a record counter, not a level (L jumps down by arbitrary amounts). The right
identification: for a strict record time `T` of `Lw1` seen from time `s` with drop `j = L(s) - L(s+T) ≤ |UL(s)|-1`,
`endId ω (s+T) false` = tail of `UL(stageN ω s)[|UL|-1-j]`. So the past event must give hat UL length `≥ c r` (in
levels) and the future event must include "the drop of `L` over `[s, s+N]` is `≤ c r - 1`".

## Remaining (in order; land each finished piece as `Internal/Section7/HatLdpLower*.lean`)
1. **Record-time → UL-position lemma** (pure KMSW): threshold version of `ul_stack`: if `L(m) > L(n+T)` on
   `[n, n+T-1]`, the UL prefix up to position `p = L(n+T) - walkMin(n)` is preserved; then `sdpDict_face_data`,
   `UL_length_eq`: the new edge `λ_{n+T}` has `fj = p` (reverse of `sdpDict_ul_record` in `CellSdpDictUL.lean`).
2. **Match at the hat time**: for `s = jdict(…)` (`s = η(ω,⌊r/2⌋)`), `T1_or_T2` and `matchQ_all` give
   `UL(stageN ω s) = P ++ Zh.map ι` and `UL(hat at nS ω s) = Ph ++ Zh`; hat UL tails are `HatRid`
   (`ul_prefix_preach` + `hatRid_of_preach` from the hat root; hat root `srcVtx = endId (Zhat ω) 0 false` because
   `hd.LL = []`); `canon_endId` gives `ν (hat tail) = endId ω (jdict j) false`.
3. **Past event**: `P(hat UL length at τ̂_{⌊r/2⌋} ≥ c r) ≥ 1-δ` (from `lemma_3_11` via `HatFcltPort`/
   `HatBrownian*`), a `DepsBelow` lemma (hat prefix up to `τ̂_{⌊r/2⌋}` determined by `ω` below `η(ω,⌊r/2⌋)`), and
   `s = η(ω,⌊r/2⌋)` is a coordinate stopping time (cf. `Internal/Sec7Base/Stopping.lean`).
4. **Extended future event**: `LongFromEv` ∩ {L-drop over `[0,N]` ≤ c r − 1} ∩ {R does not drop by `⌈r/2⌉` in `N`
   steps} (so `s + N < τ_r`); its probability ≥ 1-δ for `N = ⌊r²/C⌋`, C large (Kolmogorov/maximal bounds already
   in `Infrastructure/WalkTail`, `Walk7`).
5. **Core chain**: `hat_lift_path` ∘ `shift_cell_ldp_le`, then `stageEmb_ldp_le` into hat stage `k` (`k+1 = τ̂_r`;
   needs `nS ω (s+N) ≤ k`), then `hat_reach_sink` from the path end (it carries a present edge), and root → start
   along the hat UL chain. Path-length bound `≥ C⁻¹ N^{1/dL}`.
6. **Assembly** of `lemma_7_6` (exact statement in `briefs/S7-L6.md`, same style as `lemma_7_5`/`lemma_7_7`):
   choose C, absorb small r into A (`hat_root_pair`), transfer with `hat_lawZ_le`.

Implement; do not stop after analysis. Land finished files and report exact remaining statements if you stall.
Another worker writes `Internal/Section7/HatRevRefl*.lean` concurrently: do not touch it.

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

