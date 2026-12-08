# S7-L6f — Lemma 7.6: probability layer and assembly (Fable packet)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Target statement: `briefs/S7-L6.md`. Route history:
`briefs/S7-L6b.md`, `S7-L6c.md`, `S7-L6d.md`, `S7-L6e.md` (three Sonnet workers landed pieces but stalled on the
probability layer). Paper: Lemma 7.6 (`source/paper.txt` L4918–4935) = [BG25, Lemma 7.11] with an RN modification.

## Landed (green, committed)
- Deterministic core `hat_ldp_lower_det` (`Internal/Section7/HatLdpLowerCore.lean`): under `CmpCtx ξ 0`, `1 ≤ r`,
  a restart time `s` in an `S₁`-block `k0` (`NRk ω k0 ≤ s < NLk ω k0`; bipolar-busemann
  `Internal/Section4/Lemma413Times.lean`), a strict record time `0 < T ≤ N` of `Lw1 ω` from `s`, the condition
  **`hZh : Lw1 ω (NRk ω k0) ≤ Lw1 ω (s+T)`** (record vertex lies in the current block's part `Zh` of the plain UL),
  a path of length `≥ m₀` in `stageN (shiftN s ω) N` from `endId (shiftN s ω) T false`, `s + N < eta ω r`,
  `hatTauR r (Zhat ω) = k+1` ⟹ `m₀ ≤ LDP` between the hat root and sink of `stageN (Zhat ω) k`.
- `cellLdpLowerFrom`, `LongFromEv` (`CellLdpLowerFrom*.lean`): long path from `x_{-l} = endId ω' (Tk ω' l) false`,
  `l ≤ ⌊θ√n⌋`; `lawN_restart_ge` (`HatLdpLowerRestart.lean`, strong Markov restart); `ul_record_endId`
  (`HatLdpLowerRecord.lean`); `Lw1_shiftN`; `hat_lawZ_le` (`HatTransfer.lean`, μ = law of `Zhat` under `W.lawZ`);
  `lemma_3_11` (sealed, bipolar-busemann) with portmanteau tools `HatFcltPort.lean`, `HatBrownian*.lean`;
  `lemma_7_5`, `lemma_7_7` (templates for assembly, small r via `hat_root_pair`).

## The open design question (decide, then implement)
The probability layer must supply, with probability ≥ 1−ε uniformly in r: a restart time `s` (stopping time, in some
block `k0`), with `s + N < η(ω,r)`, and a future long-path event whose start `Tk (shiftN s ω) l` is a strict record of
L from `s` (prove) with **drop `L(s) − L(s+T) ≤ L(s) − L(NRk ω k0)`** (the `hZh` condition). So one needs the rise of L
over the current block at time `s`, `L(s) − L(NRk ω k0)`, to be ≥ c·r w.h.p. (or another choice of `s` making `hZh`
automatic or easy), while the future drop over `N = ⌊r²/C⌋` steps is ≤ c·r w.h.p. Options to evaluate:
(a) `s = η(ω, ⌊r/2⌋)` and bound `L(s) − L(NRk k0)` from below via the hat walk (relate it to `Ẑ` at `nS ω s` and use
`lemma_3_11` / Brownian cone estimates) or via an invariance principle for the plain walk if one exists in the
dependencies; (b) a different stopping time `s` (e.g. defined from the hat walk so that the current block's rise is
large by construction); (c) revert to the paper's RN/h-transform route for this piece only if (a)/(b) fail.
Write down the chosen argument in the file's module docstring before coding.

## Deliverables
Files `Internal/Section7/HatLdpLowerProb*.lean` (≤ 1500 lines each) and `HatLdpLower.lean` with `lemma_7_6` exactly
as in `briefs/S7-L6.md` (same style as `lemma_7_5`). Land every finished sorry-free piece; if blocked, report the
exact remaining Lean statements. Another worker writes `Internal/Section7/HatSdpUpper*.lean` concurrently: do not
touch it.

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

