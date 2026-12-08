# S7-L6e — Lemma 7.6: the deterministic core (one theorem)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Background: `briefs/S7-L6.md` (target),
`briefs/S7-L6b.md` (route), `briefs/S7-L6d.md` (items 2 and 5 are this packet). This packet is ONE deterministic
theorem of an estimated 400–800 lines. You have ample budget: keep going until it builds. Previous workers stopped
early after landing a single lemma; please do not — read the cited code, then write and iterate with
`lake env lean` until done.

## Goal: `hat_ldp_lower_det` (file(s) `Internal/Section7/HatLdpLowerCore*.lean`)
Deterministic statement, for a plain step sequence `ω` (two-sided `ξ`, `ω = shiftSeq ξ 0`) satisfying the a.s.
hypotheses you need (`hL`, `hR`, `CmpCtx ξ 0`, …; state them as hypotheses, they are supplied a.s. later):
let `s = η(ω, r₁)` (plain hitting time of R at level `-r₁`, a hat time: `jdict`, `jdict_eta_Zhat` in `HatDict.lean`),
`ω' = shiftN s ω`, and suppose
- (hat UL long) the hat state at hat time `nS ω s` (= `stageN (Zhat ω) (τ̂_{r₁}-ish)`) has `UL.length ≥ h`;
- (future long path) there are a record time `T` of `Lw1` seen from `s` (strict record) with drop
  `L(s) - L(s+T) ≤ h - 1`, `T ≤ N`, and a path in `stageN ω' N` from `endId ω' (Tk ω' l) false` (= the
  record-time vertex; relate `Tk`/records to `ul_record_endId`) of length `≥ m₀`;
- (inside) `s + N < η(ω, r)` (so the restarted cell lies inside the hat cell `M̂(r)`), and `hatTauR r (Zhat ω) = k+1`.
Conclude: for `x y : StageVtx (stageN (Zhat ω) k)` with `x.1 = endId (Zhat ω) 0 false`, `y.1 = endId (Zhat ω) k true`,
`(m₀ : WithBot ℕ∞) ≤ XDPKind.ldp.dist x y`. Adjust hypotheses to whatever is natural and TRUE (match `LongFromEv`
in `CellLdpLowerFromProb.lean` so the probability layer can supply them), but no hypothesis may encode the
conclusion.

## Ingredients (all exist)
- `ul_record_endId` (`HatLdpLowerRecord.lean`): record-time vertex = tail of `UL(stageN ω s)[p]`.
- Match at the hat time (bipolar-busemann `Internal/Section4/Lemma413Color.lean` `T1_or_T2`, `BR2QDict.lean`
  `matchQ_all`, `BR2QCanon.lean` `canon_endId`): `UL(stageN ω s) = P ++ Zh.map ι`, hat `UL = Ph ++ Zh`; the
  `Zh`-part tails are hat vertices with `HatRid` (`HatLdpLowerLift.lean`: `hatRid_of_preach`, `hatRid_root`;
  `CellReach.lean` `ul_prefix_preach`), and `ν (hat tail) = endId ω (jdict j) false`. Hat root
  `endId (Zhat ω) 0 false` (`hd.LL = []`). Check that the drop bound puts position `p` inside the `Zh` part.
- `shift_cell_prefunctor`/`shift_cell_ldp_le` (`HatLdpLowerShift.lean`): restarted cell ↪ `stageN ω (s+N)`.
- `hat_lift_path` (`HatLdpLowerLift.lean`): plain path from a `HatRid` hat vertex lifts to an equal-length hat path.
- `stageEmb_ldp_le` (`CellEmbed.lean`): hat stage `nS ω (s+N)` ↪ hat stage `k` (need `nS ω (s+N) ≤ k`, from
  `s+N < η(ω,r)`, `hatTauR_eq_eta`, `eta_le_of_hatTauR_le`, `nS_ge_of_ph` in `HatDict.lean`).
- `hat_reach_sink` (`HatLdpLowerSink.lean`): path end (carries a present edge) reaches the sink; and the hat root
  reaches the start vertex along the hat UL chain (`ul_prefix_preach`). Concatenate: root → start → long path →
  sink, length ≥ m₀.

Land the finished theorem (and helpers) sorry-free; if one sub-step is genuinely blocked, land everything else and
state the blocked sub-lemma exactly in Lean. Another worker writes `Internal/Section7/HatRevRefl*.lean`
concurrently: do not touch it.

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

