# S7-L8a — Lemma 7.8 Step 1: a short path from x₀ to J_r in the hat cell

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Paper: Lemma 7.8 (`source/paper.txt` L4946–5017) and
[BG25, Lemma 7.13 Step 1] (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L6048–6085).

## Target (namespace `BipolarUniversality.Section7`, files `Internal/Section7/HatSdpUpperStep1*.lean`)
```
theorem hat_sdp_step1 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ b : ℕ, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧
          ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
            XDPKind.sdp.dist x y ≤ (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)}
```
(`ulVtx`, `zHatIdx`, `hatTauR` in `HatPairDef.lean`; adjust only the presentation if needed, keep the meaning: some
left-boundary vertex of M̂(r) at or after ẑ(r) is within SDP distance A r^{2/dS} of the source.)

## Suggested proof (plane coupling, as in `lemma_7_5`/`lemma_7_7`; transfer to μ with `hat_lawZ_le`)
Under `W.lawZ`, ω = `shiftSeq ξ 0`, Ẑ = `Zhat ω`. Take `n = ⌊A' r²⌋` with `τ_r = η(ω,r) ≤ n` w.h.p.
(`lawN_tauS_tight_upper`, as in `lemma_7_5`).
1. Sealed `cor_1_13` bullet 1 (use its provider `Internal/Section7/Cor113Final.lean` / `cellSdpUpper1`): from the plain
   root `x₀` (lower boundary, has an out-edge) there is `y` on the upper boundary of `M_{0,n}` with
   `SDP_{M_{0,n}}(x₀,y) ≤ C n^{1/dS}`; take a geodesic `P`.
2. Plain exit at time `τ_r`: either `P` leaves `M_{0,τ_r}` — split at the first exit with `sdpExit_decomp`
   (`CellSdpExitPath.lean`); the exit vertex `z` is a future-arrow tail, hence on the plain upper boundary at time
   `τ_r` (`sdpExit_futureTail_upper`) — or `P` stays in `M_{0,τ_r}` and its endpoint, exposed at time `n`, is exposed
   at time `τ_r` (prove: upper-boundary membership at a later time implies it at an earlier time for old vertices; cf.
   `sdpDict_urV_stageN` and the UL tracking in `CellSdpDictStep.lean`/`CellSdpDictUL.lean`). Either way the prefix
   `x₀ → z` lies in `M_{0,τ_r}` and `z` is on the plain upper boundary at `τ_r` (where plain `UR = []`).
3. Lift the prefix to the hat stage with `hat_lift_path` (`HatLdpLowerLift.lean`; `HatRid` of the root from
   `hatRid_root`), landing in hat stage `nS ω τ_r`, which is the hat cell `stageN Ẑ k` (or relate via
   `stageEmb`; `hatTauR_eq_eta`, `jdict_eta_Zhat`, `nS_*` in `HatDict.lean`, `nS_le_of_lt_jdict` in
   `HatLdpLowerCore.lean`).
4. The lifted endpoint is a hat vertex whose image is on the plain UL at time `τ_r`: by `matchQ_all`/`T1_or_T2`
   (bipolar-busemann `BR2QDict.lean`, `Lemma413Color.lean`; see `hat_record_vertex` in `HatLdpLowerCore.lean` for
   how `UL(plain) = P ++ Zh.map ι`, `UL(hat) = Ph ++ Zh` was used), it is a hat UL vertex in the `Zh` part, at index
   `b ≥ |Ph| ≥ zHatIdx` (prove `zHatIdx ≤ |Ph|`, i.e. the first `Zh` vertex is on the quadrant map's left boundary
   `leftBdyVtx`). Length of the lifted prefix ≤ `C n^{1/dS} ≤ A r^{2/dS}`.
5. Probability: intersect the cor_1_13 event, `τ_r ≤ n`, and the a.s. contexts; small `r` absorbed into `A`.

Land finished sorry-free pieces; report exact remaining statements if blocked. Another worker (Fable) writes
`Internal/Section7/HatLdpLower*.lean` concurrently: do not touch those.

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

