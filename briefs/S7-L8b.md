# S7-L8b — Lemma 7.8 Step 2 and assembly (conditional on Step 1), plus the renewal inequality

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Paper: Lemma 7.8 (`source/paper.txt` L4946–5017).
Step 1 (`hat_sdp_step1`, statement in `briefs/S7-L8a.md`) is being proved concurrently by another worker in
`Internal/Section7/HatSdpUpperStep1*.lean` — do not touch those; take Step 1 as an explicit hypothesis.

## Targets (namespace `BipolarUniversality.Section7`, files `Internal/Section7/HatSdpUpper*.lean`, NOT `...Step1*`)
1. **Renewal inequality**: for `p < ℓ` (naturals), `W.U ℓ ≤ W.U p + W.U (ℓ - p - 1)` (in `ℝ≥0∞`, casts to `ℝ≥0`),
   i.e. the expected number of ladder heights in `[ℓ-p, ℓ]` is at most `U(p)`. Use bipolar-busemann
   `Infrastructure/Walk/Fluct/Renewal.lean` (`renewalMass`, `renewalData_ladder` (renewal equation
   `u(n) = Σ_{j=1}^n f(j) u(n−j)`), `renewalU_eq_sum`, `renewalU_eq_renewalPartial`) and how `Weights.U` is tied to it
   (`Frozen/Infinite/Weights_U.lean`; search for the bridge lemma). Proof idea: for `n ≥ a`,
   `u(n) = Σ_{m=a}^{n} g_a(m) u(n−m)` with `g_a(m)` = probability that the first renewal `≥ a` is at `m`,
   `Σ g_a ≤ 1`; sum over `n ∈ [a, a+p]`. Any correct proof is fine.
2. **`lemma_7_8_of_step1`**: assuming `hstep1` = the exact statement of `hat_sdp_step1` (as a `∀ ε > 0, ∃ A > 1, …`
   hypothesis over the given `W`, `μ`), prove the Lemma 7.8 statement:
   ```
   ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
     1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
       ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
         XDPKind.sdp.dist x y ≤ (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)}
   ```
   (for `W μ (hμ : IsQuadrantLaw W 0 μ) ε (hε : 0 < ε)`; see design `review/plans/section7-design.md` §1.4).

## Proof plan for 2 (avoids an explicit coupling)
- Law of the marked hat pair: `lemma_7_4_law` (`HatPairLaw.lean`): `μ {HatPairIs r ζ p} = uTiltedLaw W r {p}` and
  a.s. totality. `HatPairIs r ζ ⟨n, ℓ, c, j⟩`: hat stage `s = stageN ζ k` represents `c` and `|UL| − zHatIdx = j`.
- For a class `c` define (via any good representing state; well defined by `ulDist_eq_of_KReps` and
  `UL_length_eq_of_KReps`, `HatRevReflInvariance.lean`) `pmax c` = the largest UL index `b ≤ ℓ` with
  `SDP(ulVtx 0, ulVtx b) ≤ N`, and `qmin c` = the smallest `a` with `SDP(ulVtx a, ulVtx ℓ) ≤ N` (or work with the
  predicates directly). Step 1 says `uTiltedLaw {(c,j) : pmax c ≥ ℓ − j} ≥ 1 − ε`.
- Symmetry (`HatRevReflMass.lean`, `HatRevReflTransfer.lean`): `revReflMarked` (class ↦ `revReflClass`, mark
  `j ↦ ℓ − j`) changes `uTiltedMass` only through `uJump W j ↦ uJump W (ℓ − j)`, and `revRefl_ul_dist` gives
  `pmax (revReflClass c) ≥ t ↔ qmin c ≤ ℓ − t`. Hence `Σ_c weight(c)·Σ_j uJump(j)·1{qmin c > j}` ≤ ε·(total), i.e.
  "E1′ fails" has mass ≤ ε under the law where the mark is `j` with weight `uJump(j)` from the source.
- Per class (`ℓ` fixed, `p = pmax c`, `q = qmin c`): if `q > p` then
  `Σ_{j : ℓ−j > p} uJump(j) + Σ_{j < q} uJump(j) = U(ℓ−p−1) + U(q−1) ≥ U(ℓ−p−1) + U(p) ≥ U(ℓ)` (target 1), so
  `1{q > p}·U(ℓ) ≤ (failure mass of E1 at c) + (failure mass of E1′ at c)`. Summing over classes:
  `uTiltedLaw-marginal {c : qmin c > pmax c} ≤ 2ε` (normalisation `uTiltedTotal W r = 1` is available from S7-B).
- If `qmin c ≤ pmax c`: `planarSep_dist_le` (`PlanarSeparation.lean`, `a = qmin ≤ b = pmax`) gives
  `SDP(source, sink) ≤ 2N` on the hat stage (`ulVtx s 0` = source `endId ζ 0 false`, `ulVtx s |UL|` = sink
  `endId ζ k true`: prove these for hat stages, cf. `hat_ur_nil`, `srcVtx_eq_root` in `HatLdpLowerQuad.lean`).
- Transfer back to μ by the atom decomposition. Use `ε/2` in Step 1 and `2A` at the end.

Land finished sorry-free pieces; report exact remaining statements if blocked.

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

