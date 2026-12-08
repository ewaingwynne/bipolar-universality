# Brief S6-B — Lemma 6.3 (zero means) and Prop 2.3

Goal: prove `prop_2_3_proof` (namespace `BipolarUniversality.Sec6`, new files under `Internal/Sec6/`), with binders
and conclusion textually identical to `Frozen/Anchors/prop_2_3.lean` (DRAFT_SORRY: do not import it), by applying
the committed conditional theorem

```lean
-- Internal/Sec6/Prop23.lean
theorem prop_2_3_of_zero_means <binders of prop_2_3>
    (hXint : Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hXmean : ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hYint : Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hYmean : ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) : <conclusion of prop_2_3>
```

So the job is Lemma 6.3 for the SDP Busemann functions X, Y (paper L3622–L3672, PDF p. 57; check against the PDF):
1. **Map side:** a.s. X(k) < 0 for infinitely many k (same for Y). Paper: [BGW26a, Prop 3.3] — the leftmost
   directed path from x₀ in M₀,∞ meets the east boundary (rightmost path from x₁) infinitely often; at such a common
   vertex x_k the SDP geodesic from x_k is contained in that from x₀, so X(k) < 0. In Lean, busemann's sealed
   `prop_3_3` is stated for quadrant laws (`CutVertex`); the closest internals are
   `.lake/packages/bipolarbusemann/BipolarBusemann/Internal/Section4/QBusCut.lean` (`QbGood`, `qbCutVtx_cutVertex`)
   and the Busemann-limit files in `Internal/Section4/`. Look for how busemann itself transfers cut vertices to the
   half-plane map M₀,∞ (it uses them for the existence of Busemann functions). Any equivalent route is fine (e.g. an
   SDP-specific bound X(k) ≤ X(k′) at cut times). The analogous statement for Y is along `yVtx`.
2. **E[D] ≤ 0, finite:** D = X(1) − X(0) ≥ −1 (g lives on ℤ≥−1), increments i.i.d. (busemann `thm_1_7_i` and the
   `prop_1_8_*` analogues for Y); if E[D] ∈ (0, ∞] the strong law (Mathlib `ProbabilityTheory.strong_law_ae`, plus a
   truncation for the infinite-mean case) gives X(k) → ∞, contradicting step 1. Hence D is integrable with E[D] ≤ 0.
3. **a = b = 0:** the paper's argument via (6.5): G(t) = 1 + iat + o(t) etc. contradicts the non-real limit λ unless
   a = b = 0. The committed `sdp_ratio` (`Internal/Sec6/Ratio.lean`) gives (6.5) for general pmfs; also see
   `Infrastructure/Sec6Aux/Moments.lean` and `Internal/Sec6/InstLaws.lean` for the identifications. Note the ordering:
   step 3 uses (6.5), which needs only the functional equation (sealed `prop_4_3_sdp`) and Lemma 6.1, not Lemma 6.3.

Reduce arbitrary measurable versions X, Y to the canonical `busLim`/`busLimY` as `Internal/FuncEq/Prop46.lean`
(`ae_X_eq`, `ae_Y_eq`) does — but note those are for a general `xdp`; check they apply to SDP.

If step 1 turns out to be a large job, land steps 2–3 as a conditional `zero_means_of_infinitely_neg` with the exact
"infinitely often negative" hypotheses, and report precisely what step 1 needs.

Files: new files only under `Internal/Sec6/` (do not edit committed ones), each ≤ 1500 lines; drafts in
`.lake/probes/s6b/`. Another worker (Fable) writes `Internal/Lemma53/` and possibly `Infrastructure/MapAux/`
concurrently — do not touch those. Report: `lake build` per module, forbidden-construct grep over all your files,
`python3 -I tools/name_clash.py`, `leanprobe axioms` for every main theorem, the whitespace-normalized diff of
`prop_2_3_proof` against the anchor.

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

