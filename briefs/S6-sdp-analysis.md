# Brief S6-A — §6 SDP analysis: Prop 2.3

Goal: prove `prop_2_3_proof` in namespace `BipolarUniversality.Sec6`, files under
`BipolarUniversality/Internal/Sec6/`, with binders and conclusion **textually identical** to
`BipolarUniversality/Frozen/Anchors/prop_2_3.lean` (DRAFT_SORRY: do not import it or its provider). Paper: §6.1–6.3,
`source/paper.txt` L3537–L4200 (PDF pp. 56–66); check every formula against the PDF (signs differ from §5: here g, h
live on ℤ≥−1 and G(s) = Σ g(k)e^{isk}).

## Inputs available (all sealed or committed; reuse, do not duplicate)
- **The functional equation is sealed:** `BipolarUniversality.prop_4_3_sdp` (`Frozen/Anchors/prop_4_3_sdp.lean`,
  SEALED — you may import it). Also sealed: `prop_1_7_*`, `prop_4_2_*` re-exports, `prop_5_7_a/b`.
- **The LDP twin is done:** `Internal/Sec5/*` (2.4k lines) proves Prop 2.1 conditionally through an abstract core
  (`CoreHyp`, `prop52_core`, `lemma54_pos`, `core_analysis`, `Lemma58`, `core_expansion`) and instantiation files
  (`InstLaws`, `InstNu`, `InstEq`). Mirror its architecture: an abstract SDP core for pmfs on ℤ≥−1, then a thin
  instantiation. Reuse whatever is sign-agnostic (Prop 6.2 is "very similar" to Prop 5.2: try to derive it from
  `prop52_core` by conjugation/reflection before re-proving).
- `Infrastructure/CharFun/*`: `lemma_6_1_expansion` (Lemma 6.1), Appendix A (A.1 continuity/holomorphy, A.3
  nondegeneracy, A.6 argument ranges, A.7, A.8 the abstract logarithms L_ε, L_δ — check `LogOfDefect.lean`,
  `DefectUpperBound.lean`, `DefectFactorization.lean`), `Infrastructure/Harmonic/*` (Prop 5.7, CR gradient
  identity, FTC), `Infrastructure/Sec5Aux/*`, `Internal/Params/{Rho,Gamma}.lean`.
- Design notes: `review/plans/harmonic-design.md` (Props 6.8/6.9, Lemma 6.10 usage). Graph nodes `lem:6.*`,
  `prop:6.*`, `prop:2.3#*`, `eq:6.*` in `DEPGRAPH.md` (read-only step list with locators).

## Chain
Prop 6.2 → Lemma 6.3 (zero means) → λ = λ₊ (the content of Remark 6.4, via Lemma A.6; it must be proved even though
Remark 6.4 itself is not a graph node) → §6.2 logarithms, Lemmas 6.5, 6.6, 6.7 (the winding/branch bookkeeping, the
riskiest part) → Props 6.8, 6.9 (from Prop 5.7) → Lemma 6.10 → proof of Prop 2.3 (L4111–).

**Lemma 6.3** has a map-side input: [BGW26a, Prop 3.3] (the leftmost path from x₀ meets the east boundary
infinitely often) plus "the SDP geodesic from such x_k is contained in the one from x₀", giving X(k) < 0 infinitely
often, then the strong law of large numbers. Look for these in the bipolar-busemann dependency (sealed anchors
`BipolarBusemann/Frozen/Anchors/*`, `Internal/Section4/*`) first. If this map-side step turns out to be a large
separate job, do NOT assume it in `prop_2_3_proof`: instead land the analytic chain as a distinctly named conditional
theorem `prop_2_3_of_zero_means` whose extra hypothesis is exactly the zero-mean statement of Lemma 6.3 for the
given X, Y (E[X(1) − X(0)] = 0 and E[Y(1) − Y(0)] = 0, stated with explicit integrability), and report precisely
what the map-side step needs.

## Files and verification
New files only, under `Internal/Sec6/` (generic helpers under a new `Infrastructure/Sec6Aux/`), each ≤ 1500 lines.
Draft in `.lake/probes/s6a/`. Another worker writes `Internal/Lemma53/` and `Infrastructure/WalkTail/` concurrently —
ignore those. If the chain does not fit, land a clean building prefix and report exact Lean statements of what
remains. Report: `lake build` per module, forbidden-construct grep, `python3 -I tools/name_clash.py`,
`leanprobe axioms` for every main theorem, whitespace-normalized diff of the statement against the anchor.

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

