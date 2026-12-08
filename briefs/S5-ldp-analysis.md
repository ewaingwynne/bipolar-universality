# Brief S5-A — §5 LDP analysis: Prop 2.1 conditional on the functional equation and Lemma 5.3

Goal: prove the full analytic part of §5 (paper.txt L2380–L3353, PDF pp. 38–53): Prop 5.2, Lemma 5.4,
Props 5.5, 5.6, Lemma 5.8 and the proof of Prop 2.1, **as a conditional theorem** with a distinct name:

```lean
theorem prop_2_1_of_funceq_lemma53 <binders of BipolarUniversality.prop_2_1, verbatim>
    (hFE : <the conclusion of BipolarUniversality.prop_4_3_ldp for the same W X Y, verbatim>)
    (h53 : ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|) :
    <the conclusion of BipolarUniversality.prop_2_1, verbatim>
```

Copy the binders and conclusions **textually** from `BipolarUniversality/Frozen/Anchors/prop_2_1.lean` and
`prop_4_3_ldp.lean` (do NOT import those anchor files: both are DRAFT_SORRY). First check against the PDF that
`1 - charFunG W .ldp X t` really is the paper's ε(t) (5.2) (sign of the exponent, g = law of X(1) − X(0)); if
not, state `h53` as the literal Lemma 5.3 bound |ε(t)| ≤ C√|t| for the object that is ε and say so. If you
find that the paper's proof of Prop 2.1 needs anything beyond (5.4) = hFE, Lemma 5.3, Lemma A.3 / (5.3), the
sealed Props 1.5/1.7/4.2 re-exports and the existing infrastructure, stop and report it — do not add it as a
hypothesis. Later the orchestrator seals Prop 2.1 by `exact prop_2_1_of_funceq_lemma53 … (prop_4_3_ldp …) (lemma_5_3 …)`.

Strongly preferred structure: an **abstract core** stated for arbitrary pmfs g, h on ℤ≤−1 and ν on ℤ×ℤ
satisfying the hypotheses of Weights that matter (mean zero, variances σL², σR², correlation ρ ∈ (−1, 0),
finite exponential/(2+η) moments as in (1.3)–(1.5)), the identity (5.4) on (−r, r), ε, δ ≠ 0 on
(−r, r)∖{0}, and |ε(t)| ≤ C√|t|; concluding (5.39)/(5.40) for ε(iy), δ(iy) with θ₊/π = 1 − γ²/4. Then a thin
file instantiating it for `charFunG`/`charFunH`/`laplacePsi`/`laplacePhi`.

Existing infrastructure you must reuse (read before writing anything):
- `Infrastructure/CharFun/*`: `lawChar`, `lawDefect`, `lemma_5_1_expansion` (Lemma 5.1, abstract), Appendix A
  (Lemma A.2 tail ⇒ √ bound is `TailBound.lean`; Lemma A.3 nondegeneracy), Taylor, real-axis bounds,
  `LogOfDefect` (the Log branch of §5).
- `Infrastructure/Harmonic/Prop57.lean`: `prop57_extension`, `prop57_gradient` (= sealed Prop 5.7 a/b), plus
  `Gradient.lean` (Cauchy–Riemann |∇U| = |∇V|) and `FTC.lean` (integration of the gradient along iℝ) — the
  inputs of Props 5.5/5.6 and Lemma 5.8.
- `Internal/Params/{Rho,Gamma}.lean`: ρ, γ, `gamma_spec`, `gamma_unique` (θ± = ±arccos ρ, ρ = −cos(γ²π/4)).
- Design doc: `review/plans/harmonic-design.md` (packet list; the §5 application part).
- Frozen defs: `Frozen/Defs/{charFunG,charFunH,laplacePsi,laplacePhi,dL,gammaOf}.lean`; dependency graph nodes
  `prop:5.2*`, `lem:5.4*`, `prop:5.5*`, `prop:5.6*`, `lem:5.8*`, `prop:2.1#*`, `eq:5.*` in `DEPGRAPH.md` (read-only;
  they give the step list with paper locators).

Files: new files under `BipolarUniversality/Internal/Sec5/` only (namespace `BipolarUniversality.Sec5`), each
≤ 1500 lines; split by result (e.g. `Prop52.lean`, `Lemma54.lean`, `T1T2.lean`, `Prop55.lean`, `Prop56.lean`,
`Lemma58.lean`, `Core.lean`, `Prop21.lean`). Generic lemmas you need that are not §5-specific may go in a new
`BipolarUniversality/Infrastructure/Sec5Aux/` file — report each one. Draft in `.lake/probes/s5a/`.

If the whole chain does not fit, land a clean prefix (each landed file sorry-free and building: e.g. Prop 5.2
and Lemma 5.4 first) and report exactly what remains, with the exact Lean statements of the remaining steps.

Verification to report: `lake build BipolarUniversality.Internal.Sec5.<M>` for every new module; the
forbidden-construct grep; `python3 -I tools/name_clash.py`; `python3 -I tools/leanprobe.py axioms <Module> <Decl>`
for every main theorem; a whitespace-normalized textual diff of your binders/conclusions against the anchor
texts.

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

