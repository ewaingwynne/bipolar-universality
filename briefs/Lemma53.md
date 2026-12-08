# Brief L53 — Lemma 5.3 (|ε(t)| ≤ C√|t|), map side

Goal: prove, in namespace `BipolarUniversality.Lemma53`, files under `BipolarUniversality/Internal/Lemma53/`:

```lean
theorem lemma_5_3_bound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|
```

This exact conclusion is the hypothesis `h53` of the already-proved
`BipolarUniversality.Sec5.prop_2_1_of_funceq_lemma53` (`Internal/Sec5/Prop21.lean`); the binders are those of the
frozen `prop_2_1` (copy them textually; do not import `Frozen/Anchors/prop_2_1.lean`, it is DRAFT_SORRY). It is
an internal lemma (the paper's Lemma 5.3 is a graph node `lem:5.3`, not a frozen anchor), but it must be proved
for the real objects with no extra hypotheses.

Paper: Lemma 5.3 and its proof, `source/paper.txt` L2650–L2864 (PDF pp. 43–45, Figure 7; check against the PDF).
Graph nodes `lem:5.3#*` in `DEPGRAPH.md` give the step list (read-only).

## Route (paper)
0. **Reduction** (Lemma A.2): it suffices that P(X(1) ≤ −n) ≤ C′n^{−1/2}. Lemma A.2 is
   `Infrastructure/CharFun/TailBound.lean` (`lawChar_sub_one_le`, α = 1/2). The identification
   `charFunG W .ldp X = lawChar qG` with qG the law of −(X(1) − X(0)) and X(0) = 0 a.e., and the reduction from an
   arbitrary measurable version X to the canonical `busLim`, already exist: `Internal/Sec5/InstLaws.lean` and
   `Internal/FuncEq/Prop46.lean` (`ae_X_eq`). Reuse them.
1. **Step 1:** |X(1)| ≤ #E₀,₁ (edges of the region between the root edge and the leftmost directed paths β₀ᵛ, β₁ᵛ
   from x₀, x₁ up to their coalescence; coalescence = [BGW26a, Lemma 2.15]; geodesic coalescence = [BGW26a,
   Lemma 4.4]). Planarity: prefer reachability / the reach-closed comparison lemmas already used in
   `Internal/FuncEq/{ReachClosed,Locality}.lean` over Jordan-curve arguments.
2. **Step 2:** #E₀,₁ ≤ τ′₋ + UR₋ via orientation reversal (the mirror map; KMSW encoding of the mirrored map
   with ν′(i, −j) = ν(j, −i), backward ladder time τ′₋, Lemma 2.7(1) boundary-length formula). bipolar-busemann
   has a mirror library: `.lake/packages/bipolarbusemann/BipolarBusemann/Internal/Mirror/*` — read it first and
   reuse it. You are free to find a simpler equivalent route to a bound N ≤ (ladder time) + (max of a centered
   walk up to it) directly on the original walk (e.g. via the time-reversed encoding / `Internal/Infinite`), as
   long as it is proved.
3. **Step 2b:** P(τ ≥ n) ≤ C n^{−1/2} for the first strict ladder time of a centered finite-variance walk
   ([Fel71]; check busemann `Internal/Walk/Renewal.lean`, `Internal/Section4/Lemma43Ladder.lean`,
   `Internal/Sec7Base/` of this project, and DLQG1's allowed modules for an existing bound), plus Doob's maximal
   inequality (Mathlib `MeasureTheory.maximal_ineq` / submartingale tools) for P(max_{k≤n/2}|R̂(k)| ≥ n/2) ≤ C/n.

Before writing much code, spend a short phase locating which of these ingredients exist (busemann, DLQG1 allowed
modules, Mathlib) and decide the cheapest route; state it at the top of your report.

## Files and verification
New files only under `BipolarUniversality/Internal/Lemma53/` (generic probability lemmas may go under a new
`BipolarUniversality/Infrastructure/WalkTail/`), each ≤ 1500 lines. Draft in `.lake/probes/l53/`. Another worker
writes `Internal/FuncEq/` concurrently — do not edit FuncEq files (importing the committed ones is fine).
If the chain does not fit, land a clean building prefix (e.g. Step 0 reduction + Step 2b tail bounds) and report
exact Lean statements of what remains. Report: `lake build` per module, the forbidden-construct grep,
`python3 -I tools/name_clash.py`, `leanprobe axioms` for every main theorem, the textual diff of the binders.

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

