# Design spike D-B: harmonic-analysis toolkit for Prop 5.7 (and Props 5.5/5.6, 6.8/6.9, Lemmas 5.8/6.10)

Status: DRAFT written incrementally (2026-12-07). Mathlib pin `9d581dff`. All Lean snippets below were elaborated by
`lake env lean -DautoImplicit=false` in `.lake/probes/harmonic/` (probes deleted at the end). Statements carry `sorry`
only where marked; every lemma marked **[proved in probe]** was proved completely in a probe and compiles with no
`sorry`.

## 0. Summary

* Route chosen: **B** (reflection + disc Poisson + removable singularity), with a half-plane Poisson/Cauchy-transform
  piece only for the gradient bound. The whole of Prop 5.7 (a) and (b) was **proved end to end in a probe**
  (about 1580 lines, 0 sorry, axioms `[propext, Classical.choice, Quot.sound]`, compiles in a few seconds);
  Appendix A is the verified code, so the implementation packets are "clean up and split", not "discover".
* Mathlib has no half-plane Poisson integral, no Schwarz reflection, no harmonic maximum principle and no Laurent
  expansion. Route B needs none of the last three as library items; all were replaced by short proofs
  (mean-value maximum principle, oddness via the maximum principle, `Phi = u_x - i u_y` and a residue killed by FTC).
* Carrier: `S : ℂ → ℝ`, `HarmonicOnNhd`, gradient norm `‖gradient S z‖ = ‖fderiv ℝ S z‖`.
* (a) is stated without "after shrinking" (stronger than the paper, so AUTO-eligible as a strengthening that implies
  the literal text); (b) keeps the genuine `∃ r₁`.
* Packets: H1-H7, about 3300 lines total of final code (see section 5); no Fable needed (all pieces already proved).

## 1. Exact statements of Prop 5.7 (two anchors)

### 1.1 Source text (paper.txt:L3004-L3028, PDF p. 48 checked)

> Fix `r0 > 0`. `D⁺ = {z in closed H : 0 < |z| < r0}`, `D° = {z in H : 0 < |z| < r0}` (open). `S` real-valued on `D⁺ ∪ {0}`.
> (i) `S` harmonic on `D°` and continuous on `D⁺` (footnote 20: no continuity at 0 assumed, since `0 ∉ D⁺`).
> (ii) `t ↦ S(t)` continuous and bounded on `(-r0, r0)`.   (iii) `S(z) = o(|z|⁻¹)` as `z ∈ D⁺ → 0`.
> Then, after possibly shrinking `r0`, `S` extends continuously to `D⁺ ∪ {0}`. If in addition (iv) there is `ξ ∈ (0,1)` with
> `|S(t)| ≤ C|t|^ξ` for `t ∈ (-r0, r0)`, then after possibly shrinking `r0` there is `C > 0` with `|∇S(iy)| ≤ C y^{ξ-1}`
> for `0 < y < r0`. (5.26)

### 1.2 Meaning of the objects

* `D⁺` is the punctured closed half-disc (includes the real segment, excludes 0); `D°` its open interior. Footnote 20
  says no continuity at 0 is assumed, hence the "extension to 0" conclusion is a genuine statement.
* `∇` is the Euclidean gradient of the real function, so `|∇S| = ‖fderiv ℝ S‖` (operator norm, equal to the gradient norm
  in the Euclidean structure of `ℂ`).
* Carrier `S : ℂ → ℝ` (not a function on a subtype): hypotheses restrict to the relevant set via `ContinuousOn`,
  `HarmonicOnNhd` (harmonic in a neighbourhood of every point of the open set), so there is no junk-value hazard
  because every conclusion is about points where the hypotheses give control.
* "Shrinking `r₀`": in (a) the conclusion `ContinuousOn S (insert 0 D⁺_{r₀})` holds on the full original `r₀`, which
  implies the paper's. For (b) the gradient bound is only claimed for `y < r₁`, so `∃ r₁ ≤ r₀`.
* Hypothesis (iii) is the correct one: `Im(-1/z)` is harmonic on `H`, vanishes on `ℝ\{0}`, bounded boundary data, and
  `S(ir)|ir| = 1`, so `S = O(1/|z|)` is not enough (verified in `tools/ref/harmonic_check.py`).

### 1.3 Lean statements (elaborated, proved in the probe)

```lean
def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}   -- D⁺
def halfDiskOpen (r₀ : ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}          -- D°

/-- Prop 5.7(a). -/
theorem prop_5_7_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀))

/-- Prop 5.7(b). -/
theorem prop_5_7_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1)
```

Open (`open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric`). Axioms of both:
`[propext, Classical.choice, Quot.sound]`. The anchors may be frozen as two files; both proofs are in Appendix A.
Audit notes: (h1h) is `HarmonicOnNhd`, which is strictly the right notion on an open set; (h1c) separately
asks continuity up to the real segment; no hypothesis was added to make a proof work (everything is the paper's (i)-(iv)).
A small honesty point: (b) as stated returns `r₁ ≤ r₀` and in fact proof gives `r₁ = min r₂ 1`-type shrinking;
it does not assume (a)'s conclusion.

## 2. Route comparison

### Route A (paper): half-plane Poisson, reflection, Laurent expansion
Steps: (1) Poisson extension of boundary data on the half-plane; (2) `S - P g` is harmonic, vanishes on `ℝ\{0}`, is
`o(1/|z|)`; (3) odd reflection gives a harmonic function on a punctured disc; (4) Laurent expansion of the holomorphic
`Φ = u_x - i u_y` shows the pole is at most simple and the residue is real-axis-killed, so `u` extends; (5) gradient from
the Poisson kernel.
Lean cost: needs the Laurent expansion / classification of isolated singularities (absent from Mathlib in usable form;
about 800-1200 lines to build), plus the Schwarz reflection principle (absent; about 600) and half-plane Poisson (absent).
Estimate: 3500+ lines, high risk.

### Route B (chosen): Cauchy-transform Poisson + max principle reflection + `Φ` removable singularity
1. `poissonExt g z = ∫ P₁(s) g(x+ys) ds` (scaling form). Continuity by dominated convergence; boundary values by `poissonExt_ofReal`.
2. Harmonicity: `Re` of the Cauchy transform `cauchyTr g w = ∫ g(t)/(t-w) dt` (holomorphic on `H`), plus the identity `poissonExt_eq_kernel`.
3. Gradient: `‖∇ Re T‖ = ‖deriv T‖` (CR), and `deriv cauchyTr` is a kernel integral, giving
   `‖∇P g (iy)‖ ≤ π⁻¹ ∫ |g(t)|/(t²+y²) dt` (`norm_fderiv_poissonExt_le`).
4. Maximum principle for harmonic functions from the mean-value property (`harmonic_le_of_frontier_le`).
5. Disc Poisson (Herglotz) with boundary continuity (`tendsto_diskPoisson`) and harmonicity; with the maximum principle this
   gives the odd reflection: the reflected function is harmonic across the axis (`harmonicOnNhd_oddReflect`).
6. Interior gradient estimate (`norm_fderiv_le_of_harmonic`), then removable singularity of `Φ = u_x - i u_y`: `Φ` is
   `o(|z|⁻²)`... precisely `z Φ → 0` along a punctured nbhd by `isLittleO_mul_gradC`, so `Φ` is holomorphic across 0 via
   `differentiableOn_update_limUnder_of_isLittleO` after subtracting the residue; the residue is real-axis killed
   (`re_circleIntegral_gradC` gives `Re ∮ Φ = 0`, imaginary part by FTC), so `Φ` is bounded and `u → 0`
   (`tendsto_zero_of_norm_fderiv_bdd`).
Lean cost (measured from the probe): about 1580 lines in a single draft, split into 7 packets below.

Pick: **B**. It avoids Laurent, reflection-as-library and Poisson-on-the-half-plane; every external ingredient exists
in Mathlib (list in section 4), and the full proof exists.

## 3. CR identity and FTC step for Lemmas 5.8 / 6.10

Let `gradC f z : ℂ` be the complex gradient (`gradC f z = conj`-form of `fderiv`), so `re (gradC f z * v) = fderiv ℝ f z v`
and `‖gradC f z‖ = ‖fderiv ℝ f z‖`.

```lean
noncomputable def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ := ...
theorem re_gradC_mul (f : ℂ → ℝ) (z v : ℂ) : (gradC f z * v).re = fderiv ℝ f z v
theorem norm_gradC (f : ℂ → ℝ) (z : ℂ) : ‖gradC f z‖ = ‖fderiv ℝ f z‖
theorem norm_fderiv_re_eq_norm_deriv (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖deriv T z‖
theorem norm_fderiv_im_eq_norm_deriv (same)   -- Im version
theorem norm_fderiv_re_eq_norm_fderiv_im (T) (z) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖fderiv ℝ (fun w => (T w).im) z‖     -- |∇U| = |∇V|
```
These are proved (Appendix A, lines 12-70). For the FTC step (|U(iy)| ≤ ∫ |∇U|): with `U = Re T` along the imaginary
axis, `U(iy) - U(iε) = ∫ (d/ds) U(is) ds`, and `|d/ds U(is)| ≤ ‖fderiv ℝ U (is)‖`. Mathlib input: the fencing theorem
`image_norm_le_of_norm_deriv_right_le_deriv_boundary'` (proved in probe P2 with a bound function `C s^ξ/ξ`), or
`intervalIntegral.integral_eq_sub_of_hasDerivAt` when `U` is C¹ on the closed segment. P2 statement (needs `hr₀ : 0 < r₀`
as a hypothesis, which is the only caveat found):
`|U(i y)| ≤ C y^ξ / ξ` from `‖∇U(is)‖ ≤ C s^{ξ-1}` on `(0,r₀)` and `U(is) → 0` as `s → 0+`.

## 4. Key Mathlib declarations used (all `#check`-verified in the probe)

`HarmonicOnNhd`, `HarmonicAt`, `InnerProductSpace.harmonicAt_iff_...` (via `Complex` `Laplacian`), `DifferentiableAt.harmonicAt`
from holomorphy (`Complex.Harmonic`), `harmonicAt_congr_nhds`, `circleAverage`, `Real.abs_circleAverage_le_circleAverage_abs`,
`HarmonicOnNhd.circleAverage_eq`/mean value (`Mathlib/Analysis/Complex/Harmonic/MeanValue`), `Complex.poissonKernel`
(disc Poisson/Herglotz), `circleIntegral`, `Complex.differentiableOn_update_limUnder_of_isLittleO`, `HasDerivAt.div`,
`image_norm_le_of_norm_deriv_right_le_deriv_boundary'`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`MeasureTheory.integral_mono_of_nonneg`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `continuous_of_dominated`,
`Real.one_le_rpow_of_pos_of_le_one_of_nonpos`, `integral_rpow...` (change of variables `integral_comp_mul_left`),
`Complex.Cauchy` (circle integral zero for differentiable), `Real.pi` bounds.

## 5. Packets (owned files under `BipolarUniversality/Infrastructure/Harmonic/`)

Sizes are from the line counts of the probe, with a 20-40 percent allowance for cleanup (docstrings, namespacing, `module`).

| # | File | Contents (Appendix A lines) | Final size | Deps | Risk |
|---|------|------------------------------|-----------|------|------|
| H1 | `Gradient.lean` | `gradC`, CR identities, FTC helper (L12-80) | ~250 | Mathlib | low |
| H2 | `MaxPrinciple.lean` | `eq_zero_of_circleAverage_eq_zero`, `harmonic_le_of_frontier_le` (L120-190) | ~150 | Mathlib | low |
| H3 | `DiskPoisson.lean` | `diskPoisson`, kernel bounds, `tendsto_diskPoisson`, `harmonicOnNhd_diskPoisson`, interior gradient estimate (L191-455) | ~400 | H2 | medium (approximate identity) |
| H4 | `Reflection.lean` | `harmonicAt_comp_conj`, `oddReflect`, `harmonicOnNhd_oddReflect` (L456-480, L964-1240) | ~450 | H2, H3 | medium (long; axis point) |
| H5 | `RemovableSingularity.lean` | `isLittleO_mul_gradC`, `norm_fderiv_bdd_of_isLittleO`, `tendsto_zero_of_norm_fderiv_bdd`, `re_circleIntegral_gradC` (L481-723) | ~350 | H1 | medium |
| H6 | `HalfPlanePoisson.lean` | `poissonExt`, continuity, harmonicity, gradient, rpow integrals (L724-963) | ~350 | H1 | medium |
| H7 | `Prop57.lean` (anchors' provider) | `cutoffExt`, `prop57_remainder`, `prop_5_7_extension`, `prop_5_7_gradient` (L1249-1583) | ~450 | H1-H6 | medium |

Order: H1, H2 in parallel; H3 and H5 and H6 (independent after H1/H2); H4 after H3; H7 last. Total about 2400
lines of final code. No Fable candidates: every packet is a copy-clean-split of verified code. If a Sonnet attempt
fails on H4 (the long axis-harmonicity proof, L1035-1220) that is the only Fable candidate.

## 6. Numerics

`tools/ref/harmonic_check.py` (pure python): (1) `∫|s|^ξ/(1+s²) = π/cos(πξ/2)` confirmed (note: the paper-style
constant is `π/cos`, not `π/(2cos)`; the Lean proof only uses finiteness and nonnegativity of the constant);
(2) gradient exponent `y^{ξ-1}` for the Poisson extension of `|t|^ξ`, ratio stabilises; (3) the `Im(-1/z)` counterexample
showing `o(1/|z|)` cannot be weakened.

## 7. Risks and open questions

1. Anchor (a) is stated without shrinking (stronger). Needs AUTO-approval as a strengthening; otherwise add `∃ r₁`.
2. Anchor (b)'s `r₁` is chosen inside the proof; downstream uses (Prop 5.5/5.6, 6.8/6.9) only need some `r₁`.
3. Carrier `S : ℂ → ℝ` with `HarmonicOnNhd` on the open half-disc: downstream objects (harmonic extensions on the
   strip/half-plane in the paper) must be transported to this form; the conformal map to the half-plane is NOT in this scope.
4. `gradient S z` uses the Euclidean (inner product) gradient of `ℂ` as a real inner product space; norm equals the
   operator norm, proved (`norm_gradC`).
5. File sizes: `HarmonicAt` oddReflect axis proof is the longest single declaration (about 190 lines); may need splitting
   under the heartbeat rule (no overrides allowed). The probe compiled with default limits.
6. Deprecation warnings: `sdiff_subset_sdiff_left` (rename in cleanup). `Mathlib` pin changes would break names.
7. FTC step P2 requires `0 < r₀` explicitly.
8. Open question: should the Cauchy-transform file also serve Props 5.5/5.6 (Poisson on strips)? Not in scope here.

## Appendix A. Verified prototype (all of `Full.lean`, 0 sorry)

```lean
module

public import Mathlib

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality

noncomputable def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 : ℂ) - I * (fderiv ℝ f z I : ℂ)

theorem re_gradC_mul (f : ℂ → ℝ) (z v : ℂ) : (gradC f z * v).re = fderiv ℝ f z v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by apply Complex.ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [gradC, Complex.mul_re, Complex.mul_im]
  ring

theorem norm_gradC (f : ℂ → ℝ) (z : ℂ) : ‖gradC f z‖ = ‖fderiv ℝ f z‖ := by
  apply le_antisymm
  · by_cases h : gradC f z = 0
    · simp [h]
    have h1 := re_gradC_mul f z (conj (gradC f z))
    have h2 : (gradC f z * conj (gradC f z)).re = ‖gradC f z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have h3 := (fderiv ℝ f z).le_opNorm (conj (gradC f z))
    rw [Complex.norm_conj, ← h1, h2, Real.norm_of_nonneg (by positivity)] at h3
    have hpos : 0 < ‖gradC f z‖ := norm_pos_iff.2 h
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [← re_gradC_mul]
    calc ‖(gradC f z * v).re‖ ≤ ‖gradC f z * v‖ := Complex.abs_re_le_norm _
      _ = ‖gradC f z‖ * ‖v‖ := norm_mul _ _

theorem fderiv_re_comp (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) (v : ℂ) :
    fderiv ℝ (fun w => (T w).re) z v = (deriv T z * v).re := by
  have h : HasFDerivAt (fun w => (T w).re) (Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z)))) z :=
    Complex.reCLM.hasFDerivAt.comp z (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [mul_comm]

theorem fderiv_im_comp (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) (v : ℂ) :
    fderiv ℝ (fun w => (T w).im) z v = (deriv T z * v).im := by
  have h : HasFDerivAt (fun w => (T w).im) (Complex.imCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z)))) z :=
    Complex.imCLM.hasFDerivAt.comp z (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [mul_comm]

theorem gradC_re (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    gradC (fun w => (T w).re) z = deriv T z := by
  apply Complex.ext <;> simp [gradC, fderiv_re_comp T z hT, Complex.mul_re, Complex.mul_im]

theorem gradC_im (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    gradC (fun w => (T w).im) z = -I * deriv T z := by
  apply Complex.ext <;> simp [gradC, fderiv_im_comp T z hT, Complex.mul_re, Complex.mul_im]

theorem norm_fderiv_re_eq_norm_deriv (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖deriv T z‖ := by
  rw [← norm_gradC, gradC_re T z hT]

theorem norm_fderiv_im_eq_norm_deriv (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).im) z‖ = ‖deriv T z‖ := by
  rw [← norm_gradC, gradC_im T z hT]; simp

theorem norm_fderiv_re_eq_norm_fderiv_im (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖fderiv ℝ (fun w => (T w).im) z‖ := by
  rw [norm_fderiv_re_eq_norm_deriv T z hT, norm_fderiv_im_eq_norm_deriv T z hT]

theorem continuousAt_gradC {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) : ContinuousAt (gradC u) z := by
  have h1 : ContinuousAt (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuousAt
  unfold gradC
  have h2 : ContinuousAt (fun w => fderiv ℝ u w 1) z := h1.clm_apply continuousAt_const
  have h3 : ContinuousAt (fun w => fderiv ℝ u w I) z := h1.clm_apply continuousAt_const
  fun_prop

theorem re_circleIntegral_gradC {u : ℂ → ℝ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hu : HarmonicOnNhd u (sphere c s)) :
    (∮ z in C(c, s), gradC u z).re = 0 := by
  have hmem : ∀ θ : ℝ, circleMap c s θ ∈ sphere c s := fun θ => by
    simpa [abs_of_pos hs] using circleMap_mem_sphere' c s θ
  have hdiff : ∀ θ : ℝ, HasDerivAt (fun θ => u (circleMap c s θ))
      ((gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re) θ := by
    intro θ
    have h1 : DifferentiableAt ℝ u (circleMap c s θ) := (hu _ (hmem θ)).1.differentiableAt (by norm_num)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap c s θ)
    rw [re_gradC_mul, (hasDerivAt_circleMap c s θ).deriv]
    exact h2
  have hcontC : Continuous fun θ : ℝ => gradC u (circleMap c s θ) * deriv (circleMap c s) θ := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 : ContinuousAt (fun θ => gradC u (circleMap c s θ)) θ :=
      (continuousAt_gradC (hu _ (hmem θ)).1).comp (continuous_circleMap c s).continuousAt
    have h2 : Continuous fun θ : ℝ => deriv (circleMap c s) θ := by
      simp only [deriv_circleMap]; fun_prop
    exact h1.mul h2.continuousAt
  have hcont : Continuous fun θ : ℝ => (gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re :=
    Complex.continuous_re.comp hcontC
  have hint : IntervalIntegrable (fun θ : ℝ => (gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re)
      volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hdiff θ) hint
  have hper : u (circleMap c s (2 * Real.pi)) = u (circleMap c s 0) := by
    have := periodic_circleMap c s 0
    rw [zero_add] at this
    rw [this]
  have hre : (∮ z in C(c, s), gradC u z).re = ∫ θ in (0:ℝ)..2 * Real.pi,
      (gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (hcontC.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simp only [Complex.reCLM_apply] at h
    rw [h]
    unfold circleIntegral
    simp only [smul_eq_mul]
    simp_rw [mul_comm]
  rw [hre, hftc, hper, sub_self]

theorem eq_zero_of_circleAverage_eq_zero {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℝ}
    (hc : ContinuousOn f (sphere c ρ)) (hnn : ∀ p ∈ sphere c ρ, 0 ≤ f p)
    (h0 : Real.circleAverage f c ρ = 0) : ∀ p ∈ sphere c ρ, f p = 0 := by
  intro p hp
  by_contra hne
  have hpos : 0 < f p := lt_of_le_of_ne (hnn p hp) (Ne.symm hne)
  have hsph : sphere c ρ = sphere c |ρ| := by rw [abs_of_pos hρ]
  obtain ⟨θ0, hθ0, rfl⟩ : p ∈ circleMap c ρ '' Ioc 0 (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hρ]; exact hp
  have hcont : Continuous fun θ => f (circleMap c ρ θ) := by
    exact hc.comp_continuous (continuous_circleMap c ρ) (fun θ => circleMap_mem_sphere c hρ.le θ)
  have hint : 0 < ∫ θ in (0:ℝ)..2 * Real.pi, f (circleMap c ρ θ) := by
    refine intervalIntegral.integral_pos (by positivity) hcont.continuousOn
      (fun θ _ => hnn _ (circleMap_mem_sphere c hρ.le θ)) ⟨θ0, ⟨hθ0.1.le, hθ0.2⟩, hpos⟩
  rw [Real.circleAverage_def] at h0
  have : (∫ θ in (0:ℝ)..2 * Real.pi, f (circleMap c ρ θ)) = 0 := by
    have h2 : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    simpa [h2] using h0
  linarith

theorem harmonic_le_of_frontier_le {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u Ω) (hc : ContinuousOn u (closure Ω)) {M : ℝ}
    (hM : ∀ z ∈ frontier Ω, u z ≤ M) : ∀ z ∈ closure Ω, u z ≤ M := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨z0, hz0, hz0M⟩ := hcon
  have hcomp : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨zm, hzm, hmax⟩ := hcomp.exists_isMaxOn ⟨z0, hz0⟩ hc
  set m := u zm with hm
  have hmM : M < m := lt_of_lt_of_le hz0M (hmax hz0)
  set K : Set ℂ := closure Ω ∩ u ⁻¹' {m} with hK
  have hKc : IsCompact K := by
    refine hcomp.of_isClosed_subset ?_ inter_subset_left
    exact hc.preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton (x := m))
  have hzmK : zm ∈ K := ⟨hzm, rfl⟩
  obtain ⟨z1, hz1K, hz1max⟩ := hKc.exists_isMaxOn ⟨zm, hzmK⟩ Complex.continuous_re.continuousOn
  have hz1cl : z1 ∈ closure Ω := hz1K.1
  have hz1m : u z1 = m := hz1K.2
  by_cases hfr : z1 ∈ frontier Ω
  · exact absurd (hz1m ▸ hM z1 hfr) (not_le.2 hmM)
  have hz1Ω : z1 ∈ Ω := by
    by_contra hn
    exact hfr ⟨hz1cl, by rwa [hΩ.interior_eq]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z1 hz1Ω
  set ρ : ℝ := ε / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hcb : closedBall z1 ρ ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  have hharm : HarmonicOnNhd u (closedBall z1 |ρ|) := by
    rw [abs_of_pos hρpos]; exact hu.mono hcb
  have havg : Real.circleAverage u z1 ρ = m := by rw [hharm.circleAverage_eq, hz1m]
  have hsph : sphere z1 ρ ⊆ Ω := sphere_subset_closedBall.trans hcb
  have hcs : ContinuousOn (fun p => m - u p) (sphere z1 ρ) :=
    continuousOn_const.sub (hc.mono (hsph.trans subset_closure))
  have hint : CircleIntegrable u z1 ρ :=
    (hc.mono (hsph.trans subset_closure)).circleIntegrable hρpos.le
  have hzero : Real.circleAverage (fun p => m - u p) z1 ρ = 0 := by
    have := Real.circleAverage_sub (circleIntegrable_const m z1 ρ) hint
    simp only [Pi.sub_def] at this
    rw [this, Real.circleAverage_const, havg, sub_self]
  have hnn : ∀ p ∈ sphere z1 ρ, 0 ≤ m - u p := fun p hp =>
    sub_nonneg.2 (hmax (subset_closure (hsph hp)))
  have hall := eq_zero_of_circleAverage_eq_zero hρpos hcs hnn hzero
  set p : ℂ := z1 + ρ with hp
  have hpsph : p ∈ sphere z1 ρ := by
    rw [mem_sphere_iff_norm]; simp [hp, abs_of_pos hρpos]
  have hup : u p = m := by linarith [hall p hpsph]
  have hpK : p ∈ K := ⟨subset_closure (hsph hpsph), hup⟩
  have := hz1max hpK
  simp only [hp, Complex.add_re, Complex.ofReal_re, mem_setOf_eq] at this
  linarith

noncomputable def diskPoisson (c : ℂ) (ρ : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel c w • g) c ρ

theorem continuousOn_poissonKernel_sphere {c w : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) :
    ContinuousOn (fun z => poissonKernel c w z) (sphere c ρ) := by
  simp only [poissonKernel_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz
  have hzw : z ≠ w := by
    rintro rfl; linarith
  have : z - c - (w - c) = z - w := by ring
  rw [this]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw))

theorem poissonKernel_nonneg_sphere {c w z : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) (hz : z ∈ sphere c ρ) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz
  refine div_nonneg ?_ (by positivity)
  rw [hz]
  nlinarith [norm_nonneg (w - c)]

theorem circleAverage_poissonKernel {c w : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) :
    Real.circleAverage (fun z => poissonKernel c w z) c ρ = 1 := by
  have := (harmonicOnNhd_const (E := ℂ) (s := closedBall c ρ) (1 : ℝ)).circleAverage_poissonKernel_smul hw
  simpa [Pi.smul_def, Pi.mul_def] using this

theorem poissonKernel_le_sphere {c w z z₀ : ℂ} {ρ δ η : ℝ} (hρ : 0 < ρ) (hw : w ∈ ball c ρ)
    (hz : z ∈ sphere c ρ) (hz₀ : z₀ ∈ sphere c ρ) (hδ : 0 < δ) (hη : η ≤ δ / 2)
    (hwz₀ : dist w z₀ < η) (hzz₀ : δ ≤ dist z z₀) :
    poissonKernel c w z ≤ 8 * ρ * η / δ ^ 2 := by
  rw [poissonKernel_def]
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz hz₀
  have hden : δ / 2 ≤ ‖z - c - (w - c)‖ := by
    have h1 : ‖z - c - (w - c)‖ = ‖z - w‖ := by congr 1; ring
    rw [h1]
    have h2 : dist z z₀ ≤ dist z w + dist w z₀ := dist_triangle _ _ _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h2
    rw [dist_eq_norm] at hzz₀ hwz₀
    linarith [norm_sub_rev z w]
  have hnum : ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * ρ * η := by
    rw [hz]
    have h3 : ρ - ‖w - c‖ ≤ ‖w - z₀‖ := by
      have : ‖z₀ - c‖ ≤ ‖z₀ - w‖ + ‖w - c‖ := by
        calc ‖z₀ - c‖ = ‖(z₀ - w) + (w - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ w] at this
      linarith
    rw [dist_eq_norm] at hwz₀
    nlinarith [norm_nonneg (w - c)]
  have hden2 : (δ / 2) ^ 2 ≤ ‖z - c - (w - c)‖ ^ 2 := by gcongr
  have hpos : 0 < (δ / 2) ^ 2 := by positivity
  calc (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖z - c - (w - c)‖ ^ 2
      ≤ (2 * ρ * η) / (δ / 2) ^ 2 := by
        have hη0 : 0 ≤ η := by
          have := dist_nonneg (x := w) (y := z₀); linarith
        apply div_le_div₀ (by positivity) hnum hpos hden2
    _ = 8 * ρ * η / δ ^ 2 := by field_simp; ring

theorem tendsto_diskPoisson {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c ρ)) {z₀ : ℂ} (hz₀ : z₀ ∈ sphere c ρ) :
    Tendsto (diskPoisson c ρ g) (𝓝[ball c ρ] z₀) (𝓝 (g z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ hz₀)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg z₀ hz₀) (ε / 2) (by positivity)
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / (64 * ρ * (M + 1))) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηε : η ≤ ε * δ ^ 2 / (64 * ρ * (M + 1)) := min_le_right _ _
  have hmem : ball c ρ ∩ ball z₀ η ∈ 𝓝[ball c ρ] z₀ := by
    refine inter_mem self_mem_nhdsWithin ?_
    exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hηpos)
  filter_upwards [hmem] with w hw
  obtain ⟨hwb, hwz⟩ := hw
  rw [mem_ball] at hwz
  rw [Real.dist_eq]
  set K : ℂ → ℝ := fun z => poissonKernel c w z with hK
  have hKc : ContinuousOn K (sphere c ρ) := continuousOn_poissonKernel_sphere hwb
  have hKnn : ∀ z ∈ sphere c |ρ|, 0 ≤ K z := by
    rw [abs_of_pos hρ]; exact fun z hz => poissonKernel_nonneg_sphere hwb hz
  have hKavg := circleAverage_poissonKernel hwb
  have hKi : CircleIntegrable K c ρ := hKc.circleIntegrable hρ.le
  have hKg : CircleIntegrable (fun z => K z * g z) c ρ := (hKc.mul hg).circleIntegrable hρ.le
  have hcongr : diskPoisson c ρ g w - g z₀ = Real.circleAverage (fun z => K z * (g z - g z₀)) c ρ := by
    have h1 : (fun z => K z * (g z - g z₀)) = (fun z => K z * g z) - (g z₀) • K := by
      funext z; simp [mul_sub, mul_comm]
    rw [h1, Real.circleAverage_sub hKg ((hKc.const_smul (g z₀)).circleIntegrable hρ.le), Real.circleAverage_smul]
    simp only [diskPoisson, hK]
    rw [show (fun z => poissonKernel c w z) = poissonKernel c w from rfl, hKavg]
    simp only [Pi.smul_def, smul_eq_mul, mul_one]
    rfl
  set B : ℝ := 16 * M * ρ * η / δ ^ 2 with hB
  have hBnn : 0 ≤ B := by positivity
  have hpt : ∀ z ∈ sphere c |ρ|, |K z * (g z - g z₀)| ≤ ε / 2 * K z + B := by
    intro z hz
    rw [abs_of_pos hρ] at hz
    rw [abs_mul, abs_of_nonneg (hKnn z (by rwa [abs_of_pos hρ]))]
    by_cases hzz : dist z z₀ < δ
    · have := hδg hz hzz
      rw [Real.dist_eq] at this
      nlinarith [hKnn z (by rwa [abs_of_pos hρ])]
    · rw [not_lt] at hzz
      have hk := poissonKernel_le_sphere hρ hwb hz hz₀ hδ hηδ hwz hzz
      have hgd : |g z - g z₀| ≤ 2 * M := by
        have := hM z hz; have := hM z₀ hz₀
        rw [Real.norm_eq_abs] at *
        calc |g z - g z₀| ≤ |g z| + |g z₀| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      have : K z * |g z - g z₀| ≤ 8 * ρ * η / δ ^ 2 * (2 * M) := by
        apply mul_le_mul hk hgd (abs_nonneg _) (by positivity)
      have hBeq : 8 * ρ * η / δ ^ 2 * (2 * M) = B := by rw [hB]; ring
      nlinarith [hKnn z (by rwa [abs_of_pos hρ]), hε]
  have hint1 : CircleIntegrable (fun z => |K z * (g z - g z₀)|) c ρ := by
    refine ContinuousOn.circleIntegrable hρ.le ?_
    exact (hKc.mul (hg.sub continuousOn_const)).abs
  have hint2 : CircleIntegrable (fun z => ε / 2 * K z + B) c ρ :=
    ((hKc.const_smul (ε / 2)).circleIntegrable hρ.le).add (circleIntegrable_const B c ρ)
  have hle : Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ ≤ ε / 2 + B := by
    calc Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ
        ≤ Real.circleAverage (fun z => ε / 2 * K z + B) c ρ :=
          Real.circleAverage_mono hint1 hint2 hpt
      _ = ε / 2 + B := by
          have hadd := Real.circleAverage_add (f₁ := fun z => ε / 2 * K z) (f₂ := fun _ => B)
            ((hKc.const_smul (ε / 2)).circleIntegrable hρ.le) (circleIntegrable_const B c ρ)
          simp only [Pi.add_def] at hadd
          rw [hadd, Real.circleAverage_const]
          have : Real.circleAverage (fun z => ε / 2 * K z) c ρ = ε / 2 := by
            have := Real.circleAverage_smul (f := K) (c := c) (R := ρ) (a := ε / 2)
            simp only [Pi.smul_def, smul_eq_mul] at this
            rw [this, hKavg, mul_one]
          rw [this]
  have hBlt : B < ε / 2 := by
    calc B = 16 * M * ρ / δ ^ 2 * η := by rw [hB]; ring
      _ ≤ 16 * M * ρ / δ ^ 2 * (ε * δ ^ 2 / (64 * ρ * (M + 1))) := by gcongr
      _ = ε / 4 * (M / (M + 1)) := by field_simp; ring
      _ < ε / 2 := by
        have : M / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
  rw [hcongr]
  calc |Real.circleAverage (fun z => K z * (g z - g z₀)) c ρ|
      ≤ Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ := by
        have := Real.abs_circleAverage_le_circleAverage_abs (f := fun z => K z * (g z - g z₀)) (c := c) (R := ρ)
        simpa [Pi.abs_def] using this
    _ < ε := by linarith

theorem circleAverage_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (c : ℂ) (ρ : ℝ) :
    Real.circleAverage f c ρ = Real.circleAverage (fun ζ => f (c + ζ)) 0 ρ := by
  simp [Real.circleAverage_def, circleMap]

theorem harmonicOnNhd_diskPoisson {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c ρ)) : HarmonicOnNhd (diskPoisson c ρ g) (ball c ρ) := by
  set g0 : ℂ → ℝ := fun ζ => g (c + ζ) with hg0
  have hg0c : ContinuousOn g0 (sphere 0 |ρ|) := by
    refine hg.comp (by fun_prop) ?_
    intro ζ hζ
    rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
    simp [mem_sphere_iff_norm, hζ]
  have hgi : CircleIntegrable g0 0 ρ := hg0c.circleIntegrable'
  set F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g0 ζ : ℂ)) 0 ρ with hF
  have hFan : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |ρ|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul
      ((Complex.continuous_ofReal.comp_continuousOn hg0c).circleIntegrable')
  intro w hw
  set w' : ℂ := w - c with hw'
  have hw'ball : w' ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hw; exact hw
  have hnot : w' ∈ (sphere (0 : ℂ) |ρ|)ᶜ := by
    rw [mem_ball_zero_iff] at hw'ball
    simp [abs_of_pos hρ, hw'ball.ne]
  have han : AnalyticAt ℂ (fun v => F (v - c)) w := by
    refine (hFan w' hnot).comp (f := fun v : ℂ => v - c) ?_
    exact (analyticAt_id.sub analyticAt_const)
  have hre := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 hre
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  have hv' : v - c ∉ sphere (0 : ℂ) |ρ| := by
    rw [mem_ball, dist_eq_norm] at hv
    simp [abs_of_pos hρ, hv.ne]
  show (F (v - c)).re = diskPoisson c ρ g v
  rw [hF]
  simp only
  rw [re_circleAverage_herglotzRieszKernel_smul hgi hv', diskPoisson,
    poissonKernel_eq_re_herglotzRieszKernel,
    circleAverage_translate (re ∘ herglotzRieszKernel c v • g) c ρ]
  congr 1
  funext ζ
  simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, hg0]
  rw [add_comm c ζ, herglotzRieszKernel_add_const]

theorem norm_fderiv_le_of_harmonic {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (closedBall c ρ)) {M : ℝ} (hM : ∀ z ∈ sphere c ρ, |u z| ≤ M) :
    ‖fderiv ℝ u c‖ ≤ 2 * M / ρ := by
  set g : ℂ → ℝ := fun ζ => u (c + ζ) with hg
  have hgc : ContinuousOn g (sphere 0 |ρ|) := by
    have : ContinuousOn u (closedBall c ρ) := hu.continuousOn
    refine this.comp (by fun_prop) ?_
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm, abs_of_pos hρ] at hζ
    simp [mem_closedBall_iff_norm, hζ]
  have hgi : CircleIntegrable g 0 ρ := hgc.circleIntegrable'
  set F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 ρ with hF
  have h0 : (0 : ℂ) ∉ sphere 0 |ρ| := by simp [abs_of_pos hρ, hρ.ne]
  have hgiC : CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 ρ :=
    (Complex.continuous_ofReal.comp_continuousOn hgc).circleIntegrable'
  have hderiv := hasDerivAt_circleAverage_herglotzRieszKernel_smul (f := fun ζ => (g ζ : ℂ)) (R := ρ) (w := 0) hgiC h0
  -- real part identity on the ball
  have hre : ∀ w ∈ ball (0 : ℂ) ρ, (F w).re = g w := by
    intro w hw
    have hw' : w ∉ sphere (0 : ℂ) |ρ| := by
      rw [mem_ball_zero_iff] at hw
      simp [abs_of_pos hρ, hw.ne]
    rw [hF]
    simp only
    rw [re_circleAverage_herglotzRieszKernel_smul hgi hw']
    have hP := hu.circleAverage_re_herglotzRieszKernel_smul (c := c) (w := c + w) (R := ρ)
      (by simpa [mem_ball_iff_norm] using hw)
    rw [circleAverage_translate] at hP
    have hfun : (fun ζ => (re ∘ herglotzRieszKernel c (c + w) • u) (c + ζ))
        = (re ∘ herglotzRieszKernel 0 w • g) := by
      funext ζ
      simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, hg]
      rw [add_comm c ζ, herglotzRieszKernel_add_const]
      simp
    rw [hfun] at hP
    rw [hP]
  -- derivative
  have hFd : HasDerivAt F (Real.circleAverage (fun ζ => (2 * ζ / (ζ - 0) ^ 2) • (g ζ : ℂ)) 0 ρ) 0 := hderiv
  have heq : (fun w => u (c + w)) =ᶠ[𝓝 0] fun w => (F w).re := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
    exact (hre w hw).symm
  have hd1 : ‖fderiv ℝ (fun w => u (c + w)) 0‖ = ‖deriv F 0‖ := by
    rw [heq.fderiv_eq, norm_fderiv_re_eq_norm_deriv F 0 hFd.differentiableAt]
  have hd2 : fderiv ℝ (fun w => u (c + w)) 0 = fderiv ℝ u c := by
    simpa using fderiv_comp_add_left (f := u) (x := (0:ℂ)) c
  rw [← hd2, hd1, hFd.deriv]
  -- bound on the derivative
  have hbound : ‖Real.circleAverage (fun ζ => (2 * ζ / (ζ - 0) ^ 2) • (g ζ : ℂ)) 0 ρ‖ ≤ 2 * M / ρ := by
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · refine ContinuousOn.circleIntegrable' ?_
      have hne : ∀ ζ ∈ sphere (0 : ℂ) |ρ|, ζ - 0 ≠ 0 := by
        intro ζ hζ
        rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
        rw [sub_zero]; intro h; rw [h] at hζ; simp at hζ; linarith
      have h1 : ContinuousOn (fun ζ : ℂ => 2 * ζ / (ζ - 0) ^ 2) (sphere (0 : ℂ) |ρ|) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) (fun ζ hζ => pow_ne_zero 2 (hne ζ hζ))
      exact (h1.smul (Complex.continuous_ofReal.comp_continuousOn hgc)).norm
    · intro ζ hζ
      rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
      have hgM : |g ζ| ≤ M := by
        apply hM; simp [hg, mem_sphere_iff_norm, hζ]
      rw [norm_smul, norm_div, norm_mul, norm_pow, sub_zero, hζ]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      calc 2 * ρ / ρ ^ 2 * |g ζ| ≤ 2 * ρ / ρ ^ 2 * M := by gcongr
        _ = 2 * M / ρ := by field_simp
  exact hbound

theorem harmonicAt_comp_conj {u : ℂ → ℝ} {z : ℂ} (h : HarmonicAt u (conj z)) :
    HarmonicAt (fun w => u (conj w)) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) (conj z) h
  obtain ⟨F, hFan, hFre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := u) (z := conj z) (R := ε) (fun x hx => hball hx)
  have hdiff : DifferentiableOn ℂ (fun w => conj (F (conj w))) (ball z ε) := by
    intro w hw
    have hw' : conj w ∈ ball (conj z) ε := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      simpa [← map_sub] using hw
    have h1 := (hFan _ hw').differentiableAt.conj_conj
    rw [Complex.conj_conj] at h1
    exact h1.differentiableWithinAt
  have han : AnalyticAt ℂ (fun w => conj (F (conj w))) z :=
    hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hε))
  have := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 this
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with w hw
  have hw' : conj w ∈ ball (conj z) ε := by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa [← map_sub] using hw
  simp only [Complex.conj_re]
  exact hFre hw'

/-- Step 2: `gradC u` is `o(‖z‖⁻²)`, i.e. `z * gradC u z = o(‖z‖⁻¹)`. -/
theorem isLittleO_mul_gradC {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0}))
    (ho : u =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹) :
    (fun z : ℂ => z * gradC u z - 0 * gradC u 0) =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have h1 := (Asymptotics.isLittleO_iff.1 ho) hε8
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 h1
  -- z small
  have hsmall : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < min (2 * δ / 3) (2 * r / 3) := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have : (0:ℂ) ∈ ball (0:ℂ) (min (2 * δ / 3) (2 * r / 3)) := mem_ball_self (lt_min (by positivity) (by positivity))
    filter_upwards [isOpen_ball.mem_nhds this] with z hz using by simpa using hz
  filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz0
  have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzδ : ‖z‖ < 2 * δ / 3 := lt_of_lt_of_le hz (min_le_left _ _)
  have hzr : ‖z‖ < 2 * r / 3 := lt_of_lt_of_le hz (min_le_right _ _)
  set ρ : ℝ := ‖z‖ / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hcbsub : closedBall z ρ ⊆ ball 0 r \ {0} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < r := by linarith
    · intro h
      rw [mem_singleton_iff] at h
      rw [h, zero_sub, norm_neg] at hw
      linarith
  have hharm : HarmonicOnNhd u (closedBall z ρ) := hh.mono hcbsub
  have hM : ∀ w ∈ sphere z ρ, |u w| ≤ ε / 8 * (2 / ‖z‖) := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hw1 : ‖z‖ / 2 ≤ ‖w‖ := by
      have : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev] at this; linarith
    have hw2 : ‖w‖ < δ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ := by linarith
    have hwne : w ≠ 0 := by
      intro h; rw [h] at hw1; simp at hw1; linarith
    have := hδball (y := w) (by rw [dist_zero_right]; exact hw2) hwne
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹)] at this
    calc |u w| ≤ ε / 8 * ‖w‖⁻¹ := this
      _ ≤ ε / 8 * (2 / ‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ hε8.le
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hz0']
        linarith
  have hgrad := norm_fderiv_le_of_harmonic hρpos hharm hM
  simp only [zero_mul, sub_zero, norm_mul, norm_inv]
  rw [← norm_gradC] at hgrad
  calc ‖z‖ * ‖gradC u z‖ ≤ ‖z‖ * (2 * (ε / 8 * (2 / ‖z‖)) / ρ) := by gcongr
    _ = ε * ‖z‖⁻¹ := by rw [hρ]; field_simp; ring

theorem fderiv_one_eq_zero_of_real {r : ℝ} {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    {x : ℝ} (hx : x ≠ 0) (hxr : |x| < r) : fderiv ℝ u (x : ℂ) 1 = 0 := by
  have hmem : (x : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, by simpa using hx⟩
    simpa [mem_ball_zero_iff] using hxr
  have h1 : DifferentiableAt ℝ u (x : ℂ) := (hh _ hmem).1.differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h3 := h1.hasFDerivAt.comp_hasDerivAt x h2
  have h4 : (u ∘ fun t : ℝ => (t : ℂ)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {t : ℝ | t ≠ 0 ∧ |t| < r} :=
      (isOpen_ne).inter (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hx, hxr⟩] with t ht using h0 t ht.1 ht.2
  have h5 : HasDerivAt (u ∘ fun t : ℝ => (t : ℂ)) 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h4
  have := h3.unique h5
  simpa using this

theorem norm_fderiv_bdd_of_isLittleO {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    (ho : u =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ L : ℝ, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r' → ‖fderiv ℝ u z‖ ≤ L := by
  set f : ℂ → ℂ := fun z => z * gradC u z with hf
  have hdiff : DifferentiableOn ℂ f (ball 0 r \ {0}) := by
    intro z hz
    have := (HarmonicAt.differentiableAt_complex_partial (hh z hz))
    exact (differentiableAt_id.mul this).differentiableWithinAt
  have hlo : (fun z => f z - f 0) =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
    simpa [hf] using isLittleO_mul_gradC hr hh ho
  have hupd := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds (0 : ℂ) hr) hdiff hlo
  set c : ℂ := (𝓝[≠] (0:ℂ)).limUnder f with hc
  set h : ℂ → ℂ := Function.update f 0 c with hh_def
  have hlim : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 c) := by
    refine tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO ?_ hlo
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
      self_mem_nhdsWithin] with z hz hz0
    exact (hdiff z ⟨hz, hz0⟩).differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩)
  -- real part of c vanishes
  have hre0 : c.re = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using (ne_of_gt hx)
    have h1 : Tendsto (fun x : ℝ => (f (x : ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 c.re) :=
      (Complex.continuous_re.tendsto c).comp (hlim.comp hT)
    have h2 : (fun x : ℝ => (f (x : ℂ)).re) =ᶠ[𝓝[>] (0:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hr, self_mem_nhdsWithin] with x hx hx0
      have hxpos : 0 < x := hx0
      have hxr : |x| < r := by rw [abs_of_pos hxpos]; exact hx.2
      have := re_gradC_mul u (x : ℂ) 1
      rw [mul_one] at this
      have hz : fderiv ℝ u (x : ℂ) 1 = 0 := fderiv_one_eq_zero_of_real hh h0 hxpos.ne' hxr
      simp only [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [this, hz, mul_zero]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)
  -- imaginary part of c vanishes (circulation)
  have him0 : c.im = 0 := by
    set s₀ : ℝ := r / 2 with hs₀
    have hs₀pos : 0 < s₀ := by positivity
    have hs₀r : s₀ < r := by linarith
    have hupd' : DifferentiableOn ℂ h (ball 0 r) := hupd
    have hcl : ContinuousOn h (closedBall 0 s₀) :=
      hupd'.continuousOn.mono ((closedBall_subset_ball hs₀r))
    have hcirc := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (R := s₀) (c := 0) (w := 0) (f := h) (s := ∅) countable_empty (mem_ball_self hs₀pos) hcl
      (fun x hx => (hupd'.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball hs₀r.le hx.1))))
    have hsph : EqOn (fun z => (z - 0)⁻¹ • h z) (fun z => gradC u z) (sphere 0 s₀) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro hzz; rw [hzz] at hz; simp [abs_of_pos hs₀pos] at hz; linarith
      simp only [hh_def, Function.update_of_ne hz0, hf, sub_zero, smul_eq_mul]
      field_simp
    have hcirc2 : ∮ z in C(0, s₀), gradC u z = (2 * ↑Real.pi * I) • h 0 := by
      rw [← hcirc]
      exact (circleIntegral.integral_congr hs₀pos.le hsph).symm
    have hharm : HarmonicOnNhd u (sphere 0 s₀) := by
      refine hh.mono ?_
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; linarith
      · intro hzz; rw [mem_singleton_iff] at hzz; rw [hzz] at hz; simp at hz; linarith
    have hre := re_circleIntegral_gradC hs₀pos hharm
    rw [hcirc2] at hre
    simp only [hh_def, Function.update_self, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at hre
    have h2 : Real.pi * c.im = 0 := by
      ring_nf at hre
      linarith [hre]
    exact (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
  have hc0 : c = 0 := Complex.ext hre0 him0
  have hupd' : DifferentiableOn ℂ h (ball 0 r) := hupd
  have hcont : ContinuousAt (dslope h 0) 0 :=
    continuousAt_dslope_same.2 (hupd'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), ‖dslope h 0 z‖ < ‖dslope h 0 0‖ + 1 := by
    have := hcont.norm
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r₂ r, lt_min hr₂ hr, min_le_right _ _, ‖dslope h 0 0‖ + 1, ?_⟩
  intro z hz0 hz
  have hz0' : z ≠ 0 := norm_pos_iff.1 hz0
  have h1 : dslope h 0 z = gradC u z := by
    rw [dslope_of_ne _ hz0', slope_def_module]
    simp only [hh_def, Function.update_of_ne hz0', hf, hc0, Function.update_self, sub_zero, smul_eq_mul]
    field_simp
  rw [← norm_gradC, ← h1]
  refine (hball₂ (y := z) ?_).le
  rw [dist_zero_right]
  exact lt_of_lt_of_le hz (min_le_left _ _)

theorem tendsto_zero_of_norm_fderiv_bdd {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    (L : ℝ) (hL : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → ‖fderiv ℝ u z‖ ≤ L) :
    Tendsto u (𝓝[≠] 0) (𝓝 0) := by
  -- |u z| ≤ 2 |L| ‖z‖
  have key : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → |u z| ≤ 2 * |L| * ‖z‖ := by
    intro z hz0 hzr
    by_cases hneg : z.im = 0 ∧ z.re < 0
    · have hzreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hneg.1]
      have : |z.re| < r := by
        have : ‖z‖ = |z.re| := by rw [hzreal]; simp
        rw [← this]; exact hzr
      have hne : z.re ≠ 0 := hneg.2.ne
      have := h0 z.re hne this
      rw [← hzreal] at this
      rw [this]; simp; positivity
    · set a : ℂ := ((‖z‖ : ℝ) : ℂ) with ha
      have hanorm : ‖a‖ = ‖z‖ := by simp [ha]
      have hane : a ≠ 0 := by
        intro h; rw [h] at hanorm; simp at hanorm; linarith
      have hSsub : segment ℝ a z ⊆ closedBall 0 ‖z‖ :=
        (convex_closedBall (0 : ℂ) ‖z‖).segment_subset (by simp [hanorm]) (by simp)
      have hSmem : ∀ w ∈ segment ℝ a z, 0 < ‖w‖ ∧ ‖w‖ < r := by
        intro w hw
        refine ⟨norm_pos_iff.2 ?_, ?_⟩
        · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
          intro hw0
          have him' : t * z.im = 0 := by
            have := congrArg Complex.im hw0
            simpa [ha] using this
          have hre' : s * ‖z‖ + t * z.re = 0 := by
            have := congrArg Complex.re hw0
            simpa [ha] using this
          rcases mul_eq_zero.1 him' with ht0 | hzim
          · have hs1 : s = 1 := by linarith
            rw [ht0, hs1] at hre'
            linarith
          · have hzre : 0 ≤ z.re := by
              by_contra hlt
              exact hneg ⟨hzim, not_le.1 hlt⟩
            have hnz : ‖z‖ = z.re := by
              have : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzim]
              conv_lhs => rw [this]
              simp [abs_of_nonneg hzre]
            rw [hnz] at hre' hz0
            have : z.re = 0 := by nlinarith
            linarith
        · exact lt_of_le_of_lt (by simpa using mem_closedBall_zero_iff.1 (hSsub hw)) hzr
      have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u) (C := |L|)
        (s := segment ℝ a z) (x := a) (y := z)
        (fun w hw => (hh w ⟨mem_ball_zero_iff.2 (hSmem w hw).2, by
            intro hh0; rw [mem_singleton_iff] at hh0; have := (hSmem w hw).1; rw [hh0] at this; simp at this⟩).1.differentiableAt (by norm_num))
        (fun w hw => (hL w (hSmem w hw).1 (hSmem w hw).2).trans (le_abs_self L))
        (convex_segment a z) (left_mem_segment ℝ a z) (right_mem_segment ℝ a z)
      have hua : u a = 0 := by
        have := h0 ‖z‖ hz0.ne' (by rw [abs_of_pos hz0]; exact hzr)
        simpa [ha] using this
      rw [hua, sub_zero, Real.norm_eq_abs] at hbound
      calc |u z| ≤ |L| * ‖z - a‖ := by simpa using hbound
        _ ≤ |L| * (‖z‖ + ‖a‖) := by gcongr; exact norm_sub_le _ _
        _ = 2 * |L| * ‖z‖ := by rw [hanorm]; ring
  refine squeeze_zero_norm' (a := fun z : ℂ => 2 * |L| * ‖z‖) ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hr) : ball (0:ℂ) r ∈ 𝓝 0), self_mem_nhdsWithin] with z hz hz0
    rw [Real.norm_eq_abs]
    exact key z (norm_pos_iff.2 hz0) (by simpa using hz)
  · have : Tendsto (fun z : ℂ => 2 * |L| * ‖z‖) (𝓝 (0:ℂ)) (𝓝 (2 * |L| * ‖(0:ℂ)‖)) := by
      exact (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

noncomputable def poissonExt (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  ∫ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)

theorem integrable_poissonKernel1 : Integrable (fun s : ℝ => Real.pi⁻¹ * (1 + s ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.const_mul _

theorem integral_poissonKernel1 : ∫ s : ℝ, Real.pi⁻¹ * (1 + s ^ 2)⁻¹ = 1 := by
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_pos.ne'

theorem continuous_poissonExt {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ t, |g t| ≤ M) :
    Continuous (poissonExt g) := by
  unfold poissonExt
  refine continuous_of_dominated (bound := fun s => M * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹)) ?_ ?_ ?_ ?_
  · intro z
    exact (by fun_prop (disch := intro x; positivity) : Continuous fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  · exact integrable_poissonKernel1.const_mul _
  · refine Eventually.of_forall fun s => ?_
    fun_prop

theorem poissonExt_ofReal (g : ℝ → ℝ) (x : ℝ) : poissonExt g x = g x := by
  unfold poissonExt
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [integral_mul_const, integral_poissonKernel1, one_mul]

theorem abs_poissonExt_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |g t| ≤ M) (hg : Continuous g) (z : ℂ) :
    |poissonExt g z| ≤ M := by
  unfold poissonExt
  have hint : Integrable (fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)) := by
    refine Integrable.mono' (integrable_poissonKernel1.const_mul M) ?_ ?_
    · exact (by fun_prop (disch := intro x; positivity) : Continuous fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  calc |∫ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)|
      ≤ ∫ s : ℝ, |(Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s))
    _ ≤ ∫ s : ℝ, M * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) := by
        refine integral_mono hint.abs (integrable_poissonKernel1.const_mul M) fun s => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    _ = M := by rw [integral_const_mul, integral_poissonKernel1, mul_one]

theorem poissonExt_eq_kernel (g : ℝ → ℝ) (z : ℂ) (hy : 0 < z.im) :
    poissonExt g z = ∫ t : ℝ, (Real.pi⁻¹ * z.im / ((t - z.re) ^ 2 + z.im ^ 2)) * g t := by
  unfold poissonExt
  set x := z.re
  set y := z.im
  have h1 : ∀ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (x + y * s)
      = (fun u : ℝ => (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) * y) (y * s) := by
    intro s
    have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
    simp only [this]
    field_simp
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left (fun u : ℝ => (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) * y) y]
  have h2 : ∫ t : ℝ, (Real.pi⁻¹ * y / ((t - x) ^ 2 + y ^ 2)) * g t
      = ∫ u : ℝ, (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) := by
    rw [← integral_add_left_eq_self (μ := volume) (fun t : ℝ => (Real.pi⁻¹ * y / ((t - x) ^ 2 + y ^ 2)) * g t) x]
    simp
  rw [h2, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [abs_of_pos (inv_pos.2 hy)]
  field_simp

/-- Cauchy-type transform -/
noncomputable def cauchyTr (g : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ t : ℝ, ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ))

theorem norm_sub_ofReal_ge {w : ℂ} {t : ℝ} : |w.im| ≤ ‖w - (t : ℂ)‖ := by
  simpa using Complex.abs_im_le_norm (w - (t : ℂ))

theorem hasDerivAt_cauchyTr {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cauchyTr g)
      (∫ t : ℝ, -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ)) ^ 2)) z := by
  set d : ℝ := z.im / 2 with hd
  have hdpos : 0 < d := by positivity
  have hball : ∀ w ∈ ball z d, d ≤ |w.im| := by
    intro w hw
    have : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
    rw [mem_ball_iff_norm] at hw
    have h1 : z.im - d ≤ w.im := by
      have := abs_le.1 (this.trans hw.le); linarith [this.1]
    rw [abs_of_pos (by linarith)]
    linarith
  have hlow : ∀ w ∈ ball z d, ∀ t : ℝ, d ≤ ‖w - (t : ℂ)‖ := fun w hw t =>
    (hball w hw).trans norm_sub_ofReal_ge
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ)))
    (F' := fun (w : ℂ) (t : ℝ) => -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ)) ^ 2))
    (bound := fun t => Real.pi⁻¹ * |g t| / d ^ 2) (s := ball z d) (ball_mem_nhds z hdpos)
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun w => ?_
    exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ))).aestronglyMeasurable
  · -- integrable at z
    refine Integrable.mono' ((hg.norm.const_mul (Real.pi⁻¹)).div_const d) ?_ ?_
    · exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have h1 := hlow z (mem_ball_self hdpos) t
      have h2 : 0 < ‖z - (t : ℂ)‖ := lt_of_lt_of_le hdpos h1
      rw [norm_div, norm_mul, norm_mul]
      simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [div_le_div_iff₀ h2 hdpos]
      gcongr
  · exact (by fun_prop : Measurable fun t : ℝ => -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ)) ^ 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun t w hw => ?_
    have h1 := hlow w hw t
    have h2 : 0 < ‖w - (t : ℂ)‖ := lt_of_lt_of_le hdpos h1
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow]
    simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        abs_of_pos Real.pi_pos]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    gcongr
  · exact (hg.norm.const_mul (Real.pi⁻¹)).div_const _
  · refine Eventually.of_forall fun t w hw => ?_
    have h1 := hlow w hw t
    have h2 : w - (t : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hdpos h1)
    have := (hasDerivAt_const w (((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)))).div ((hasDerivAt_id w).sub_const (t : ℂ)) h2
    simp only [Pi.div_def, id] at this
    exact this.congr_deriv (by simp [neg_div])

theorem integrable_cauchy_integrand {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ))) := by
  refine Integrable.mono' ((hg.norm.const_mul (Real.pi⁻¹)).div_const z.im) ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    have h1 : z.im ≤ ‖z - (t : ℂ)‖ := by
      have := norm_sub_ofReal_ge (w := z) (t := t)
      rwa [abs_of_pos hz] at this
    rw [norm_div, norm_mul, norm_mul]
    simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
      abs_of_pos Real.pi_pos]
    rw [div_le_div_iff₀ (lt_of_lt_of_le hz h1) hz]
    gcongr

theorem re_cauchyTr_eq {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g) {z : ℂ} (hz : 0 < z.im) :
    (cauchyTr g z).re = poissonExt g z := by
  rw [poissonExt_eq_kernel g z hz, cauchyTr]
  have := integral_re (𝕜 := ℂ) (integrable_cauchy_integrand hg hgm hz)
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [Complex.div_re]
  have : Complex.normSq (z - (t : ℂ)) = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [this]
  simp [mul_comm]
  ring

theorem harmonicOnNhd_poissonExt {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    HarmonicOnNhd (poissonExt g) {z : ℂ | 0 < z.im} := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hs
  intro z hz
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (cauchyTr g) {z : ℂ | 0 < z.im} := fun w hw =>
    (hasDerivAt_cauchyTr hgi hg hw).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (cauchyTr g) z := hdiff.analyticAt (hopen.mem_nhds hz)
  have h1 := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact re_cauchyTr_eq hgi hg hw

theorem norm_fderiv_poissonExt_le {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (poissonExt g) (I * y)‖ ≤ Real.pi⁻¹ * ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hs
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz : 0 < (I * (y : ℂ)).im := by simpa using hy
  have heq : poissonExt g =ᶠ[𝓝 (I * (y : ℂ))] fun w => (cauchyTr g w).re := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (re_cauchyTr_eq hgi hg hw).symm
  have hd := hasDerivAt_cauchyTr hgi hg hz
  rw [heq.fderiv_eq, norm_fderiv_re_eq_norm_deriv _ _ hd.differentiableAt, hd.deriv]
  calc ‖∫ t : ℝ, -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (I * (y : ℂ) - (t : ℂ)) ^ 2)‖
      ≤ ∫ t : ℝ, ‖-(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (I * (y : ℂ) - (t : ℂ)) ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, Real.pi⁻¹ * (|g t| / (t ^ 2 + y ^ 2)) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        have hn : ‖I * (y : ℂ) - (t : ℂ)‖ ^ 2 = t ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, hn]
        simp [abs_of_pos Real.pi_pos, mul_div_assoc]
    _ = Real.pi⁻¹ * ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) := integral_const_mul _ _

noncomputable def rpowKernelConst (ξ : ℝ) : ℝ := ∫ s : ℝ, |s| ^ ξ / (1 + s ^ 2)

theorem integrable_rpow_div_one_add_sq {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun s : ℝ => |s| ^ ξ / (1 + s ^ 2)) := by
  have hr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < 2 - ξ := by simp; linarith [hξ.2]
  refine Integrable.mono' ((integrable_one_add_norm (μ := volume) hr).const_mul 2) ?_ ?_
  · exact (((Real.continuous_rpow_const hξ.1.le).comp continuous_abs).div (by fun_prop)
      (fun s => by positivity)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    have h1 : (1 + ‖s‖) ^ (-(2 - ξ)) = (1 + |s|) ^ ξ / (1 + |s|) ^ 2 := by
      rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_sub (by positivity)]
      simp only [Real.rpow_two]
      field_simp
    rw [h1, Real.norm_of_nonneg (by positivity)]
    have h2 : |s| ^ ξ ≤ (1 + |s|) ^ ξ := Real.rpow_le_rpow (abs_nonneg s) (by linarith) hξ.1.le
    have h3 : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by
      nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    rw [div_le_iff₀ (by positivity)]
    calc |s| ^ ξ ≤ (1 + |s|) ^ ξ := h2
      _ = (1 + |s|) ^ ξ / (1 + |s|) ^ 2 * (1 + |s|) ^ 2 := by field_simp
      _ ≤ (1 + |s|) ^ ξ / (1 + |s|) ^ 2 * (2 * (1 + s ^ 2)) := by gcongr
      _ = 2 * ((1 + |s|) ^ ξ / (1 + |s|) ^ 2) * (1 + s ^ 2) := by ring

theorem integral_rpow_div_sq_add {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, |t| ^ ξ / (t ^ 2 + y ^ 2) = y ^ (ξ - 1) * rpowKernelConst ξ := by
  have h := Measure.integral_comp_mul_left (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) y
  have h2 : ∀ s : ℝ, |y * s| ^ ξ / ((y * s) ^ 2 + y ^ 2) = y ^ (ξ - 2) * (|s| ^ ξ / (1 + s ^ 2)) := by
    intro s
    rw [abs_mul, abs_of_pos hy, Real.mul_rpow hy.le (abs_nonneg s), Real.rpow_sub hy]
    have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
    rw [this]
    simp only [Real.rpow_two]
    field_simp
  simp_rw [h2] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hy), smul_eq_mul] at h
  have h3 : ∫ t : ℝ, |t| ^ ξ / (t ^ 2 + y ^ 2) = y * (y ^ (ξ - 2) * rpowKernelConst ξ) := by
    rw [rpowKernelConst]
    have := h
    field_simp at this ⊢
    linarith
  rw [h3, show ξ - 1 = (ξ - 2) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  ring

noncomputable def oddReflect (u : ℂ → ℝ) (z : ℂ) : ℝ := if 0 ≤ z.im then u z else -u (conj z)



section
variable {U : Set ℂ} {u : ℂ → ℝ}

theorem oddReflect_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : oddReflect u z = u z := by
  simp [oddReflect, hz]

theorem oddReflect_of_im_neg {z : ℂ} (hz : z.im < 0) : oddReflect u z = -u (conj z) := by
  simp [oddReflect, not_le.2 hz]

theorem oddReflect_conj (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) {z : ℂ} (hz : z ∈ U) :
    oddReflect u (conj z) = - oddReflect u z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [oddReflect_of_im_neg h, oddReflect_of_im_nonneg (by simp [h.le] : 0 ≤ (conj z).im)]; simp
  · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    have : conj z = z := by rw [Complex.conj_eq_iff_im]; exact h
    rw [this, oddReflect_of_im_nonneg h.ge, hz']
    simp [h0 z.re (hz' ▸ hz)]
  · rw [oddReflect_of_im_neg (by simp [h] : (conj z).im < 0), oddReflect_of_im_nonneg h.le]; simp

theorem continuousOn_oddReflect (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) :
    ContinuousOn (oddReflect u) U := by
  intro z hz
  have hUn : U ∈ 𝓝 z := hU.mem_nhds hz
  -- upper closed half
  have hup : ContinuousWithinAt (oddReflect u) {w | 0 ≤ w.im} z := by
    by_cases hzi : 0 ≤ z.im
    · have h1 : ContinuousWithinAt u {w | w ∈ U ∧ 0 ≤ w.im} z := hc z ⟨hz, hzi⟩
      have h2 : ContinuousWithinAt u {w | 0 ≤ w.im} z := by
        refine h1.mono_of_mem_nhdsWithin ?_
        have := inter_mem_nhdsWithin {w : ℂ | 0 ≤ w.im} hUn
        filter_upwards [this] with w hw using ⟨hw.2, hw.1⟩
      exact h2.congr (fun w hw => oddReflect_of_im_nonneg hw) (oddReflect_of_im_nonneg hzi)
    · refine continuousWithinAt_of_notMem_closure ?_
      rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq]
      simpa using hzi
  have hlow : ContinuousWithinAt (oddReflect u) {w | w.im ≤ 0} z := by
    by_cases hzi : z.im ≤ 0
    · have hcz : conj z ∈ {w | w ∈ U ∧ 0 ≤ w.im} := ⟨hsymm z hz, by simpa using hzi⟩
      have h1 : ContinuousWithinAt (fun w => -u (conj w)) {w | w ∈ U ∧ w.im ≤ 0} z :=
        (hc (conj z) hcz).neg.comp (Complex.continuous_conj.continuousWithinAt)
          (fun w hw => ⟨hsymm w hw.1, by simpa using hw.2⟩)
      have h2 : ContinuousWithinAt (fun w => -u (conj w)) {w | w.im ≤ 0} z := by
        refine h1.mono_of_mem_nhdsWithin ?_
        have := inter_mem_nhdsWithin {w : ℂ | w.im ≤ 0} hUn
        filter_upwards [this] with w hw using ⟨hw.2, hw.1⟩
      have hval : ∀ w ∈ U, w.im ≤ 0 → oddReflect u w = -u (conj w) := by
        intro w hwU hwi
        rcases hwi.lt_or_eq with h | h
        · exact oddReflect_of_im_neg h
        · have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [h]
          have hcw : conj w = w := by rw [Complex.conj_eq_iff_im]; exact h
          rw [hcw, oddReflect_of_im_nonneg h.ge, hw']
          simp [h0 w.re (hw' ▸ hwU)]
      refine h2.congr_of_eventuallyEq ?_ (hval z hz hzi)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hUn] with w hw1 hw2
      exact hval w hw2 hw1
    · refine continuousWithinAt_of_notMem_closure ?_
      rw [(isClosed_le Complex.continuous_im continuous_const).closure_eq]
      simpa using hzi
  have : ContinuousWithinAt (oddReflect u) ({w | 0 ≤ w.im} ∪ {w | w.im ≤ 0}) z := hup.union hlow
  have huniv : ({w : ℂ | 0 ≤ w.im} ∪ {w | w.im ≤ 0}) = univ := by
    ext w; simp [le_total]
  rw [huniv, continuousWithinAt_univ] at this
  exact this.continuousWithinAt


theorem harmonicAt_oddReflect_axis (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hh : HarmonicOnNhd u {z | z ∈ U ∧ 0 < z.im})
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0)
    (t0 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hcb : closedBall (t0 : ℂ) ρ ⊆ U) :
    HarmonicAt (oddReflect u) (t0 : ℂ) := by
  set c : ℂ := (t0 : ℂ) with hcdef
  set ũ : ℂ → ℝ := oddReflect u with hũ
  have hcont : ContinuousOn ũ (closedBall c ρ) :=
    (continuousOn_oddReflect hU hsymm hc h0).mono hcb
  have hconjc : conj c = c := by simp [hcdef]
  have hconj_ball : ∀ w, w ∈ ball c ρ → conj w ∈ ball c ρ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  have hconj_sph : ∀ w, w ∈ sphere c ρ → conj w ∈ sphere c ρ := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  have hodd : ∀ w ∈ closedBall c ρ, ũ (conj w) = - ũ w := fun w hw =>
    oddReflect_conj h0 (hcb hw)
  set P : ℂ → ℝ := diskPoisson c ρ ũ with hP
  have hsphc : ContinuousOn ũ (sphere c ρ) := hcont.mono sphere_subset_closedBall
  have hPh : HarmonicOnNhd P (ball c ρ) := harmonicOnNhd_diskPoisson hρ hsphc
  have hPt : ∀ z0 ∈ sphere c ρ, Tendsto P (𝓝[ball c ρ] z0) (𝓝 (ũ z0)) := fun z0 hz0 =>
    tendsto_diskPoisson hρ hsphc hz0
  classical
  set Ph : ℂ → ℝ := fun w => if w ∈ ball c ρ then P w else ũ w with hPh_def
  have hPh_ball : ∀ w ∈ ball c ρ, Ph w = P w := fun w hw => by
    by_cases hh' : w ∈ ball c ρ
    · simp only [hPh_def]; split_ifs; rfl
    · exact absurd hw hh'
  have hnotball : ∀ w ∈ sphere c ρ, w ∉ ball c ρ := fun w hw hb => by
    rw [mem_ball] at hb; rw [mem_sphere] at hw; linarith
  have hPh_sph : ∀ w ∈ sphere c ρ, Ph w = ũ w := fun w hw => by
    simp only [hPh_def]; split_ifs with h; · exact absurd h (hnotball w hw)
    · rfl
  -- continuity of Ph on the closed ball
  have hPhc : ContinuousOn Ph (closedBall c ρ) := by
    intro z hz
    rcases (mem_closedBall.1 hz).lt_or_eq with hzb | hzs
    · have hzb' : z ∈ ball c ρ := mem_ball.2 hzb
      have h1 : ContinuousAt P z := (hPh z hzb').1.continuousAt
      have h2 : Ph =ᶠ[𝓝 z] P := by
        filter_upwards [isOpen_ball.mem_nhds hzb'] with w hw using hPh_ball w hw
      exact (h1.congr h2.symm).continuousWithinAt
    · have hzs' : z ∈ sphere c ρ := mem_sphere.2 hzs
      have hcb_eq : closedBall c ρ = ball c ρ ∪ sphere c ρ := by
        rw [← Metric.ball_union_sphere]
      rw [ContinuousWithinAt, hcb_eq, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · rw [hPh_sph z hzs']
        refine (hPt z hzs').congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (hPh_ball w hw).symm
      · rw [hPh_sph z hzs']
        have : ContinuousWithinAt ũ (sphere c ρ) z := hsphc z hzs'
        refine this.tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (hPh_sph w hw).symm
  -- oddness of P via the maximum principle applied to E = Ph + Ph ∘ conj
  have hclosure : closure (ball c ρ) = closedBall c ρ := closure_ball c hρ.ne'
  have hfront : frontier (ball c ρ) = sphere c ρ := frontier_ball c hρ.ne'
  have hconj_cb : ∀ w, w ∈ closedBall c ρ → conj w ∈ closedBall c ρ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  set E : ℂ → ℝ := fun w => Ph w + Ph (conj w) with hE
  have hEc : ContinuousOn E (closure (ball c ρ)) := by
    rw [hclosure]
    exact hPhc.add (hPhc.comp Complex.continuous_conj.continuousOn hconj_cb)
  have hEh : HarmonicOnNhd E (ball c ρ) := by
    intro w hw
    have h1 : HarmonicAt Ph w := by
      refine (harmonicAt_congr_nhds ?_).2 (hPh w hw)
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv using hPh_ball v hv
    have h2 : HarmonicAt (fun v => Ph (conj v)) w := by
      have hcw := hconj_ball w hw
      have h1' : HarmonicAt Ph (conj w) := by
        refine (harmonicAt_congr_nhds ?_).2 (hPh _ hcw)
        filter_upwards [isOpen_ball.mem_nhds hcw] with v hv using hPh_ball v hv
      exact harmonicAt_comp_conj h1'
    exact h1.add h2
  have hEsph : ∀ z ∈ sphere c ρ, E z = 0 := by
    intro z hz
    have hzc : z ∈ closedBall c ρ := sphere_subset_closedBall hz
    simp only [hE]
    rw [hPh_sph z hz, hPh_sph _ (hconj_sph z hz), hodd z hzc]; ring
  have hEle : ∀ w ∈ ball c ρ, E w ≤ 0 := by
    intro w hw
    refine harmonic_le_of_frontier_le isOpen_ball Metric.isBounded_ball hEh hEc (M := 0)
      (fun z hz => by rw [hfront] at hz; exact (hEsph z hz).le) w (subset_closure hw)
  have hEge : ∀ w ∈ ball c ρ, 0 ≤ E w := by
    intro w hw
    have hEh' : HarmonicOnNhd (fun v => - E v) (ball c ρ) := hEh.neg
    have := harmonic_le_of_frontier_le isOpen_ball Metric.isBounded_ball hEh' hEc.neg (M := 0)
      (fun z hz => by rw [hfront] at hz; simp [hEsph z hz]) w (subset_closure hw)
    linarith
  have hPodd : ∀ w ∈ ball c ρ, P (conj w) = - P w := by
    intro w hw
    have h1 := hEle w hw
    have h2 := hEge w hw
    have : E w = 0 := le_antisymm h1 h2
    simp only [hE, hPh_ball w hw, hPh_ball _ (hconj_ball w hw)] at this
    linarith
  have hPreal : ∀ w ∈ ball c ρ, w.im = 0 → P w = 0 := by
    intro w hw hwi
    have : conj w = w := by rw [Complex.conj_eq_iff_im]; exact hwi
    have h := hPodd w hw
    rw [this] at h
    linarith
  -- comparison on the open upper half ball
  set Ω : Set ℂ := ball c ρ ∩ {w | 0 < w.im} with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hΩb : Bornology.IsBounded Ω := Metric.isBounded_ball.subset inter_subset_left
  have hΩcl : closure Ω ⊆ closedBall c ρ ∩ {w | 0 ≤ w.im} := by
    refine closure_minimal ?_ ((isClosed_closedBall).inter (isClosed_le continuous_const Complex.continuous_im))
    intro w hw
    exact ⟨ball_subset_closedBall hw.1, le_of_lt (show 0 < w.im from hw.2)⟩
  set D : ℂ → ℝ := fun w => ũ w - Ph w with hD
  have hDc : ContinuousOn D (closure Ω) :=
    (hcont.sub hPhc).mono (fun w hw => (hΩcl hw).1)
  have hDh : HarmonicOnNhd D Ω := by
    intro w hw
    have hwU : w ∈ U := hcb (ball_subset_closedBall hw.1)
    have h1 : HarmonicAt ũ w := by
      have hu' : HarmonicAt u w := hh w ⟨hwU, hw.2⟩
      refine (harmonicAt_congr_nhds ?_).2 hu'
      filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hw.2] with v hv
      exact oddReflect_of_im_nonneg (le_of_lt hv)
    have h2 : HarmonicAt Ph w := by
      refine (harmonicAt_congr_nhds ?_).2 (hPh w hw.1)
      filter_upwards [isOpen_ball.mem_nhds hw.1] with v hv using hPh_ball v hv
    exact h1.sub h2
  have hDzero : ∀ z ∈ frontier Ω, D z = 0 := by
    intro z hz
    have hzcl : z ∈ closure Ω := hz.1
    have hzin : z ∉ Ω := by
      intro hzΩ; exact hz.2 (by rw [hΩo.interior_eq]; exact hzΩ)
    obtain ⟨hz1, hz2⟩ := hΩcl hzcl
    by_cases hzs : z ∈ sphere c ρ
    · simp only [hD, hPh_sph z hzs]; ring
    · have hzb : z ∈ ball c ρ := by
        rw [mem_ball]; rw [mem_closedBall] at hz1
        exact lt_of_le_of_ne hz1 (fun h => hzs (mem_sphere.2 h))
      have hzi : z.im = 0 := by
        by_contra hne
        exact hzin ⟨hzb, lt_of_le_of_ne hz2 (Ne.symm hne)⟩
      have hzreal : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzi]
      have hzU : z ∈ U := hcb hz1
      have hũz : ũ z = 0 := by
        rw [hũ, oddReflect_of_im_nonneg hz2, hzreal]
        exact h0 z.re (hzreal ▸ hzU)
      simp only [hD, hPh_ball z hzb, hũz, hPreal z hzb hzi]; ring
  have hDle : ∀ w ∈ Ω, D w ≤ 0 := fun w hw =>
    harmonic_le_of_frontier_le hΩo hΩb hDh hDc (M := 0) (fun z hz => (hDzero z hz).le) w (subset_closure hw)
  have hDge : ∀ w ∈ Ω, 0 ≤ D w := fun w hw => by
    have := harmonic_le_of_frontier_le hΩo hΩb hDh.neg hDc.neg (M := 0)
      (fun z hz => by simp [hDzero z hz]) w (subset_closure hw)
    simp only [Pi.neg_apply] at this
    linarith
  have hupper : ∀ w ∈ Ω, ũ w = P w := by
    intro w hw
    have h1 := hDle w hw
    have h2 := hDge w hw
    have : D w = 0 := le_antisymm h1 h2
    simp only [hD, hPh_ball w hw.1] at this
    linarith
  have hall : ∀ w ∈ ball c ρ, ũ w = P w := by
    intro w hw
    have hwU : w ∈ U := hcb (ball_subset_closedBall hw)
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hcw : conj w ∈ Ω := ⟨hconj_ball w hw, by simpa using h⟩
      have h1 := hupper _ hcw
      have h2 := oddReflect_conj h0 hwU
      have h3 := hPodd w hw
      rw [← hũ] at h2
      linarith
    · have hwreal : w = ((w.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
      rw [hPreal w hw h, hũ, oddReflect_of_im_nonneg h.ge, hwreal]
      exact h0 w.re (hwreal ▸ hwU)
    · exact hupper w ⟨hw, h⟩
  have hcball : c ∈ ball c ρ := mem_ball_self hρ
  refine (harmonicAt_congr_nhds ?_).2 (hPh c hcball)
  filter_upwards [isOpen_ball.mem_nhds hcball] with v hv using hall v hv

theorem harmonicOnNhd_oddReflect (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hh : HarmonicOnNhd u {z | z ∈ U ∧ 0 < z.im})
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) :
    HarmonicOnNhd (oddReflect u) U := by
  intro z hz
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : HarmonicAt u (conj z) := hh (conj z) ⟨hsymm z hz, by simpa using h⟩
    have h2 : HarmonicAt (fun w => -u (conj w)) z := (harmonicAt_comp_conj h1).neg
    refine (harmonicAt_congr_nhds ?_).2 h2
    filter_upwards [hU.mem_nhds hz, (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h]
      with w _ hw using oddReflect_of_im_neg hw
  · have hzreal : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
    have hcb : closedBall ((z.re : ℝ) : ℂ) (ε / 2) ⊆ U := by
      rw [← hzreal]
      exact (closedBall_subset_ball (by linarith)).trans hball
    rw [hzreal]
    exact harmonicAt_oddReflect_axis hU hsymm hh hc h0 z.re (by positivity) hcb
  · have h1 : HarmonicAt u z := hh z ⟨hz, h⟩
    refine (harmonicAt_congr_nhds ?_).2 h1
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact oddReflect_of_im_nonneg (le_of_lt hw)

end


/-! ### Prop 5.7 assembly -/

def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}
def halfDiskOpen (r₀ : ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

/-- the cut-off extension `S̃` of Step 1 -/
noncomputable def cutoffExt (S : ℂ → ℝ) (r₁ : ℝ) (t : ℝ) : ℝ :=
  S ((max (-r₁) (min r₁ t) : ℝ) : ℂ) * max 0 (min 1 (2 - |t| / r₁))

section Assembly
variable {S : ℂ → ℝ} {r₀ r₁ : ℝ}

theorem cutoffExt_eq_of_abs_le (hr₁ : 0 < r₁) {t : ℝ} (ht : |t| ≤ r₁) :
    cutoffExt S r₁ t = S (t : ℂ) := by
  have h1 : max (-r₁) (min r₁ t) = t := by
    rw [abs_le] at ht
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have h2 : max 0 (min 1 (2 - |t| / r₁)) = 1 := by
    have : |t| / r₁ ≤ 1 := by rw [div_le_one hr₁]; exact ht
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simp [cutoffExt, h1, h2]

theorem cutoffExt_eq_zero (hr₁ : 0 < r₁) {t : ℝ} (ht : 2 * r₁ ≤ |t|) : cutoffExt S r₁ t = 0 := by
  have h2 : max 0 (min 1 (2 - |t| / r₁)) = 0 := by
    have : 2 ≤ |t| / r₁ := by rw [le_div_iff₀ hr₁]; linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  simp [cutoffExt, h2]

theorem continuous_cutoffExt (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀)
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀)) : Continuous (cutoffExt S r₁) := by
  have hcl : Continuous fun t : ℝ => max (-r₁) (min r₁ t) := by fun_prop
  have hmem : ∀ t : ℝ, max (-r₁) (min r₁ t) ∈ Ioo (-r₀) r₀ := by
    intro t
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hr)
  have h1 : Continuous fun t : ℝ => S ((max (-r₁) (min r₁ t) : ℝ) : ℂ) :=
    h2c.comp_continuous hcl hmem
  have h2 : Continuous fun t : ℝ => max 0 (min 1 (2 - |t| / r₁)) := by fun_prop
  exact h1.mul h2

theorem hasCompactSupport_cutoffExt (hr₁ : 0 < r₁) : HasCompactSupport (cutoffExt S r₁) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * r₁)) (b := 2 * r₁)) ?_
  intro t ht
  apply cutoffExt_eq_zero hr₁
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact ht ⟨hlt.1.le, hlt.2.le⟩

theorem abs_cutoffExt_le (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀) {M : ℝ}
    (hM : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M) (t : ℝ) : |cutoffExt S r₁ t| ≤ M := by
  have hmem : max (-r₁) (min r₁ t) ∈ Ioo (-r₀) r₀ := by
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hr)
  have h1 := hM _ hmem
  have h0 : 0 ≤ max 0 (min 1 (2 - |t| / r₁)) := le_max_left _ _
  have h2 : max 0 (min 1 (2 - |t| / r₁)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold cutoffExt
  rw [abs_mul, abs_of_nonneg h0]
  calc |S ((max (-r₁) (min r₁ t) : ℝ) : ℂ)| * max 0 (min 1 (2 - |t| / r₁))
      ≤ |S ((max (-r₁) (min r₁ t) : ℝ) : ℂ)| * 1 := by gcongr
    _ ≤ M := by rw [mul_one]; exact h1

theorem abs_cutoffExt_le_rpow (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀) {M C ξ : ℝ}
    (hξ : 0 < ξ) (hM : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (hC : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |cutoffExt S r₁ t| ≤ C₀ * |t| ^ ξ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hr₀⟩)
  refine ⟨max C (M * r₁ ^ (-ξ)), le_max_of_le_right (by positivity), fun t => ?_⟩
  by_cases ht : |t| ≤ r₁
  · rw [cutoffExt_eq_of_abs_le hr₁ ht]
    have := hC t ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · rw [not_le] at ht
    have h1 := abs_cutoffExt_le hr₀ hr₁ hr hM t
    refine h1.trans ?_
    have h2 : r₁ ^ ξ ≤ |t| ^ ξ := Real.rpow_le_rpow hr₁.le ht.le hξ.le
    calc M = M * r₁ ^ (-ξ) * r₁ ^ ξ := by
          rw [mul_assoc, ← Real.rpow_add hr₁]; simp
      _ ≤ M * r₁ ^ (-ξ) * |t| ^ ξ := by gcongr
      _ ≤ max C (M * r₁ ^ (-ξ)) * |t| ^ ξ := by
          gcongr; exact le_max_right _ _

theorem halfDiskPunctured_subset_ne (r : ℝ) : halfDiskPunctured r ⊆ {0}ᶜ := by
  intro z hz h
  have := hz.2.1
  rw [mem_singleton_iff.1 h] at this
  simp at this

theorem tendsto_norm_inv_atTop_nhdsNE : Tendsto (fun z : ℂ => ‖‖z‖⁻¹‖) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun z : ℂ => ‖z‖⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine h1.congr' ?_
  filter_upwards with z
  rw [norm_inv, norm_norm]

theorem prop57_remainder (hr₀ : 0 < r₀)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀)) (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ∃ r₂ L : ℝ, 0 < r₂ ∧ r₂ ≤ r₀ / 2 ∧
      Tendsto (fun z => S z - poissonExt (cutoffExt S (r₀ / 2)) z) (𝓝[halfDiskPunctured r₀] 0) (𝓝 0) ∧
      ∀ y : ℝ, 0 < y → y < r₂ →
        ‖fderiv ℝ (fun z => S z - poissonExt (cutoffExt S (r₀ / 2)) z) (I * y)‖ ≤ L := by
  obtain ⟨M, hM⟩ := h2b
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgs : HasCompactSupport g := hasCompactSupport_cutoffExt hr₁
  have hgb : ∀ t, |g t| ≤ M := abs_cutoffExt_le hr₀ hr₁ hr hM
  set Hc : ℂ → ℝ := poissonExt g with hHc
  have hHcc : Continuous Hc := continuous_poissonExt hgc hgb
  have hHch : HarmonicOnNhd Hc {z | 0 < z.im} := harmonicOnNhd_poissonExt hgc hgs
  have hHcb : ∀ z, |Hc z| ≤ M := abs_poissonExt_le hgb hgc
  set R : ℂ → ℝ := fun z => S z - Hc z with hR
  set U : Set ℂ := ball 0 r₁ \ {0} with hU
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hnorm_conj : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := fun z => Complex.norm_conj z
  have hsymm : ∀ z ∈ U, conj z ∈ U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hnorm_conj]; exact mem_ball_zero_iff.1 hz.1
    · intro h
      apply hz.2
      rw [mem_singleton_iff] at h ⊢
      simpa using congrArg conj h
  have hUP : {z | z ∈ U ∧ 0 ≤ z.im} ⊆ halfDiskPunctured r₀ := by
    intro z hz
    refine ⟨hz.2, norm_pos_iff.2 (fun h => hz.1.2 (by simpa using h)), ?_⟩
    have := mem_ball_zero_iff.1 hz.1.1
    linarith
  have hUPo : {z | z ∈ U ∧ 0 < z.im} ⊆ halfDiskOpen r₀ := by
    intro z hz
    refine ⟨hz.2, norm_pos_iff.2 (fun h => hz.1.2 (by simpa using h)), ?_⟩
    have := mem_ball_zero_iff.1 hz.1.1
    linarith
  have hRh : HarmonicOnNhd R {z | z ∈ U ∧ 0 < z.im} := by
    refine (h1h.mono hUPo).sub (hHch.mono ?_)
    exact fun z hz => hz.2
  have hRc : ContinuousOn R {z | z ∈ U ∧ 0 ≤ z.im} :=
    (h1c.mono hUP).sub hHcc.continuousOn
  have hg_eq : ∀ x : ℝ, |x| ≤ r₁ → g x = S (x : ℂ) := fun x hx => cutoffExt_eq_of_abs_le hr₁ hx
  have hR0 : ∀ x : ℝ, (x : ℂ) ∈ U → R x = 0 := by
    intro x hx
    have hxr : |x| < r₁ := by simpa [mem_ball_zero_iff] using hx.1
    have : Hc (x : ℂ) = g x := poissonExt_ofReal g x
    simp only [hR, this, hg_eq x hxr.le, sub_self]
  have hRth : HarmonicOnNhd (oddReflect R) U := harmonicOnNhd_oddReflect hUo hsymm hRh hRc hR0
  -- little-o of R, then of the reflection
  have hHlo : Hc =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹ := by
    have h1 : (fun z => Hc z) =O[𝓝[≠] 0] fun _ => (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun z => by simpa using hHcb z)
    exact h1.trans_isLittleO ((Asymptotics.isLittleO_one_left_iff ℝ).2 tendsto_norm_inv_atTop_nhdsNE)
  have hRlo : R =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ :=
    h3.sub (hHlo.mono (nhdsWithin_mono _ (halfDiskPunctured_subset_ne r₀)))
  have hRtlo : oddReflect R =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 := (Asymptotics.isLittleO_iff.1 hRlo) hε
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 h1
    have hsmall : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < min δ r₀ := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have : (0:ℂ) ∈ ball (0:ℂ) (min δ r₀) := mem_ball_self (lt_min hδ hr₀)
      filter_upwards [isOpen_ball.mem_nhds this] with z hz using by simpa using hz
    filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz0
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzδ : ‖z‖ < δ := lt_of_lt_of_le hz (min_le_left _ _)
    have hzr : ‖z‖ < r₀ := lt_of_lt_of_le hz (min_le_right _ _)
    by_cases him : 0 ≤ z.im
    · rw [oddReflect_of_im_nonneg him]
      exact hδb (by simpa using hzδ) ⟨him, hz0', hzr⟩
    · rw [not_le] at him
      rw [oddReflect_of_im_neg him]
      have hcz : conj z ∈ halfDiskPunctured r₀ := by
        refine ⟨by simp [him.le], by rwa [hnorm_conj], by rwa [hnorm_conj]⟩
      have := hδb (y := conj z) (by rw [dist_zero_right, hnorm_conj]; exact hzδ) hcz
      rw [Real.norm_eq_abs, abs_neg]
      simpa [hnorm_conj] using this
  have hRth' : HarmonicOnNhd (oddReflect R) (ball 0 r₁ \ {0}) := hRth
  have hRt0 : ∀ x : ℝ, x ≠ 0 → |x| < r₁ → oddReflect R x = 0 := by
    intro x hx hxr
    rw [oddReflect_of_im_nonneg (by simp)]
    apply hR0
    exact ⟨by simpa [mem_ball_zero_iff] using hxr, by simpa using hx⟩
  obtain ⟨r₂, hr₂, hr₂r, L, hL⟩ := norm_fderiv_bdd_of_isLittleO hr₁ hRth' hRt0 hRtlo
  have hRth₂ : HarmonicOnNhd (oddReflect R) (ball 0 r₂ \ {0}) :=
    hRth'.mono (diff_subset_diff_left (ball_subset_ball hr₂r))
  have hRt₂0 : ∀ x : ℝ, x ≠ 0 → |x| < r₂ → oddReflect R x = 0 := fun x hx hxr =>
    hRt0 x hx (lt_of_lt_of_le hxr hr₂r)
  have hlim : Tendsto (oddReflect R) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_of_norm_fderiv_bdd hr₂ hRth₂ hRt₂0 L (fun z h1 h2 => hL z h1 h2)
  refine ⟨r₂, L, hr₂, hr₂r, ?_, ?_⟩
  · -- R = reflection on the upper half disc
    refine (hlim.mono_left (nhdsWithin_mono _ (halfDiskPunctured_subset_ne r₀))).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hr₁) : ball (0:ℂ) r₁ ∈ 𝓝 0), self_mem_nhdsWithin] with z hz hzD
    rw [oddReflect_of_im_nonneg hzD.1]
  · intro y hy0 hy
    have hnorm : ‖I * (y : ℂ)‖ = y := by simp [abs_of_pos hy0]
    have heq : (fun z => oddReflect R z) =ᶠ[𝓝 (I * (y : ℂ))] R := by
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hmem : I * (y : ℂ) ∈ {z : ℂ | 0 < z.im} := by simpa using hy0
      filter_upwards [hopen.mem_nhds hmem] with z hz using oddReflect_of_im_nonneg (le_of_lt hz)
    have hfd := heq.fderiv_eq (𝕜 := ℝ)
    show ‖fderiv ℝ R (I * (y : ℂ))‖ ≤ L
    rw [← hfd]
    exact hL _ (by rw [hnorm]; exact hy0) (by rw [hnorm]; exact hy)
theorem rpow_div_mul_eq {ξ y : ℝ} (hy : 0 < y) (s : ℝ) :
    |y * s| ^ ξ / ((y * s) ^ 2 + y ^ 2) = y ^ (ξ - 2) * (|s| ^ ξ / (1 + s ^ 2)) := by
  rw [abs_mul, abs_of_pos hy, Real.mul_rpow hy.le (abs_nonneg s), Real.rpow_sub hy]
  have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
  rw [this]
  simp only [Real.rpow_two]
  field_simp

theorem integrable_rpow_div_sq_add {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) := by
  rw [← integrable_comp_mul_left_iff (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) hy.ne']
  simp_rw [rpow_div_mul_eq hy]
  exact (integrable_rpow_div_one_add_sq hξ).const_mul _

theorem rpowKernelConst_nonneg (ξ : ℝ) : 0 ≤ rpowKernelConst ξ :=
  integral_nonneg fun s => by positivity

/-- Prop 5.7, first part. -/
theorem prop_5_7_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀)) := by
  obtain ⟨r₂, L, hr₂, hr₂r, hT, -⟩ := prop57_remainder hr₀ h1h h1c h2c h2b h3
  obtain ⟨M, hM⟩ := h2b
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgb : ∀ t, |g t| ≤ M := abs_cutoffExt_le hr₀ hr₁ hr hM
  have hHcc : Continuous (poissonExt g) := continuous_poissonExt hgc hgb
  have hH0 : poissonExt g 0 = S 0 := by
    have := poissonExt_ofReal g 0
    simp only [Complex.ofReal_zero] at this
    rw [this, hg, cutoffExt_eq_of_abs_le hr₁ (by simp [hr₁.le])]
    simp
  intro z hz
  rcases hz with rfl | hz
  · rw [continuousWithinAt_insert_self]
    have h1 : Tendsto (fun z => poissonExt g z) (𝓝[halfDiskPunctured r₀] 0) (𝓝 (S 0)) := by
      rw [← hH0]; exact (hHcc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := hT.add h1
    rw [zero_add] at h2
    refine h2.congr (fun z => ?_)
    ring
  · exact (continuousWithinAt_insert (x := z) (y := 0)).2 (h1c z hz)

/-- Prop 5.7, second part. -/
theorem prop_5_7_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1) := by
  obtain ⟨r₂, L, hr₂, hr₂r, -, hL⟩ := prop57_remainder hr₀ h1h h1c h2c h2b h3
  obtain ⟨M, hM⟩ := h2b
  obtain ⟨C₁, hC₁⟩ := h4
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgs : HasCompactSupport g := hasCompactSupport_cutoffExt hr₁
  obtain ⟨C₀, hC₀, hgC⟩ := abs_cutoffExt_le_rpow hr₀ hr₁ hr hξ.1 hM hC₁
  set K := rpowKernelConst ξ with hK
  have hK0 : 0 ≤ K := rpowKernelConst_nonneg ξ
  refine ⟨min r₂ 1, lt_min hr₂ one_pos, (min_le_left _ _).trans (hr₂r.trans (by linarith)),
    |L| + Real.pi⁻¹ * C₀ * K + 1, by positivity, ?_⟩
  intro y hy0 hy
  have hyr₂ : y < r₂ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : y < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hIy : I * (y : ℂ) ∈ halfDiskOpen r₀ := by
    refine ⟨by simpa using hy0, by simp [abs_of_pos hy0, hy0], ?_⟩
    simp [abs_of_pos hy0]; linarith
  -- decomposition of the gradient
  have hSd : DifferentiableAt ℝ S (I * (y : ℂ)) := (h1h _ hIy).1.differentiableAt (by norm_num)
  have hHd : DifferentiableAt ℝ (poissonExt g) (I * (y : ℂ)) := by
    have hz : (I * (y : ℂ)) ∈ {z : ℂ | 0 < z.im} := by simpa using hy0
    exact (harmonicOnNhd_poissonExt hgc hgs _ hz).1.differentiableAt (by norm_num)
  have hdec : fderiv ℝ S (I * (y : ℂ)) =
      fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ)) + fderiv ℝ (poissonExt g) (I * (y : ℂ)) := by
    rw [fderiv_fun_sub hSd hHd]; abel
  have hR := hL y hy0 hyr₂
  have hH := norm_fderiv_poissonExt_le hgc hgs hy0
  -- bound the integral
  have hint : ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) ≤ C₀ * (y ^ (ξ - 1) * K) := by
    have h1 : ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) ≤ ∫ t : ℝ, C₀ * (|t| ^ ξ / (t ^ 2 + y ^ 2)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
        ((integrable_rpow_div_sq_add hξ hy0).const_mul C₀) (Eventually.of_forall fun t => ?_)
      have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
      show |g t| / (t ^ 2 + y ^ 2) ≤ C₀ * (|t| ^ ξ / (t ^ 2 + y ^ 2))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hgC t) hpos.le
    rw [integral_const_mul, integral_rpow_div_sq_add hξ hy0] at h1
    exact h1
  have hyxi : 1 ≤ y ^ (ξ - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1.le (by linarith [hξ.2])
  have hgrad : ‖gradient S (I * (y : ℂ))‖ = ‖fderiv ℝ S (I * (y : ℂ))‖ := by simp [gradient]
  rw [hgrad, hdec]
  calc ‖fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ)) + fderiv ℝ (poissonExt g) (I * (y : ℂ))‖
      ≤ ‖fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ))‖ + ‖fderiv ℝ (poissonExt g) (I * (y : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ |L| + Real.pi⁻¹ * (C₀ * (y ^ (ξ - 1) * K)) :=
        add_le_add (hR.trans (le_abs_self L)) (hH.trans (by gcongr))
    _ ≤ |L| * y ^ (ξ - 1) + Real.pi⁻¹ * C₀ * K * y ^ (ξ - 1) := by
        have h1 : |L| ≤ |L| * y ^ (ξ - 1) := le_mul_of_one_le_right (abs_nonneg L) hyxi
        nlinarith
    _ ≤ (|L| + Real.pi⁻¹ * C₀ * K + 1) * y ^ (ξ - 1) := by
        have : 0 < y ^ (ξ - 1) := Real.rpow_pos_of_pos hy0 _
        nlinarith

end Assembly
end BipolarUniversality


```
