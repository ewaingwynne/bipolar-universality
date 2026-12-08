module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Laplace transform of a power with complex rate

For real `a > 0` and `Re z > 0`, `∫₀^∞ s^{a-1} e^{-z s} ds = (1/z)^a Γ(a)`.  Mathlib has the case of
real rate `z`; we extend by the identity theorem, using holomorphy of the parametric integral.
-/

open MeasureTheory Set Filter Complex
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

/-- The Laplace integral `z ↦ ∫₀^∞ s^{a-1} e^{-zs} ds`. -/
noncomputable def laplacePow (a : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), ((s ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(z * (s : ℂ)))

lemma integrableOn_laplacePow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ => ((s ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(z * (s : ℂ)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := z.re)
    (by linarith) one_pos hz
  refine (h.norm).mono' ?_ ?_
  · refine ((Complex.measurable_ofReal.comp ?_).aestronglyMeasurable.mul ?_)
    · exact (measurable_id.pow_const _)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := hs
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hs0.le _), abs_of_nonneg (by positivity)]
    simp [Real.rpow_one]

lemma differentiableAt_laplacePow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (laplacePow a) z := by
  set r := z.re / 2 with hr
  have hr0 : 0 < r := by positivity
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (b := r)
    (by linarith) one_pos hr0
  have hb' : Integrable (fun s : ℝ => s ^ a * Real.exp (-(r * s))) (volume.restrict (Ioi 0)) := by
    refine hb.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := z) (s := Metric.ball z r)
    (F := fun (z : ℂ) (s : ℝ) => ((s ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-(z * (s : ℂ))))
    (F' := fun (z : ℂ) (s : ℝ) =>
      ((s ^ (a - 1) : ℝ) : ℂ) * (Complex.exp (-(z * (s : ℂ))) * (-(s : ℂ))))
    (bound := fun s : ℝ => s ^ a * Real.exp (-(r * s)))
    (Metric.ball_mem_nhds _ hr0) ?_ (integrableOn_laplacePow ha hz) ?_ ?_ hb' ?_)
  · exact this.2.differentiableAt
  · refine Filter.Eventually.of_forall fun w => ?_
    refine ((Complex.measurable_ofReal.comp ?_).aestronglyMeasurable.mul ?_)
    · exact (measurable_id.pow_const _)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp (measurable_id.pow_const _)).mul ?_
    exact (Complex.continuous_exp.comp (by fun_prop)).measurable.mul (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs w hw => ?_)
    have hs0 : 0 < s := hs
    have hwre : r ≤ w.re := by
      have h1 : |w.re - z.re| ≤ ‖w - z‖ := by simpa using Complex.abs_re_le_norm (w - z)
      have h2 : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
      have := (abs_le.mp h1).1
      linarith
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs0.le _),
      abs_of_pos hs0]
    have e1 : s ^ (a - 1) * s = s ^ a := by
      rw [← Real.rpow_add_one hs0.ne']; ring_nf
    have e2 : (-(w * (s : ℂ))).re = -(w.re * s) := by simp
    rw [e2]
    have h3 : Real.exp (-(w.re * s)) ≤ Real.exp (-(r * s)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc s ^ (a - 1) * (Real.exp (-(w.re * s)) * s) = s ^ a * Real.exp (-(w.re * s)) := by
          rw [← e1]; ring
      _ ≤ s ^ a * Real.exp (-(r * s)) := by gcongr
  · refine Filter.Eventually.of_forall fun s w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(w * (s : ℂ))) (-(s : ℂ)) w := by
      have := ((hasDerivAt_id' w).mul_const (s : ℂ)).neg
      rw [one_mul] at this
      exact this
    have h2 := (h1.cexp).const_mul (((s ^ (a - 1) : ℝ) : ℂ))
    simpa using h2

/-- Real-rate case, from Mathlib. -/
lemma laplacePow_ofReal {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    laplacePow a (x : ℂ) = (1 / (x : ℂ)) ^ (a : ℂ) * Complex.Gamma a := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (a : ℂ)) (by simpa using ha) hx]
  unfold laplacePow
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  rw [Complex.ofReal_cpow hs0]
  push_cast
  rfl

/-- **Laplace transform of a power, complex rate.** -/
theorem laplacePow_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    laplacePow a z = (1 / z) ^ (a : ℂ) * Complex.Gamma a := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (laplacePow a) U := by
    have hd : DifferentiableOn ℂ (laplacePow a) U :=
      fun w hw => (differentiableAt_laplacePow ha hw).differentiableWithinAt
    exact hd.analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (1 / z) ^ (a : ℂ) * Complex.Gamma a) U := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => (1 / z) ^ (a : ℂ) * Complex.Gamma a) U := by
      intro w hw
      have hw0 : (w : ℂ) ≠ 0 := fun h => by simp [hU, h] at hw
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.mul ?_ (differentiableAt_const _)
      refine DifferentiableAt.cpow (differentiableAt_const _ |>.div differentiableAt_id hw0)
        (differentiableAt_const _) ?_
      rw [Complex.mem_slitPlane_iff]
      left
      simp only [one_div, Complex.inv_re]
      exact div_pos hw (Complex.normSq_pos.2 hw0)
    exact hd.analyticOnNhd hUo
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), laplacePow a w = (1 / w) ^ (a : ℂ) * Complex.Gamma a := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (1 + 0)) := by
          refine tendsto_const_nhds.add ?_
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have := (Complex.continuous_ofReal.tendsto _).comp this
        simpa [u, Function.comp_def] using this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
        intro h
        have := Complex.ofReal_injective (h.trans (Complex.ofReal_one).symm)
        have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    refine hu.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
    exact laplacePow_ofReal ha (by positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hpre h1 hfreq hz

end

end BipolarUniversality.StableFCLT
