module

public import BipolarUniversality.Infrastructure.StableFCLT.LevyConstant.GammaPhase
public import BipolarUniversality.Infrastructure.StableFCLT.Basic
public import BipolarUniversality.Frozen.Defs.stableExponent

/-!
# The Lévy constant `J(α)` and the stable exponent

`J(α) = -(1/α) Γ(1-α) e^{-iπα/2}`, hence
`levyExponent α Cp Cm = stableExponent α (Γ(1-α) cos(πα/2)(Cp+Cm)) ((Cp-Cm)/(Cp+Cm))`.
-/

open MeasureTheory Set Filter Complex
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

lemma norm_exp_neg_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) : ‖Complex.exp (-w) - 1‖ ≤ ‖w‖ := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => Complex.exp (-((t : ℂ) * w)))
    (f' := fun t : ℝ => -w * Complex.exp (-((t : ℂ) * w))) (C := ‖w‖) (s := Set.Icc (0 : ℝ) 1)
    (x := 0) (y := 1) ?_ ?_ (convex_Icc 0 1) (by simp) (by simp)
  · simpa using this
  · intro t _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have := (h0.neg).cexp
    convert this.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]
    ring
  · intro t ht
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have : (-((t : ℂ) * w)).re ≤ 0 := by
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [ht.1]
    calc ‖w‖ * Real.exp (-((t : ℂ) * w)).re ≤ ‖w‖ * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 this
      _ = ‖w‖ := mul_one _

lemma norm_exp_neg_sub_one_add_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => Complex.exp (-((t : ℂ) * w)) - 1 + (t : ℂ) * w)
    (f' := fun t : ℝ => -w * (Complex.exp (-((t : ℂ) * w)) - 1)) (C := ‖w‖ ^ 2)
    (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1) ?_ ?_ (convex_Icc 0 1) (by simp) (by simp)
  · simpa using this
  · intro t _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have := ((h0.neg).cexp.sub_const 1).add h0
    convert this.hasDerivWithinAt using 1
    simp only [Pi.neg_apply]
    ring
  · intro t ht
    rw [norm_mul, norm_neg]
    have h1 : ‖Complex.exp (-((t : ℂ) * w)) - 1‖ ≤ ‖w‖ := by
      have := norm_exp_neg_sub_one_le (w := (t : ℂ) * w) (by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg ht.1 hw)
      refine this.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

lemma integrableOn_levyBound {e1 e2 : ℝ} (he1 : -1 < e1) (he2 : e2 < -1) :
    IntegrableOn (fun y : ℝ => 4 * (if y ≤ 1 then y ^ e1 else y ^ e2)) (Ioi 0) := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h; by_cases h1 : y ≤ 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (not_le.1 h1)
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hu]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ => y ^ e1) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' he1 (a := 0) (b := 1)).1
    refine IntegrableOn.congr_fun (h1.const_mul 4) (fun y hy => ?_) measurableSet_Ioc
    simp [hy.2]
  · have h1 : IntegrableOn (fun y : ℝ => y ^ e2) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt he2 one_pos
    refine IntegrableOn.congr_fun (h1.const_mul 4) (fun y hy => ?_) measurableSet_Ioi
    have : ¬ y ≤ 1 := not_le.2 hy
    simp [this]

lemma tendsto_integral_levy {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {e1 e2 : ℝ} (he1 : -1 < e1)
    (he2 : e2 < -1) (hm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)))
    (hb : ∀ n y, 0 < y → ‖F n y‖ ≤ 4 * (if y ≤ 1 then y ^ e1 else y ^ e2))
    (hl : ∀ y, 0 < y → Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∫ y in Ioi (0 : ℝ), F n y) atTop (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
  refine tendsto_integral_of_dominated_convergence _ hm (integrableOn_levyBound he1 he2) ?_ ?_
  · intro n
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => hb n y hy)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => hl y hy)

lemma rpow_mul_aux {α y : ℝ} (hy : 0 < y) (k : ℝ) :
    y ^ k * y ^ (-α - 1) = y ^ (k - α - 1) := by
  rw [← Real.rpow_add hy]; congr 1; ring

lemma norm_integrand_le {α : ℝ} {z : ℂ} (hz : 0 ≤ z.re) (hz2 : ‖z‖ ≤ 2) {y : ℝ} (hy : 0 < y) :
    ‖(Complex.exp (-(z * (y : ℂ))) - 1 + (if 1 < α then z * (y : ℂ) else 0)) *
        ((y ^ (-α - 1) : ℝ) : ℂ)‖ ≤
      4 * (if y ≤ 1 then y ^ (if 1 < α then 1 - α else -α)
        else y ^ (if 1 < α then -α else -α - 1)) := by
  have hw : 0 ≤ (z * (y : ℂ)).re := by simpa using mul_nonneg hz hy.le
  have hwn : ‖z * (y : ℂ)‖ ≤ 2 * y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    exact mul_le_mul_of_nonneg_right hz2 hy.le
  have hp : 0 < y ^ (-α - 1) := Real.rpow_pos_of_pos hy _
  have hexp1 : ‖Complex.exp (-(z * (y : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.2 (by simpa using hw)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  by_cases h : 1 < α
  · simp only [h, ite_true]
    by_cases hy1 : y ≤ 1
    · simp only [hy1, ite_true]
      have h1 := norm_exp_neg_sub_one_add_le hw
      have h2 : ‖z * (y : ℂ)‖ ^ 2 ≤ 4 * y ^ 2 := by
        calc ‖z * (y : ℂ)‖ ^ 2 ≤ (2 * y) ^ 2 := by gcongr
          _ = 4 * y ^ 2 := by ring
      have h3 : y ^ 2 * y ^ (-α - 1) = y ^ (1 - α) := by
        rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, rpow_mul_aux hy]
        congr 1; ring
      calc ‖Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ)‖ * y ^ (-α - 1)
          ≤ (4 * y ^ 2) * y ^ (-α - 1) := by gcongr; exact h1.trans h2
        _ = 4 * y ^ (1 - α) := by rw [mul_assoc, h3]
    · simp only [hy1, ite_false]
      have hy1' : 1 < y := not_le.1 hy1
      have h1 : ‖Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ)‖ ≤ 4 * y := by
        calc _ ≤ ‖Complex.exp (-(z * (y : ℂ))) - 1‖ + ‖z * (y : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖Complex.exp (-(z * (y : ℂ)))‖ + ‖(1 : ℂ)‖) + ‖z * (y : ℂ)‖ := by
              gcongr; exact norm_sub_le _ _
          _ ≤ 4 * y := by simp only [norm_one]; linarith
      have h3 : y * y ^ (-α - 1) = y ^ (-α) := by
        have := rpow_mul_aux (α := α) hy 1
        rw [Real.rpow_one] at this
        rw [this]; congr 1; ring
      calc ‖Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ)‖ * y ^ (-α - 1)
          ≤ (4 * y) * y ^ (-α - 1) := by gcongr
        _ = 4 * y ^ (-α) := by rw [mul_assoc, h3]
  · simp only [h, ite_false, add_zero]
    by_cases hy1 : y ≤ 1
    · simp only [hy1, ite_true]
      have h1 := norm_exp_neg_sub_one_le hw
      have h3 : y * y ^ (-α - 1) = y ^ (-α) := by
        have := rpow_mul_aux (α := α) hy 1
        rw [Real.rpow_one] at this
        rw [this]; congr 1; ring
      calc ‖Complex.exp (-(z * (y : ℂ))) - 1‖ * y ^ (-α - 1)
          ≤ (2 * y) * y ^ (-α - 1) := by gcongr; exact h1.trans hwn
        _ ≤ 4 * y ^ (-α) := by
            rw [mul_assoc, h3]
            have : 0 ≤ y ^ (-α) := Real.rpow_nonneg hy.le _
            linarith
    · simp only [hy1, ite_false]
      have hy1' : 1 < y := not_le.1 hy1
      have h1 : ‖Complex.exp (-(z * (y : ℂ))) - 1‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-(z * (y : ℂ)))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 := by simp only [norm_one]; linarith
      calc ‖Complex.exp (-(z * (y : ℂ))) - 1‖ * y ^ (-α - 1)
          ≤ 2 * y ^ (-α - 1) := by gcongr
        _ ≤ 4 * y ^ (-α - 1) := by
            have : 0 ≤ y ^ (-α - 1) := hp.le
            linarith

/-- The damping parameter `z_n = 1/(n+1) - i`. -/
noncomputable def dampZ (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - Complex.I

lemma dampZ_re (n : ℕ) : (dampZ n).re = 1 / ((n : ℝ) + 1) := by
  unfold dampZ
  simp only [sub_re, ofReal_re, Complex.I_re, sub_zero]

lemma norm_dampZ_le (n : ℕ) : ‖dampZ n‖ ≤ 2 := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ‖dampZ n‖ ≤ ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Complex.norm_I]
      linarith

lemma tendsto_dampZ : Tendsto dampZ atTop (𝓝 (-Complex.I)) := by
  have h : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := ((Complex.continuous_ofReal.tendsto 0).comp h).sub_const Complex.I
  convert this using 2
  · rfl
  · simp

/-- Integrand of `levyJ` is the damped integrand at `z = -i`. -/
lemma levy_integrand_eq (α y : ℝ) :
    (Complex.exp (Complex.I * (y : ℂ)) - 1 - (if 1 < α then Complex.I * (y : ℂ) else 0)) *
        ((y ^ (-α - 1) : ℝ) : ℂ) =
      (Complex.exp (-((-Complex.I) * (y : ℂ))) - 1 +
        (if 1 < α then (-Complex.I) * (y : ℂ) else 0)) * ((y ^ (-α - 1) : ℝ) : ℂ) := by
  by_cases h : 1 < α
  · simp only [h, ite_true]; ring_nf
  · simp only [h, ite_false]; ring_nf

/-- `(-i)^α = exp(-iπα/2)`. -/
lemma neg_I_cpow (α : ℝ) :
    (-Complex.I) ^ (α : ℂ) = Complex.exp (-(((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (by simp), Complex.log_neg_I]
  congr 1
  push_cast
  ring

/-- **The value of `J(α)`.** -/
theorem levyJ_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    levyJ α = -((1 / α : ℝ) : ℂ) * ((Real.Gamma (1 - α) : ℝ) : ℂ) *
      Complex.exp (-(((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) := by
  let F : ℕ → ℝ → ℂ := fun n y =>
    (Complex.exp (-(dampZ n * (y : ℂ))) - 1 + (if 1 < α then dampZ n * (y : ℂ) else 0)) *
      ((y ^ (-α - 1) : ℝ) : ℂ)
  let f : ℝ → ℂ := fun y =>
    (Complex.exp (-((-Complex.I) * (y : ℂ))) - 1 +
        (if 1 < α then (-Complex.I) * (y : ℂ) else 0)) * ((y ^ (-α - 1) : ℝ) : ℂ)
  have hJ : levyJ α = ∫ y in Ioi (0 : ℝ), f y := by
    unfold levyJ
    exact setIntegral_congr_fun measurableSet_Ioi (fun y _ => levy_integrand_eq α y)
  have hFm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    simp only [F]
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp (measurable_id.pow_const _))
    split_ifs
    · fun_prop
    · fun_prop
  have hFl : ∀ y : ℝ, 0 < y → Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
    intro y _
    simp only [F, f]
    refine Tendsto.mul ?_ tendsto_const_nhds
    by_cases h : 1 < α
    · simp only [h, ite_true]
      have hc : Continuous fun z : ℂ => Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ) := by
        fun_prop
      exact (hc.tendsto _).comp tendsto_dampZ
    · simp only [h, ite_false]
      have hc : Continuous fun z : ℂ => Complex.exp (-(z * (y : ℂ))) - 1 + 0 := by fun_prop
      exact (hc.tendsto _).comp tendsto_dampZ
  have hlim : Tendsto (fun n => ∫ y in Ioi (0 : ℝ), F n y) atTop (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
    refine tendsto_integral_levy (e1 := if 1 < α then 1 - α else -α)
      (e2 := if 1 < α then -α else -α - 1) ?_ ?_ hFm ?_ hFl
    · by_cases h : 1 < α
      · simp only [h, ite_true]; linarith
      · have := lt_of_le_of_ne (not_lt.1 h) hα1
        simp only [h, ite_false]; linarith
    · by_cases h : 1 < α
      · simp only [h, ite_true]; linarith
      · simp only [h, ite_false]; linarith
    · intro n y hy
      exact norm_integrand_le (by rw [dampZ_re]; positivity) (norm_dampZ_le n) hy
  have hval : ∀ n, ∫ y in Ioi (0 : ℝ), F n y =
      -((1 / α : ℝ) : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ) * dampZ n ^ (α : ℂ) := by
    intro n
    exact (levyF_eq hα0 hα2 hα1 (by rw [dampZ_re]; positivity)).2
  have hlim2 : Tendsto (fun n => ∫ y in Ioi (0 : ℝ), F n y) atTop
      (𝓝 (-((1 / α : ℝ) : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ) * (-Complex.I) ^ (α : ℂ))) := by
    simp_rw [hval]
    refine Tendsto.const_mul _ ?_
    have hca : ContinuousAt (fun z : ℂ => z ^ (α : ℂ)) (-Complex.I) :=
      continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
    exact hca.tendsto.comp tendsto_dampZ
  rw [hJ, tendsto_nhds_unique hlim hlim2, neg_I_cpow, Complex.Gamma_ofReal]

lemma gamma_cos_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    0 < Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) := by
  rcases lt_or_gt_of_ne hα1 with h | h
  · have hg : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hc : 0 < Real.cos (Real.pi * α / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    exact mul_pos hg hc
  · have hg1 : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hg : Real.Gamma (1 - α) < 0 := by
      have := Real.Gamma_add_one (show 1 - α ≠ 0 by linarith)
      by_contra hcon
      push Not at hcon
      nlinarith
    have hc : Real.cos (Real.pi * α / 2) < 0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact mul_pos_of_neg_of_neg hg hc

lemma levyKappa_eq {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hC : Cp + Cm ≠ 0) :
    levyKappa α Cp Cm =
      ((Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) * (Cp + Cm) : ℝ) : ℂ) *
        (1 - Complex.I * (((Cp - Cm) / (Cp + Cm) : ℝ) : ℂ) *
          (Real.tan (Real.pi * α / 2) : ℂ)) := by
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := by
    intro hc
    have := gamma_cos_pos hα0 hα2 hα1
    rw [hc, mul_zero] at this
    exact lt_irrefl _ this
  have hE : Complex.exp (-(((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) =
      ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  unfold levyKappa
  rw [levyJ_eq hα0 hα2 hα1, hE]
  have hα : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  have hC' : ((Cp + Cm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  have hcos' : ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcos
  simp only [Complex.star_def, map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal]
  rw [Real.tan_eq_sin_div_cos]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one] at *
  generalize ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) = c at *
  generalize ((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) = sn at *
  generalize ((Real.Gamma (1 - α) : ℝ) : ℂ) = g at *
  field_simp
  ring

/-- **The Gamma phase (P-CONST).**  The Lévy-form exponent is the Samorodnitsky–Taqqu exponent with
`c = Γ(1-α) cos(πα/2) (Cp + Cm)` and `β = (Cp - Cm)/(Cp + Cm)`. -/
theorem levyExponent_eq_stableExponent {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hC : 0 < Cp + Cm) :
    0 < Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) * (Cp + Cm) ∧
    levyExponent α Cp Cm =
      stableExponent α (Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) * (Cp + Cm))
        ((Cp - Cm) / (Cp + Cm)) := by
  have _ := hCp
  have _ := hCm
  refine ⟨mul_pos (gamma_cos_pos hα0 hα2 hα1) hC, ?_⟩
  funext u
  have hk := levyKappa_eq (Cp := Cp) (Cm := Cm) hα0 hα2 hα1 hC.ne'
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have h1 : ¬ 0 ≤ u := not_le.2 hu
    have h2 : ¬ 0 < u := not_lt.2 hu.le
    simp only [levyExponent, stableExponent, h1, h2, hu, ite_false, ite_true, hk]
    simp only [Complex.star_def, map_mul, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · subst hu
    simp [levyExponent_zero hα0.ne', stableExponent, Real.zero_rpow hα0.ne']
  · have h1 : 0 ≤ u := hu.le
    simp only [levyExponent, stableExponent, h1, hu, ite_true, hk]
    push_cast
    ring

end

end BipolarUniversality.StableFCLT
