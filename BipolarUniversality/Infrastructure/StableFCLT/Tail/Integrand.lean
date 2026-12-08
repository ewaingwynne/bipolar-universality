module

public import BipolarUniversality.Infrastructure.StableFCLT.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stable FCLT tail packet P2: the test function `g_α`

The test function `g_α(y) = e^{iy} - 1 - i y 1_{α>1}` of the Lévy-form exponent, its pointwise
bounds (`‖g_α(y)‖ ≤ min |y| 2` for `α ≤ 1`, `≤ 3 min (y²) |y|` for `α > 1`), its derivative, and
the integrability of `g_α(y) y^{-α-1}` on `(0, ∞)` for `α ∈ (0,1) ∪ (1,2)`
(design `review/plans/fclt-design.md`, §3.4, packet P2).
-/

open MeasureTheory Filter Set
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- The test function `g_α(y) = e^{iy} - 1 - i y 1_{α>1}`. -/
def gAlpha (α : ℝ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (y : ℂ)) - 1 - (if 1 < α then Complex.I * (y : ℂ) else 0)

/-- `g_α` is continuous. -/
theorem continuous_gAlpha (α : ℝ) : Continuous (gAlpha α) := by
  unfold gAlpha
  split_ifs <;> fun_prop

/-- The derivative of `g_α`: `i e^{iy} - i 1_{α>1}`. -/
def gAlphaDeriv (α : ℝ) (y : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (y : ℂ)) - (if 1 < α then Complex.I else 0)

/-- `g_α` has derivative `gAlphaDeriv α`. -/
theorem hasDerivAt_gAlpha (α : ℝ) (y : ℝ) : HasDerivAt (gAlpha α) (gAlphaDeriv α y) y := by
  have hy : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp).const_mul Complex.I
  have h1 := hy.cexp
  have h2 : HasDerivAt (fun x : ℝ => if 1 < α then Complex.I * (x : ℂ) else 0)
      (if 1 < α then Complex.I else 0) y := by
    split_ifs
    · exact hy
    · exact hasDerivAt_const _ _
  have h3 := (h1.sub_const 1).sub h2
  unfold gAlpha gAlphaDeriv
  convert h3 using 1
  ring

/-- The first bound: `‖e^{iy} - 1‖ ≤ min |y| 2`. -/
theorem norm_cexp_I_sub_one_le (y : ℝ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ ≤ min |y| 2 := by
  refine le_min ?_ ?_
  · simpa using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := y))
  · calc ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (y : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal]; norm_num

/-- For `α ≤ 1`: `‖g_α(y)‖ ≤ min |y| 2`. -/
theorem norm_gAlpha_le_of_le_one {α : ℝ} (hα : α ≤ 1) (y : ℝ) :
    ‖gAlpha α y‖ ≤ min |y| 2 := by
  have : ¬ 1 < α := not_lt.mpr hα
  simpa [gAlpha, this] using norm_cexp_I_sub_one_le y

/-- For `1 < α`: `‖g_α(y)‖ ≤ 3 min (y²) |y|`. -/
theorem norm_gAlpha_le_of_one_lt {α : ℝ} (hα : 1 < α) (y : ℝ) :
    ‖gAlpha α y‖ ≤ 3 * min (y ^ 2) |y| := by
  have hg : gAlpha α y = Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ) := by
    simp [gAlpha, hα]
  rw [hg]
  by_cases hy : |y| ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (y : ℂ)) (by simpa using hy)
    have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
    rw [hn] at h
    have hsq : y ^ 2 ≤ |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    rw [min_eq_left hsq]
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  · push Not at hy
    have h1 : ‖Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)‖ ≤ 2 + |y| := by
      calc _ ≤ ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ + ‖Complex.I * (y : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 + |y| := by
          have := norm_cexp_I_sub_one_le y
          have h2 : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
          rw [h2]; have := (min_le_right |y| 2).trans' (by exact this)
          linarith
    have hle : |y| ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    rw [min_eq_right hle]
    linarith

/-- Integrability criterion on `(0, ∞)` from power bounds near `0` and near `∞`. -/
theorem integrableOn_Ioi_of_power_bounds {f : ℝ → ℂ} (hf : Measurable f) {c m₁ m₂ : ℝ}
    (hm₁ : -1 < m₁) (hm₂ : m₂ < -1)
    (h₁ : ∀ y ∈ Ioc (0 : ℝ) 1, ‖f y‖ ≤ c * y ^ m₁)
    (h₂ : ∀ y ∈ Ioi (1 : ℝ), ‖f y‖ ≤ c * y ^ m₂) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun u : ℝ => u ^ m₁) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hm₁)
    refine (h1.const_mul c).mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall h₁)
  · have h1 : IntegrableOn (fun u : ℝ => u ^ m₂) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt hm₂ one_pos
    refine (h1.const_mul c).mono' hf.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall h₂)

/-- `J(α)` is a convergent Lebesgue integral. -/
theorem integrableOn_gAlpha_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    IntegrableOn (fun y : ℝ => gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ)) (Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ => gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ)) :=
    ((continuous_gAlpha α).measurable).mul
      (Complex.measurable_ofReal.comp (measurable_id.pow_const _))
  have hnorm : ∀ y : ℝ, 0 < y →
      ‖gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ)‖ = ‖gAlpha α y‖ * y ^ (-α - 1) := by
    intro y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · refine integrableOn_Ioi_of_power_bounds hmeas (c := 2) (m₁ := -α) (m₂ := -α - 1)
      (by linarith) (by linarith) ?_ ?_
    · intro y hy
      rw [hnorm y hy.1]
      have h := norm_gAlpha_le_of_le_one hlt.le y
      have h1 : ‖gAlpha α y‖ ≤ y := by
        rw [abs_of_pos hy.1] at h; exact h.trans (min_le_left _ _)
      have : y ^ (-α) = y * y ^ (-α - 1) := by
        rw [← Real.rpow_one_add' hy.1.le (by linarith)]; ring_nf
      rw [this]
      have hp := Real.rpow_pos_of_pos hy.1 (-α - 1)
      nlinarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_pos hy.1 hp]
    · intro y hy
      have hy0 : 0 < y := lt_trans one_pos hy
      rw [hnorm y hy0]
      have h := (norm_gAlpha_le_of_le_one hlt.le y).trans (min_le_right _ _)
      exact mul_le_mul_of_nonneg_right h (by positivity)
  · refine integrableOn_Ioi_of_power_bounds hmeas (c := 3) (m₁ := 1 - α) (m₂ := -α)
      (by linarith) (by linarith) ?_ ?_
    · intro y hy
      rw [hnorm y hy.1]
      have h := (norm_gAlpha_le_of_one_lt hgt y).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 3))
      have : y ^ (1 - α) = y ^ 2 * y ^ (-α - 1) := by
        rw [show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy.1]; ring_nf
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy.1.le _)
    · intro y hy
      have hy0 : 0 < y := lt_trans one_pos hy
      rw [hnorm y hy0]
      have h := (norm_gAlpha_le_of_one_lt hgt y).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 3))
      have : y ^ (-α) = |y| * y ^ (-α - 1) := by
        rw [abs_of_pos hy0, ← Real.rpow_one_add' hy0.le (by linarith)]; ring_nf
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy0.le _)

end

end

end BipolarUniversality.StableFCLT
