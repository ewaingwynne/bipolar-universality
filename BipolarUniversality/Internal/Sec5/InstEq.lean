module

public import BipolarUniversality.Internal.Sec5.InstNu

/-!
# From the sum over steps to the sum over `ℤ × ℤ`

The functional equation (4.5) is stated as a sum over `Step`, weighted by `(W.nuMass st).toReal`.  Lemma 5.1
takes a sum over `ℤ × ℤ` weighted by `nuZ W` (the law of `Step.vec`).  `tsum_nuZ_eq_tsum_step` shows that the
two agree for the integrand `conj G ^ j * H ^ (-i)` whenever `0 < ‖G‖ ≤ 1` and `0 < ‖H‖ ≤ 1`.
-/

public section

open MeasureTheory Filter Complex
open scoped ENNReal

namespace BipolarUniversality.Sec5

open BipolarBusemann BipolarBusemann.Internal.Walk

variable (W : Weights)

theorem tsum_nuZ_eq_tsum_step (G H : ℂ) (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hG : ‖G‖ ≤ 1) (hH : ‖H‖ ≤ 1) :
    ∑' pt : ℤ × ℤ, (nuZ W pt : ℂ) * ((starRingEnd ℂ) G ^ pt.2 * H ^ (-pt.1)) =
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) * (starRingEnd ℂ) G ^ st.vec.2 * H ^ (-st.vec.1) := by
  set F : ℤ × ℤ → ℂ := fun pt => (starRingEnd ℂ) G ^ pt.2 * H ^ (-pt.1) with hF
  have hGn : 0 < ‖G‖ := norm_pos_iff.2 hG0
  have hHn : 0 < ‖H‖ := norm_pos_iff.2 hH0
  have hint : Integrable (fun s : Step => F s.vec) W.nu := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (max 1 (‖G‖⁻¹ * ‖H‖⁻¹)) (Filter.Eventually.of_forall fun s => ?_)
    cases s with
    | east =>
      simp only [hF, Step.vec, norm_mul, norm_zpow, Complex.norm_conj]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      simp [zpow_neg, zpow_one]
    | face x y =>
      simp only [hF, Step.vec, norm_mul, norm_zpow, Complex.norm_conj, neg_neg]
      refine le_trans ?_ (le_max_left _ _)
      rw [zpow_natCast, zpow_natCast]
      exact mul_le_one₀ (pow_le_one₀ hGn.le hG) (by positivity) (pow_le_one₀ hHn.le hH)
  have h1 := Sec5Aux.hasSum_map_measureReal_smul (μ := W.nu) (measurable_vec) hint
  have h2 := Sec5Aux.hasSum_measureReal_smul (μ := W.nu) hint
  have e1 : ∑' pt : ℤ × ℤ, (nuZ W pt : ℂ) * F pt = ∫ s, F s.vec ∂W.nu := by
    rw [← h1.tsum_eq]
    refine tsum_congr fun pt => ?_
    simp [nuZ, Complex.real_smul]
  have e2 : ∑' st : Step, ((W.nuMass st).toReal : ℂ) * F st.vec = ∫ s, F s.vec ∂W.nu := by
    rw [← h2.tsum_eq]
    refine tsum_congr fun s => ?_
    rw [measureReal_def, nu_singleton]
    simp [Complex.real_smul]
  have := e1.trans e2.symm
  simpa only [hF, mul_assoc] using this

end BipolarUniversality.Sec5
