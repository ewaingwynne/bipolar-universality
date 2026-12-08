module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagNu
public import BipolarUniversality.Frozen.Defs.DiagWeights_sigmaL
public import BipolarBusemann.Internal.Walk.StepLaw

/-!
# The step law `ν⁰` of the diagonal weights: first-coordinate moments

For `D : DiagWeights` the first coordinate `L` of a step of law `D.nu` is integrable, centred
(from `sum_right`) and square integrable (from `moment`).  These are the analogues, for `DiagWeights`,
of `integral_Lstep` and `integrable_Lstep_sq` for the frozen `Weights` (same proofs).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open BipolarBusemann BipolarBusemann.Internal.Walk

namespace BipolarUniversality.Prop114

variable (D : DiagWeights)

theorem nu_lintegral_tsum (f : Step → ℝ≥0∞) :
    ∫⁻ s, f s ∂D.nu = ∑' s, D.nuMass s * f s := by
  unfold DiagWeights.nu
  rw [lintegral_sum_measure]
  refine tsum_congr fun s => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem nuMass_facePair (p : ℕ+ × ℕ+) :
    D.nuMass (facePair p) = D.c * (D.ω p.1 p.2 : ℝ≥0∞) := by
  simp [facePair, DiagWeights.nuMass]

theorem nu_lintegral (f : Step → ℝ≥0∞) :
    ∫⁻ s, f s ∂D.nu =
      D.c * (f .east + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞) * f (facePair p)) := by
  rw [nu_lintegral_tsum, tsum_step, show D.nuMass .east = D.c from rfl]
  simp only [nuMass_facePair, mul_assoc, ENNReal.tsum_mul_left, mul_add]

theorem wsum_ne_top : (∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top D.moment.ne ?_
  refine tsum_le_tsum fun p => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + D.η) := by
    refine ENNReal.one_le_rpow ?_ (by linarith [D.η_pos])
    exact_mod_cast p.1.pos
  calc (D.ω p.1 p.2 : ℝ≥0∞) = 1 * (D.ω p.1 p.2 : ℝ≥0∞) := (one_mul _).symm
    _ ≤ _ := by gcongr; exact le_self_add.trans' h1

theorem c_ne_top : D.c ≠ ⊤ := by
  unfold DiagWeights.c
  exact ENNReal.inv_ne_top.2 (by simp)

theorem lintegral_mom_lt_top : ∫⁻ s, mom D.η s ∂D.nu < ⊤ := by
  rw [nu_lintegral]
  refine ENNReal.mul_lt_top (c_ne_top D).lt_top ?_
  refine ENNReal.add_lt_top.2 ⟨by simp [mom], ?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) D.moment
  refine tsum_congr fun p => ?_
  rw [mom_facePair, mul_comm, add_comm]

theorem integrable_of_le_mom (f : Step → ℝ) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ s, ‖f s‖ₑ ≤ K * mom D.η s) : Integrable f D.nu := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_const_mul' _ _ hK]
  exact ENNReal.mul_lt_top hK.lt_top (lintegral_mom_lt_top D)

theorem integrable_Lstep_sq : Integrable (fun s => ((Lstep s : ℤ) : ℝ) ^ 2) D.nu := by
  refine integrable_of_le_mom D _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Lstep_face, mom, enorm_pow, Int.cast_neg, Int.cast_natCast, enorm_neg,
      Real.enorm_natCast, one_mul]
    exact (sq_le_succ_rpow' D.η_pos.le x).trans le_self_add

theorem integrable_Lstep : Integrable (fun s => ((Lstep s : ℤ) : ℝ)) D.nu := by
  refine integrable_of_le_mom D _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    simp only [Lstep_face, mom, Int.cast_neg, Int.cast_natCast, enorm_neg, Real.enorm_natCast,
      one_mul]
    exact (le_succ_rpow D.η_pos.le x).trans le_self_add

theorem lintegral_ofReal_Lstep : ∫⁻ s, ENNReal.ofReal ((Lstep s : ℤ) : ℝ) ∂D.nu = D.c := by
  rw [nu_lintegral]
  have : ∀ p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal ((Lstep (facePair p) : ℤ) : ℝ) = 0 := fun p => by
    simp [facePair, ENNReal.ofReal_of_nonpos]
  simp [this]

theorem lintegral_ofReal_neg_Lstep :
    ∫⁻ s, ENNReal.ofReal (-((Lstep s : ℤ) : ℝ)) ∂D.nu = D.c := by
  rw [nu_lintegral]
  have : ∀ p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞) *
      ENNReal.ofReal (-((Lstep (facePair p) : ℤ) : ℝ)) =
        ((p.2.natPred : ℕ) : ℝ≥0∞) * (D.ω p.1 p.2 : ℝ≥0∞) := fun p => by
    simp [facePair, mul_comm]
  simp only [this]
  have h : ∑' p : ℕ+ × ℕ+, ((p.2.natPred : ℕ) : ℝ≥0∞) * (D.ω p.1 p.2 : ℝ≥0∞) = 1 := D.sum_right
  rw [h]
  have h0 : ENNReal.ofReal (-1) = 0 := ENNReal.ofReal_of_nonpos (by norm_num)
  simp [h0]

/-- (1.4), left, for the diagonal weights: `ν⁰` has zero mean in the first coordinate. -/
theorem integral_Lstep : ∫ s, ((Lstep s : ℤ) : ℝ) ∂D.nu = 0 := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_Lstep D),
    lintegral_ofReal_Lstep, lintegral_ofReal_neg_Lstep, sub_self]

theorem memLp_Lstep : MemLp (fun s => ((Lstep s : ℤ) : ℝ)) 2 D.nu := by
  refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 ?_
  exact integrable_Lstep_sq D

theorem variance_Lstep_eq :
    variance (fun s : Step => ((Lstep s : ℤ) : ℝ)) D.nu =
      ∫ s, ((Lstep s : ℤ) : ℝ) ^ 2 ∂D.nu := by
  rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (integral_Lstep D)]

theorem sigmaL_sq : D.sigmaL ^ 2 = variance (fun s : Step => ((Lstep s : ℤ) : ℝ)) D.nu := by
  unfold DiagWeights.sigmaL
  rw [Real.sq_sqrt (variance_nonneg _ _)]
  rfl

end BipolarUniversality.Prop114

end
