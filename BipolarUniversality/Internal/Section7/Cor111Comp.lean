module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def72Total
public import BipolarUniversality.Internal.Sec7Base.Def72Prob
public import BipolarUniversality.Internal.Sec7Base.Def110Prob
public import BipolarBusemann.Infrastructure.Walk.Cond.RenewalApprox

/-!
# Section 7: comparison of the left-tilted law (1.22) with the `U`-left-tilted law (7.7)

For `K = c_U⁻¹` (`c_U` the renewal constant of the first coordinate walk) and every set `S` of unmarked maps,
`leftTiltedLaw W r S ≤ K · uTiltedLaw W r (π⁻¹ S)` where `π` forgets the mark (`leftTilted_le_uTilted`).  This
uses `(ℓ+1) ≤ K U(ℓ)` for the numerators and `C_r ≤ C̃_r` (from `U(ℓ) ≤ ℓ + 1`) for the normalisations.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Infrastructure.Walk.Cond

theorem tilted_apply_set {α : Type*} [MeasurableSpace α] (mass : α → ℝ≥0∞) (T : ℝ≥0∞) (S : Set α)
    (hS : MeasurableSet S) :
    (T⁻¹ • Measure.sum fun a => mass a • Measure.dirac a) S = T⁻¹ * ∑' a, S.indicator mass a := by
  rw [Measure.smul_apply, Measure.sum_apply _ hS, smul_eq_mul]
  congr 1
  refine tsum_congr fun a => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases h : a ∈ S <;> simp [h, Set.indicator_apply]

/-- Forgetting the mark. -/
def forgetMark {r : ℕ} (p : MRightMarked r) : MRight r := ⟨p.1, p.2.1, p.2.2.1⟩

theorem uTilted_marginal_sum (W : Weights) (r : ℕ) (f : MRight r → ℝ≥0∞) :
    ∑' p : MRightMarked r, f (forgetMark p) * uTiltedMass W p =
      ∑' m : MRight r, f m * (W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)) := by
  rw [← (Sec7Base.markedEquiv r).symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  have : ∀ j : Fin (m.2.1 + 1),
      f (forgetMark ((Sec7Base.markedEquiv r).symm ⟨m, j⟩)) *
        uTiltedMass W ((Sec7Base.markedEquiv r).symm ⟨m, j⟩) =
        f m * (uJump W (j : ℕ) * (W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞))) := fun j => by
    unfold uTiltedMass
    rw [mul_assoc]
    rfl
  simp_rw [this]
  rw [← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => uJump W j) (m.2.1 + 1),
    Sec7Base.sum_range_uJump]
  ring

theorem uTiltedLaw_preimage (W : Weights) (r : ℕ) (S : Set (MRight r)) :
    uTiltedLaw W r (forgetMark ⁻¹' S) = (uTiltedTotal W r)⁻¹ *
      ∑' m : MRight r, S.indicator 1 m *
        (W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)) := by
  unfold uTiltedLaw
  rw [tilted_apply_set _ _ _ MeasurableSpace.measurableSet_top, ← uTilted_marginal_sum]
  congr 1
  refine tsum_congr fun p => ?_
  by_cases h : forgetMark p ∈ S <;> simp [h, Set.indicator_apply]

/-- The renewal constant of the first coordinate walk. -/
def uConst (W : Weights) : ℝ := renewalConst (W.nu.map Lstep)

theorem uConst_pos (W : Weights) : 0 < uConst W := renewalConst_pos (p := W.nu.map Lstep)

theorem uConst_le_one (W : Weights) : uConst W ≤ 1 := by
  have h := renewalConst_mul_add_one_le (p := W.nu.map Lstep) 0
  rw [renewalU_zero] at h
  simpa [uConst] using h

theorem leftTilted_le_uTilted (W : Weights) (r : ℕ) (S : Set (MRight r)) :
    leftTiltedLaw W r S ≤ ENNReal.ofReal (uConst W)⁻¹ * uTiltedLaw W r (forgetMark ⁻¹' S) := by
  have hc := uConst_pos W
  have hS : MeasurableSet S := MeasurableSpace.measurableSet_top
  unfold leftTiltedLaw
  rw [tilted_apply_set _ _ _ hS, uTiltedLaw_preimage]
  have hT : uTiltedTotal W r ≤ leftTiltedTotal W r := by
    rw [Sec7Base.uTiltedTotal_eq]
    exact ENNReal.tsum_le_tsum fun m => Sec7Base.uTiltedMass_marginal_le W m
  have h1 : (leftTiltedTotal W r)⁻¹ ≤ (uTiltedTotal W r)⁻¹ := ENNReal.inv_le_inv.2 hT
  have h2 : ∀ m : MRight r, S.indicator (leftTiltedMass W) m ≤
      ENNReal.ofReal (uConst W)⁻¹ * (S.indicator 1 m *
        (W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞))) := by
    intro m
    by_cases h : m ∈ S
    · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]
      unfold leftTiltedMass
      have hU : ((m.2.1 : ℝ≥0∞) + 1) ≤ ENNReal.ofReal (uConst W)⁻¹ * W.U ((m.2.1 : ℕ) : ℝ≥0) := by
        rw [Sec7Base.U_nat_eq, ← ENNReal.ofReal_mul (by positivity)]
        have h3 := renewalConst_mul_add_one_le (p := W.nu.map Lstep) m.2.1
        have h4 : ((m.2.1 : ℝ) + 1) ≤ (uConst W)⁻¹ * renewalU (W.nu.map Lstep) m.2.1 := by
          rw [← div_eq_inv_mul, le_div_iff₀ hc]
          simpa [uConst, mul_comm] using h3
        calc ((m.2.1 : ℝ≥0∞) + 1) = ENNReal.ofReal ((m.2.1 : ℝ) + 1) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
          _ ≤ _ := ENNReal.ofReal_le_ofReal h4
      calc ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)
          ≤ (ENNReal.ofReal (uConst W)⁻¹ * W.U ((m.2.1 : ℕ) : ℝ≥0)) * W.c ^ m.1 *
            (weight W.ω m.2.2 : ℝ≥0∞) := mul_le_mul' (mul_le_mul' hU le_rfl) le_rfl
        _ = _ := by ring
    · simp [Set.indicator_of_notMem h]
  calc (leftTiltedTotal W r)⁻¹ * ∑' m, S.indicator (leftTiltedMass W) m
      ≤ (uTiltedTotal W r)⁻¹ * ∑' m, ENNReal.ofReal (uConst W)⁻¹ * (S.indicator 1 m *
        (W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞))) :=
        mul_le_mul' h1 (ENNReal.tsum_le_tsum h2)
    _ = _ := by rw [ENNReal.tsum_mul_left]; ring

end BipolarUniversality.Section7

end
