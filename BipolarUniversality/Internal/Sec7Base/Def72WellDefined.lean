module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def72Total
public import BipolarUniversality.Internal.Sec7Base.Def110WellDefined

/-!
# Definition 7.2 is well defined (Sec7Base)

`0 < C_r < ∞` (`paper.txt:L4752-4764`), by comparison with Definition 1.10 via `U(ℓ) ≤ ℓ + 1`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarUniversality.Sec7Base

/-- **Definition 7.2 is well defined**: `0 < C_r < ∞`. -/
theorem def_7_2_wellDefined_proof (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤ := by
  obtain ⟨h0, h1⟩ := def_1_10_wellDefined_proof W r hr
  rw [uTiltedTotal_eq]
  refine ⟨?_, lt_of_le_of_lt (tsum_le_tsum fun m => uTiltedMass_marginal_le W m) h1⟩
  unfold leftTiltedTotal at h0
  obtain ⟨m, hm⟩ : ∃ m : MRight r, leftTiltedMass W m ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h0
  have hK : W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) ≠ 0 := by
    intro hK
    apply hm
    unfold leftTiltedMass
    rw [mul_assoc, hK, mul_zero]
  calc (0 : ℝ≥0∞) < W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) := pos_iff_ne_zero.2 hK
    _ ≤ W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left zero_le (one_le_U_nat W _)
    _ ≤ _ := le_tsum (fun m : MRight r =>
        W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)) m

end BipolarUniversality.Sec7Base

end
