module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def110Total

/-!
# Definition 1.10 is well defined (Sec7Base)

`0 < C̃_r < ∞` (`paper.txt:L4667-4673`): finiteness from Lemma 7.1, positivity from `P(E) > 0`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Lemma218 BipolarBusemann.Cor26 BipolarBusemann.Internal.LocalLimit

namespace BipolarUniversality.Sec7Base

/-- **Definition 1.10 is well defined**: `0 < C̃_r < ∞`. -/
theorem def_1_10_wellDefined_proof (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ := by
  rw [leftTiltedTotal_eq W hr]
  refine ⟨?_, lintegral_restrict_lt_top_aux W hr⟩
  calc (0 : ℝ≥0∞) < W.lawZ (eventR r) := lawZ_eventR_pos W r hr
    _ = ∫⁻ ξ in eventR r, 1 ∂W.lawZ := by rw [setLIntegral_const, one_mul]
    _ ≤ _ := setLIntegral_mono' (Lemma218.measurableSet_eventR r) fun ξ hξ => one_le_bdyLen hξ

end BipolarUniversality.Sec7Base

end
