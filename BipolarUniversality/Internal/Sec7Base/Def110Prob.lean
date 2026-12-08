module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def110WellDefined

/-!
# Definition 1.10 defines a probability law (Sec7Base)

Normalization of (1.22) once `0 < C̃_r < ∞`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Lemma218 BipolarBusemann.Cor26 BipolarBusemann.Internal.LocalLimit

namespace BipolarUniversality.Sec7Base

/-- **Definition 1.10 defines a probability law.** -/
theorem def_1_10_prob_proof (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) := by
  obtain ⟨h0, h1⟩ := def_1_10_wellDefined_proof W r hr
  exact isProbabilityMeasure_tilted (fun m : MRight r => leftTiltedMass W m) h0 h1

end BipolarUniversality.Sec7Base

end
