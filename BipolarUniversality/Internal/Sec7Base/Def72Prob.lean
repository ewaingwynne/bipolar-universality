module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def72WellDefined
public import BipolarUniversality.Internal.Sec7Base.Def110Total
public import BipolarUniversality.Frozen.Defs.uTiltedLaw

/-!
# Definition 7.2 defines a probability law (Sec7Base)

Normalization of (7.7) once `0 < C_r < ∞`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarUniversality.Sec7Base

/-- **Definition 7.2 defines a probability law.** -/
theorem def_7_2_prob_proof (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (uTiltedLaw W r) := by
  obtain ⟨h0, h1⟩ := def_7_2_wellDefined_proof W r hr
  exact isProbabilityMeasure_tilted (fun p : MRightMarked r => uTiltedMass W p) h0 h1

end BipolarUniversality.Sec7Base

end
