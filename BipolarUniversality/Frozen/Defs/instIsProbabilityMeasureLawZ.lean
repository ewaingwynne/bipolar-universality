/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# `instIsProbabilityMeasureLawZ`: `W.lawZ` is a probability measure

Companion of the frozen `BipolarBusemann.Weights.lawZ` (`paper.txt:L711-712`, the law of the bi-infinite walk with
i.i.d. steps of law `ν`). Needed to state convergence in distribution over `W.lawZ` (Theorem 1.6); the only existing
instance of the dependency lives in a heavy internal module that frozen statements may not import.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- The law `W.lawZ` of the i.i.d. bi-infinite walk with step law `ν` is a probability measure. -/
instance instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ := by
  unfold Weights.lawZ; infer_instance

end BipolarUniversality
