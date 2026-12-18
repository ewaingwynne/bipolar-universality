/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-! # `instIsProbabilityMeasureLawZ`: `W.lawZ` is a probability measure

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- The law `W.lawZ` of the i.i.d. bi-infinite walk with step law `ν` is a probability measure. -/
instance instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ := by
  unfold Weights.lawZ; infer_instance

end BipolarUniversality
