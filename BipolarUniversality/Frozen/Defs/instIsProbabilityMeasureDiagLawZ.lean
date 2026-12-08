/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.DiagWeights_lawZ

/-!
# `DiagWeights.lawZ` is a probability measure

`paper.txt:L896-899`, PDF p. 15.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law of `Z⁰` is a probability measure. -/
instance instIsProbabilityMeasureDiagLawZ (D : DiagWeights) : IsProbabilityMeasure D.lawZ := by
  unfold DiagWeights.lawZ; infer_instance

end BipolarUniversality
