/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.MRightMarked

/-! # The discrete measurable structure on marked maps

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Marked maps carry the discrete σ-algebra. -/
instance instMeasurableSpaceMRightMarked (r : ℕ) : MeasurableSpace (MRightMarked r) := ⊤

end BipolarUniversality
