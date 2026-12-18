/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.MRight

/-! # The discrete measurable structure on `M_r`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `M_r` carries the discrete σ-algebra. -/
instance instMeasurableSpaceMRight (r : ℕ) : MeasurableSpace (MRight r) := ⊤

end BipolarUniversality
