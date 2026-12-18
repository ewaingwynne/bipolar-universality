/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
import BipolarUniversality.Internal.Anchors.def_7_2_prob

/-! # Definition 7.2 defines a probability law

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law (7.7) is a probability measure on marked maps for every `r ≥ 1`. -/
theorem def_7_2_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (uTiltedLaw W r) :=

  by exact BipolarUniversality.Internal.def_7_2_prob W r hr

end BipolarUniversality
