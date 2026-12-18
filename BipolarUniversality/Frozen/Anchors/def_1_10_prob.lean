/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.leftTiltedLaw
import BipolarUniversality.Internal.Anchors.def_1_10_prob

/-! # Definition 1.10 defines a probability law

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law (1.22) is a probability measure on `M_r` for every `r ≥ 1`. -/
theorem def_1_10_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) :=

  by exact BipolarUniversality.Internal.def_1_10_prob W r hr

end BipolarUniversality
