/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.leftTiltedTotal
import BipolarUniversality.Internal.Anchors.def_1_10_wellDefined

/-! # Definition 1.10 is well defined

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 1.10 is well defined: `0 < C̃_r < ∞` for every `r ≥ 1`. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ :=

  by exact BipolarUniversality.Internal.def_1_10_wellDefined W r hr

end BipolarUniversality
