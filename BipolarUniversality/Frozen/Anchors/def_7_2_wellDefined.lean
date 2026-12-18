/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedTotal
import BipolarUniversality.Internal.Anchors.def_7_2_wellDefined

/-! # Definition 7.2 is well defined

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 7.2 is well defined: `0 < C_r < ∞` for every `r ≥ 1`. -/
theorem def_7_2_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤ :=

  by exact BipolarUniversality.Internal.def_7_2_wellDefined W r hr

end BipolarUniversality
