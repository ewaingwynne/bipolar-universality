/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedTotal
import BipolarUniversality.Internal.Anchors.def_7_2_wellDefined

/-!
# Definition 7.2 is well defined

`paper.txt:L4752-4764`, PDF p. 75: "`C_r > 0` is the normalizing constant" and "the above definition is well defined,
in the sense that `C_r`, the unnormalized total mass, is finite".
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 7.2 is well defined: `0 < C_r < ∞` for every `r ≥ 1`. -/
theorem def_7_2_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.def_7_2_wellDefined W r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
