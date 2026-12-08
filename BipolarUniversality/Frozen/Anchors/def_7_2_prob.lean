/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
import BipolarUniversality.Internal.Anchors.def_7_2_prob

/-!
# Definition 7.2 defines a probability law

`paper.txt:L4739-4764`, PDF p. 75.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law (7.7) is a probability measure on marked maps for every `r ≥ 1`. -/
theorem def_7_2_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (uTiltedLaw W r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.def_7_2_prob W r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
