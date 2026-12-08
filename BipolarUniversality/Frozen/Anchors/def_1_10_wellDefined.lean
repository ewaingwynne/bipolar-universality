/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.leftTiltedTotal
import BipolarUniversality.Internal.Anchors.def_1_10_wellDefined

/-!
# Definition 1.10 is well defined

`paper.txt:L556-564`, PDF p. 10: "`C̃_r > 0` is the normalizing constant" and "the distribution in Definition 1.10 is
well-defined, in the sense that `C̃_r`, the total unnormalized mass, is finite; see Lemma 7.1". (Positivity: footnote 9
assumes some `m ∈ M_r` has positive weight; this holds for every `Ω`, e.g. the path with `r` edges.)
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 1.10 is well defined: `0 < C̃_r < ∞` for every `r ≥ 1`. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.def_1_10_wellDefined W r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
