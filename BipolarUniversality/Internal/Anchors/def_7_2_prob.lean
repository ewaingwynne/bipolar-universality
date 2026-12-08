/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def72Prob

/-!
# Provider for `BipolarUniversality.def_7_2_prob`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/def_7_2_prob.lean`: the proof
`BipolarUniversality.Sec7Base.def_7_2_prob_proof` (normalisation of a finite positive weighted sum of Dirac masses; `Internal/Sec7Base/Def72Prob.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem def_7_2_prob : type_of% @BipolarUniversality.Sec7Base.def_7_2_prob_proof :=
  @BipolarUniversality.Sec7Base.def_7_2_prob_proof

end BipolarUniversality.Internal
