/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def110WellDefined

/-!
# Provider for `BipolarUniversality.def_1_10_wellDefined`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/def_1_10_wellDefined.lean`: the proof
`BipolarUniversality.Sec7Base.def_1_10_wellDefined_proof` (the total equals the integral of L(tau)+1 over E, finite by Lemma 7.1; `Internal/Sec7Base/Def110WellDefined.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem def_1_10_wellDefined : type_of% @BipolarUniversality.Sec7Base.def_1_10_wellDefined_proof :=
  @BipolarUniversality.Sec7Base.def_1_10_wellDefined_proof

end BipolarUniversality.Internal
