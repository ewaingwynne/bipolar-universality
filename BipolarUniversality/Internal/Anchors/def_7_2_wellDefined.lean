/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def72WellDefined

/-!
# Provider for `BipolarUniversality.def_7_2_wellDefined`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/def_7_2_wellDefined.lean`: the proof
`BipolarUniversality.Sec7Base.def_7_2_wellDefined_proof` (telescoping to the renewal function U, with 1 <= U(l) <= l+1; `Internal/Sec7Base/Def72WellDefined.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem def_7_2_wellDefined : type_of% @BipolarUniversality.Sec7Base.def_7_2_wellDefined_proof :=
  @BipolarUniversality.Sec7Base.def_7_2_wellDefined_proof

end BipolarUniversality.Internal
