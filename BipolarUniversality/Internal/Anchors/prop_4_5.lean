/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.FuncEq.Prop45

/-!
# Provider for `BipolarUniversality.prop_4_5`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_4_5.lean`: the proof
`BipolarUniversality.FuncEq.prop_4_5_proof` (time reversal and the upward skip-free first-passage identity,
`Internal/FuncEq/{WalkVisits,Prop45}.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_4_5 : type_of% @BipolarUniversality.FuncEq.prop_4_5_proof :=
  @BipolarUniversality.FuncEq.prop_4_5_proof

end BipolarUniversality.Internal
