/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.FuncEq.Prop46

/-!
# Provider for `BipolarUniversality.prop_4_6`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_4_6.lean`: the proof
`BipolarUniversality.FuncEq.prop_4_6_proof` (the entry decomposition at the first face step plus the i.i.d. prefix/suffix independence of the walk; `Internal/FuncEq/Prop46.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_4_6 : type_of% @BipolarUniversality.FuncEq.prop_4_6_proof :=
  @BipolarUniversality.FuncEq.prop_4_6_proof

end BipolarUniversality.Internal
