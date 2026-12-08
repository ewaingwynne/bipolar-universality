/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.FuncEq.Prop43

/-!
# Provider for `BipolarUniversality.prop_4_3_ldp`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_4_3_ldp.lean`: the proof
`BipolarUniversality.FuncEq.prop_4_3_ldp_proof` (first-step decomposition of X(1) - Y(1), Props 4.5/4.6 on the east
branch, then division by G H near 0; `Internal/FuncEq/Prop43.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_4_3_ldp : type_of% @BipolarUniversality.FuncEq.prop_4_3_ldp_proof :=
  @BipolarUniversality.FuncEq.prop_4_3_ldp_proof

end BipolarUniversality.Internal
