/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.Prop21Final

/-!
# Provider for `BipolarUniversality.prop_2_1`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_2_1.lean`: the proof
`BipolarUniversality.Sec5.prop_2_1_proof` (the §5 analytic chain `Internal/Sec5/`, fed by the sealed functional
equation `prop_4_3_ldp` and Lemma 5.3 `Internal/Lemma53/`; `Internal/Sec5/Prop21Final.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_2_1 : type_of% @BipolarUniversality.Sec5.prop_2_1_proof :=
  @BipolarUniversality.Sec5.prop_2_1_proof

end BipolarUniversality.Internal
