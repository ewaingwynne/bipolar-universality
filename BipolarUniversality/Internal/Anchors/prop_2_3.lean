/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.Prop23Proof

/-!
# Provider for `BipolarUniversality.prop_2_3`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_2_3.lean`: the proof
`BipolarUniversality.Sec6.prop_2_3_proof` (the §6 analytic chain `Internal/Sec6/`, fed by the sealed functional
equation `prop_4_3_sdp` and Lemma 6.3 (zero means, `ZeroMean*.lean`); `Internal/Sec6/Prop23Proof.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_2_3 : type_of% @BipolarUniversality.Sec6.prop_2_3_proof :=
  @BipolarUniversality.Sec6.prop_2_3_proof

end BipolarUniversality.Internal
