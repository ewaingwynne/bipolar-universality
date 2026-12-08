/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Prop114.Main

/-!
# Provider for `BipolarUniversality.prop_1_14`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/prop_1_14.lean`: the proof
`BipolarUniversality.Prop114.prop_1_14_proof` (sealed Lemma 8.2, Donsker for the walk `L⁰`, continuity of the maximal
drawup, Slutsky; `Internal/Prop114/`).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_14 : type_of% @BipolarUniversality.Prop114.prop_1_14_proof :=
  @BipolarUniversality.Prop114.prop_1_14_proof

end BipolarUniversality.Internal
