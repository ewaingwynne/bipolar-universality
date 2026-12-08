/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.VbCentered

/-!
# Provider for `BipolarUniversality.thm_1_9_vb_centered`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/thm_1_9_vb_centered.lean`: the proof
`BipolarUniversality.Sec6.thm_1_9_vb_centered_proof` (Lemma 6.11 / 6.12, `prop_2_3`, `cor_4_8`, `prop_4_5`, Lemma 6.3;
`Internal/Sec6/VbCentered.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem thm_1_9_vb_centered : type_of% @BipolarUniversality.Sec6.thm_1_9_vb_centered_proof :=
  @BipolarUniversality.Sec6.thm_1_9_vb_centered_proof

end BipolarUniversality.Internal
