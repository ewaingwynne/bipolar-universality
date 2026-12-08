/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec8.Lemma81

/-!
# Provider for `BipolarUniversality.lemma_8_1`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/lemma_8_1.lean`: the proof
`BipolarUniversality.Sec8.lemma_8_1_proof` (`Internal/Sec8/`: heights on the diagonal KMSW maps, every edge raises the
height by one).
-/

public section

namespace BipolarUniversality.Internal

theorem lemma_8_1 : type_of% @BipolarUniversality.Sec8.lemma_8_1_proof :=
  @BipolarUniversality.Sec8.lemma_8_1_proof

end BipolarUniversality.Internal
