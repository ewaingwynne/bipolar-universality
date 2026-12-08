/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Lemma35.Main

/-!
# Provider for `BipolarUniversality.lemma_3_5`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/lemma_3_5.lean`: the proof
`BipolarUniversality.Lemma35.lemma_3_5_proof` (the sealed [BGW26a] Theorem 2.5 / Corollary 2.6 internals restricted to
walks with steps in `𝒥`; `Internal/Lemma35/Main.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem lemma_3_5 : type_of% @BipolarUniversality.Lemma35.lemma_3_5_proof :=
  @BipolarUniversality.Lemma35.lemma_3_5_proof

end BipolarUniversality.Internal
