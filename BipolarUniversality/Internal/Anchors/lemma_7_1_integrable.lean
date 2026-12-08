/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Lemma71

/-!
# Provider for `BipolarUniversality.lemma_7_1_integrable`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/lemma_7_1_integrable.lean`: the proof
`BipolarUniversality.Sec7Base.lemma_7_1_integrable_proof` (optional stopping plus Fatou, with the ladder-height mean from [BGW26a]; `Internal/Sec7Base/Lemma71.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem lemma_7_1_integrable : type_of% @BipolarUniversality.Sec7Base.lemma_7_1_integrable_proof :=
  @BipolarUniversality.Sec7Base.lemma_7_1_integrable_proof

end BipolarUniversality.Internal
