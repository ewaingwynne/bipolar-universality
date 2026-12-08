/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor112

/-!
# Provider for `BipolarUniversality.cor_1_12`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/cor_1_12.lean`: the proof
`BipolarUniversality.Section7.cor_1_12_proof` (lower half `cellLdpLower` via the long-path lemma, upper half
`cellLdpUpper` via the boundary dictionaries and Busemann sup-tightness of M_{0,∞} and M_{n,∞};
`Internal/Section7/Cor112.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem cor_1_12 : type_of% @BipolarUniversality.Section7.cor_1_12_proof :=
  @BipolarUniversality.Section7.cor_1_12_proof

end BipolarUniversality.Internal
