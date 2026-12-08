/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor73Final

/-!
# Provider for `BipolarUniversality.cor_7_3`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/cor_7_3.lean`: the proof
`BipolarUniversality.Section7.cor_7_3_proof` (lower half `cellLdpLower` via the long-path lemma, upper half
`cellLdpUpper` via the boundary dictionaries and Busemann sup-tightness of M_{0,∞} and M_{n,∞};
`Internal/Section7/Cor73Final.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem cor_7_3 : type_of% @BipolarUniversality.Section7.cor_7_3_proof :=
  @BipolarUniversality.Section7.cor_7_3_proof

end BipolarUniversality.Internal
