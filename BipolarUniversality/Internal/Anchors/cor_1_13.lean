/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor113Final

/-!
# Provider for `BipolarUniversality.cor_1_13`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/cor_1_13.lean`: the proof
`BipolarUniversality.Section7.cor_1_13_proof` (lower half `cellLdpLower` via the long-path lemma, upper half
`cellLdpUpper` via the boundary dictionaries and Busemann sup-tightness of M_{0,∞} and M_{n,∞};
`Internal/Section7/Cor113Final.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem cor_1_13 : type_of% @BipolarUniversality.Section7.cor_1_13_proof :=
  @BipolarUniversality.Section7.cor_1_13_proof

end BipolarUniversality.Internal
