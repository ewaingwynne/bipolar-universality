/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.Thm19va

/-!
# Provider for `BipolarUniversality.thm_1_9_va`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/thm_1_9_va.lean`: the proof
`BipolarUniversality.Sec5.thm_1_9_va_proof` ((1.14) from `prop_2_1` by the Tauberian Lemma 5.9; (1.15)–(1.16) from
`cor_4_8` and `prop_4_5` by summing conditional tails; `Internal/Sec5/Thm19va*.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem thm_1_9_va : type_of% @BipolarUniversality.Sec5.thm_1_9_va_proof :=
  @BipolarUniversality.Sec5.thm_1_9_va_proof

end BipolarUniversality.Internal
