/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.thm_1_7_ii

/-!
# Provider for `BipolarUniversality.prop_1_7_ii`

Re-export of the sealed `BipolarBusemann.thm_1_7_ii` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_7_ii : type_of% @BipolarBusemann.thm_1_7_ii := @BipolarBusemann.thm_1_7_ii

end BipolarUniversality.Internal
