/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.thm_1_7_iii

/-!
# Provider for `BipolarUniversality.prop_1_7_iii`

Re-export of the sealed `BipolarBusemann.thm_1_7_iii` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_7_iii : type_of% @BipolarBusemann.thm_1_7_iii := @BipolarBusemann.thm_1_7_iii

end BipolarUniversality.Internal
