/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.thm_1_6

/-!
# Provider for `BipolarUniversality.prop_1_5`

Re-export of the sealed `BipolarBusemann.thm_1_6` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_5 : type_of% @BipolarBusemann.thm_1_6 := @BipolarBusemann.thm_1_6

end BipolarUniversality.Internal
