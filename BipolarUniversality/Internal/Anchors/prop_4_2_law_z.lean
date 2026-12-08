/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.prop_1_8_law_z

/-!
# Provider for `BipolarUniversality.prop_4_2_law_z`

Re-export of the sealed `BipolarBusemann.prop_1_8_law_z` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_4_2_law_z : type_of% @BipolarBusemann.prop_1_8_law_z := @BipolarBusemann.prop_1_8_law_z

end BipolarUniversality.Internal
