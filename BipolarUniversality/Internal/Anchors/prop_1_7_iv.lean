/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.thm_1_7_iv

/-!
# Provider for `BipolarUniversality.prop_1_7_iv`

Re-export of the sealed `BipolarBusemann.thm_1_7_iv` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_7_iv : type_of% @BipolarBusemann.thm_1_7_iv := @BipolarBusemann.thm_1_7_iv

end BipolarUniversality.Internal
