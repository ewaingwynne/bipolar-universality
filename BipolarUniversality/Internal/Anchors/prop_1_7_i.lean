/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.thm_1_7_i

/-!
# Provider for `BipolarUniversality.prop_1_7_i`

Re-export of the sealed `BipolarBusemann.thm_1_7_i` (the statements agree: ERRATA.md R4, AUTO-13).
-/

public section

namespace BipolarUniversality.Internal

theorem prop_1_7_i : type_of% @BipolarBusemann.thm_1_7_i := @BipolarBusemann.thm_1_7_i

end BipolarUniversality.Internal
