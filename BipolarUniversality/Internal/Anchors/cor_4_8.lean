/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.FuncEq.Cor48

/-!
# Provider for `BipolarUniversality.cor_4_8`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/cor_4_8.lean`: the proof
`BipolarUniversality.FuncEq.cor_4_8_proof` (Prop 4.6 with X(0) - X(-1) = A + B and the product of the two marginal laws; `Internal/FuncEq/Cor48.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem cor_4_8 : type_of% @BipolarUniversality.FuncEq.cor_4_8_proof :=
  @BipolarUniversality.FuncEq.cor_4_8_proof

end BipolarUniversality.Internal
