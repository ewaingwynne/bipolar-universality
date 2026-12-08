/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Schnyder

/-!
# Provider for `BipolarUniversality.example_schnyder`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_schnyder.lean`: the proof
`BipolarUniversality.Examples.example_schnyder_proof` (`Internal/Examples/Schnyder.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_schnyder : type_of% @BipolarUniversality.Examples.example_schnyder_proof :=
  @BipolarUniversality.Examples.example_schnyder_proof

end BipolarUniversality.Internal
