/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Kangulation

/-!
# Provider for `BipolarUniversality.example_kangulation`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_kangulation.lean`: the proof
`BipolarUniversality.Examples.example_kangulation_proof` (`Internal/Examples/Kangulation.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_kangulation : type_of% @BipolarUniversality.Examples.example_kangulation_proof :=
  @BipolarUniversality.Examples.example_kangulation_proof

end BipolarUniversality.Internal
