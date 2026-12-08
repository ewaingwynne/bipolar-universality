/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Triangulation

/-!
# Provider for `BipolarUniversality.example_triangulation`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_triangulation.lean`: the proof
`BipolarUniversality.Examples.example_triangulation_proof` (`Internal/Examples/Triangulation.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_triangulation : type_of% @BipolarUniversality.Examples.example_triangulation_proof :=
  @BipolarUniversality.Examples.example_triangulation_proof

end BipolarUniversality.Internal
