/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.PosetVertices

/-!
# Provider for `BipolarUniversality.example_poset_vertices`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_poset_vertices.lean`: the proof
`BipolarUniversality.Examples.example_poset_vertices_proof` (`Internal/Examples/PosetVertices.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_poset_vertices : type_of% @BipolarUniversality.Examples.example_poset_vertices_proof :=
  @BipolarUniversality.Examples.example_poset_vertices_proof

end BipolarUniversality.Internal
