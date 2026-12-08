/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.PosetEdges

/-!
# Provider for `BipolarUniversality.example_poset_edges`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_poset_edges.lean`: the proof
`BipolarUniversality.Examples.example_poset_edges_proof` (`Internal/Examples/PosetEdges.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_poset_edges : type_of% @BipolarUniversality.Examples.example_poset_edges_proof :=
  @BipolarUniversality.Examples.example_poset_edges_proof

end BipolarUniversality.Internal
