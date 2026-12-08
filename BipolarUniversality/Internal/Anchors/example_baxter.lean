/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Baxter

/-!
# Provider for `BipolarUniversality.example_baxter`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_baxter.lean`: the proof
`BipolarUniversality.Examples.example_baxter_proof` (`Internal/Examples/Baxter.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_baxter : type_of% @BipolarUniversality.Examples.example_baxter_proof :=
  @BipolarUniversality.Examples.example_baxter_proof

end BipolarUniversality.Internal
