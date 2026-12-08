/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Examples.StrongBaxter

/-!
# Provider for `BipolarUniversality.example_strong_baxter`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/example_strong_baxter.lean`: the proof
`BipolarUniversality.Examples.example_strong_baxter_proof` (`Internal/Examples/StrongBaxter.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem example_strong_baxter : type_of% @BipolarUniversality.Examples.example_strong_baxter_proof :=
  @BipolarUniversality.Examples.example_strong_baxter_proof

end BipolarUniversality.Internal
