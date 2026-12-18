/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Anchors.example_poset_vertices

/-! # Section 1.4: plane bipolar posets counted by vertices and plane permutations

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, plane bipolar posets counted by vertices: with `q_v = (3-√5)/2`, `ω^v_{a,b} = q_v^{a+b-2}/(1-q_v) 1_{a ≥ 2, b ≥ 2}` gives
`ν_v(1,-1) = 1-q_v`, `ν_v(-x,y) = q_v^{x+y}` if `x, y ≥ 1` (else `0`), `ρ_v = -(2-q_v)/2 = -(1+√5)/4 = -cos(π/5)`, `γ_v = 2/√5`. -/
theorem example_poset_vertices :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then
          Real.toNNReal ((3 - Real.sqrt 5) / 2) ^ ((a : ℕ) + (b : ℕ) - 2) / Real.toNNReal (1 - (3 - Real.sqrt 5) / 2)
        else 0) ∧
      W.nuMass Step.east = ENNReal.ofReal (1 - (3 - Real.sqrt 5) / 2) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (((3 - Real.sqrt 5) / 2) ^ (x + y)) else 0) ∧
      W.rho = -((2 - (3 - Real.sqrt 5) / 2) / 2) ∧ W.rho = -((1 + Real.sqrt 5) / 4) ∧
      W.rho = -Real.cos (Real.pi / 5) ∧ gammaOf W = 2 / Real.sqrt 5 :=

  by exact BipolarUniversality.Internal.example_poset_vertices

end BipolarUniversality
