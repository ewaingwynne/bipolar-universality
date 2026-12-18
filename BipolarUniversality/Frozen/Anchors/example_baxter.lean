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
import BipolarUniversality.Internal.Anchors.example_baxter

/-! # Section 1.4: uniform bipolar-oriented maps and Baxter permutations

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, uniform bipolar-oriented maps (Baxter permutations): `ω_{a,b} = 2^{-(a+b)}`; `ν(1,-1) = 1/2`, `ν(-x,y) = 2^{-x-y-3}`,
`ρ = -1/2`, `γ = √(4/3)`. -/
theorem example_baxter :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = (1 / 2 : ℝ≥0) ^ ((a : ℕ) + (b : ℕ))) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = (1 / 2 : ℝ≥0∞) ^ (x + y + 3)) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=

  by exact BipolarUniversality.Internal.example_baxter

end BipolarUniversality
