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
import BipolarUniversality.Internal.Anchors.example_schnyder

/-! # Section 1.4: Schnyder-wood decorated maps

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, Schnyder-wood decorated maps (1.24): `ω_{a,b} = 2^{-a} 1_{b=2}`; `ν(1,-1) = 1/2`, `ν(-1,y) = 2^{-y-2}` (and `ν(-x,y) = 0`
for `x ≠ 1`), `ρ = -1/√2`, `γ = 1`. -/
theorem example_schnyder :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 :=

  by exact BipolarUniversality.Internal.example_schnyder

end BipolarUniversality
