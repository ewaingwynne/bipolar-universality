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
import BipolarUniversality.Internal.Anchors.example_strong_baxter

/-! # Section 1.4: bipolar-oriented maps corresponding to strong Baxter permutations

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, strong Baxter: `q ∈ (0,1)` is unique with `q³ = (1-q)²`, and for it `ω_{a,b} = q^{a+b} 1_{a=1 ∨ b=1}` gives
`ν(1,-1) = c = (1-q)/(1-q+q²+q³)`, `ν(-x,y) = c q^{x+y+2}` if `x = 0 ∨ y = 0` (else `0`), `ρ = -(1-q)/2`,
`γ = ((4/π) arccos((1-q)/2))^{1/2}`. -/
theorem example_strong_baxter :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 3 = (1 - q) ^ 2 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) :=

  by exact BipolarUniversality.Internal.example_strong_baxter

end BipolarUniversality
