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
import BipolarUniversality.Internal.Anchors.example_poset_edges

/-! # Section 1.4: plane bipolar posets counted by edges

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, plane bipolar posets counted by edges: `q_e ∈ (0,1)` is unique with `q_e⁴ = (1-q_e)³`, and for it
`ω^e_{a,b} = q_e^{a+b} 1_{a ≥ 2, b ≥ 2}` gives `ν_e(1,-1) = 1/(2-q_e)`, `ν_e(-x,y) = q_e^{x+y+2}/(2-q_e)` if `x, y ≥ 1`
(else `0`), `ρ_e = -(2-q_e)/2`, `γ_e = ((4/π) arccos((2-q_e)/2))^{1/2}`. -/
theorem example_poset_edges :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 4 = (1 - q) ^ 3) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 4 = (1 - q) ^ 3 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal (1 / (2 - q)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (1 / (2 - q) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((2 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((2 - q) / 2)) :=

  by exact BipolarUniversality.Internal.example_poset_edges

end BipolarUniversality
