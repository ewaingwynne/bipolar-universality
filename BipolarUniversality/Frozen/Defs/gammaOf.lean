/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import BipolarBusemann.Frozen.Diffusive.Weights_rho

/-! # `gammaOf`: the parameter `γ` of the weights

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The parameter `γ` of (1.10) attached to a set of weights `W`: `γ = √((4/π) arccos(-ρ))`, where
`ρ = ρ(Ω)` is the correlation of (1.9) (the frozen `Weights.rho`). For `ρ ∈ (-1, 0)` this is the unique
`γ ∈ (0, √2)` with `ρ = -cos(γ² π / 4)`. -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

end BipolarUniversality
