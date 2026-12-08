/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `rhoOfGamma`: the correlation `ρ` as a function of `γ`

(1.10), `paper.txt:L284-290`, PDF p. 6: `ρ = -cos(γ² π / 4)`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `ρ(γ) = -cos(γ² π / 4)`, the relation (1.10) between the correlation `ρ ∈ (-1, 0)` and the parameter
`γ ∈ (0, √2)`. -/
noncomputable def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)

end BipolarUniversality
