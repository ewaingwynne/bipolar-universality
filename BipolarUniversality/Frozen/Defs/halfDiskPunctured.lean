/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-! # `halfDiskPunctured`: the punctured closed half-disc `D⁺`

-/

@[expose] public section

namespace BipolarUniversality

/-- The punctured closed half-disc `D⁺ = {z | 0 ≤ Im z, 0 < |z| < r₀}` of Proposition 5.7. -/
def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

end BipolarUniversality
