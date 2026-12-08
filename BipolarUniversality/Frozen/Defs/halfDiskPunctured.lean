/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# `halfDiskPunctured`: the punctured closed half-disc `D⁺`

Proposition 5.7, `paper.txt:L3004-L3010`, PDF p. 48: `D⁺ = {z ∈ closed upper half-plane : 0 < |z| < r₀}`.
Same definition as `BipolarUniversality.Harmonic.halfDiskPunctured` of `Infrastructure/Harmonic/Prop57.lean`
(a different full name; the infrastructure module cannot be imported by the frozen surface because it contains the
proof of Proposition 5.7).
-/

@[expose] public section

namespace BipolarUniversality

/-- The punctured closed half-disc `D⁺ = {z | 0 ≤ Im z, 0 < |z| < r₀}` of Proposition 5.7. -/
def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

end BipolarUniversality
