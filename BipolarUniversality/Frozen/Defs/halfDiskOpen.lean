/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# `halfDiskOpen`: the open half-disc `D°`

Proposition 5.7, `paper.txt:L3004-L3010`, PDF p. 48: `D° = {z ∈ ℍ⁺ : 0 < |z| < r₀}` with `ℍ⁺` the open upper half-plane.
Same definition as `BipolarUniversality.Harmonic.halfDiskOpen` of `Infrastructure/Harmonic/Prop57.lean`.
-/

@[expose] public section

namespace BipolarUniversality

/-- The open half-disc `D° = {z | 0 < Im z, 0 < |z| < r₀}` of Proposition 5.7. -/
def halfDiskOpen (r₀ : ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

end BipolarUniversality
