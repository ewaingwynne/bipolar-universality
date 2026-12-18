/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.rhoOfGamma

/-! # `skL`: the LDP skewness

-/

@[expose] public section

namespace BipolarUniversality

/-- `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)

end BipolarUniversality
