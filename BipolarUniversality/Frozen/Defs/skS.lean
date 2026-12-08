/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.rhoOfGamma

/-!
# `skS`: the SDP skewness

(1.13), `paper.txt:L406-410`, PDF p. 8: `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` with `ρ = -cos(γ² π / 4)` from (1.10).
-/

@[expose] public section

namespace BipolarUniversality

/-- `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))

end BipolarUniversality
