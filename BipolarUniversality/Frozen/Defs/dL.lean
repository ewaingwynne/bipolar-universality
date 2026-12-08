/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# `dL`: the LDP exponent

(1.13), `paper.txt:L406-410`, PDF p. 8: `d_L(γ) = 2 - γ²/2`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

end BipolarUniversality
