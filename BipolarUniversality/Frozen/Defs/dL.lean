/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Basic.Real.Basic

/-! # `dL`: the LDP exponent

-/

@[expose] public section

namespace BipolarUniversality

/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

end BipolarUniversality
