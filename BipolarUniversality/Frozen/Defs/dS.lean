/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Basic.Real.Basic

/-! # `dS`: the SDP exponent

-/

@[expose] public section

namespace BipolarUniversality

/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

end BipolarUniversality
