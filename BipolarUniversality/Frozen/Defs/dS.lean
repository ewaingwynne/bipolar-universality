/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# `dS`: the SDP exponent

(1.13), `paper.txt:L406-410`, PDF p. 8: `d_S(γ) = 2 + γ²/2`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

end BipolarUniversality
