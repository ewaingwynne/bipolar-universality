/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.Weights_U

/-! # `uJump`: the increment `U(j) - U(j-1)` of the renewal function

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `U(j) - U(j-1)` for `j ∈ ℤ≥0`, with the convention `U(-1) = 0`. -/
noncomputable def uJump (W : Weights) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then W.U 0 else W.U (j : ℝ≥0) - W.U ((j - 1 : ℕ) : ℝ≥0)

end BipolarUniversality
