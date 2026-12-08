/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.Weights_U

/-!
# `uJump`: the increment `U(j) - U(j-1)` of the renewal function

(7.5), (7.7), `paper.txt:L4722-4728, L4745-4752`, PDF pp. 74-75: `U(x) = ∑_{k ≥ 0} P(H_k ≤ x)` for `x ≥ 0`
(the frozen `Weights.U`), `U(x) = 0` for `x < 0`. Truncated subtraction in `ℝ≥0∞` is exact since `U` is
nondecreasing and finite.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `U(j) - U(j-1)` for `j ∈ ℤ≥0`, with the convention `U(-1) = 0`. -/
noncomputable def uJump (W : Weights) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then W.U 0 else W.U (j : ℝ≥0) - W.U ((j - 1 : ℕ) : ℝ≥0)

end BipolarUniversality
