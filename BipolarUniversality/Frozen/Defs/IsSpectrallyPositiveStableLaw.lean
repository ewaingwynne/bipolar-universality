/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw

/-!
# `IsSpectrallyPositiveStableLaw`: an `α`-stable Lévy process with only upward jumps

Theorem 1.6, SDP case, `paper.txt:L420-424`, PDF p. 8: "`X|[0,∞)` is a `d_S/2`-stable Lévy process with only upward
jumps".  For `α ∈ (1, 2)` the strictly stable (centered) process with only upward jumps is the one with skewness `β = 1`.
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law of a strictly `α`-stable Lévy process with scale `c` and only upward jumps: `1 < α` and `μ` is strictly
stable with skewness `1`. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

end BipolarUniversality
