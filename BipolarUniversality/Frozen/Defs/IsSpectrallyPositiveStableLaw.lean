/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw

/-! # `IsSpectrallyPositiveStableLaw`: an `α`-stable Lévy process with only upward jumps

-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law of a strictly `α`-stable Lévy process with scale `c` and only upward jumps: `1 < α` and `μ` is strictly
stable with skewness `1`. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

end BipolarUniversality
