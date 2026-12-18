/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.stableExponent
public import BipolarUniversality.Frozen.Defs.LevyPartitionLaw

/-! # `IsStrictStableLaw`: strictly `α`-stable Lévy process with scale `c` and skewness `β`

-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law (on càdlàg paths started at `0`) of a strictly `α`-stable Lévy process, `0 < α < 2`, `α ≠ 1`, with
scale `c > 0` and skewness `β ∈ [-1, 1]`: the Lévy process with characteristic exponent `stableExponent α c β`. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

end BipolarUniversality
