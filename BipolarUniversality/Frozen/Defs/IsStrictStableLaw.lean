/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.stableExponent
public import BipolarUniversality.Frozen.Defs.LevyPartitionLaw

/-!
# `IsStrictStableLaw`: strictly `α`-stable Lévy process with scale `c` and skewness `β`

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8 ("here, all stable processes are strictly stable"; skewness in the
sense of footnote 8).
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law (on càdlàg paths started at `0`) of a strictly `α`-stable Lévy process, `0 < α < 2`, `α ≠ 1`, with
scale `c > 0` and skewness `β ∈ [-1, 1]`: the Lévy process with characteristic exponent `stableExponent α c β`. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

end BipolarUniversality
