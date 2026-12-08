/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw

/-!
# `IsNegStableSubordinatorLaw`: the negative of an `α`-stable subordinator

Theorem 1.6, LDP case, `paper.txt:L416-419`, PDF p. 8: "`-X|[0,∞)` is a `d_L/2`-stable subordinator".  A strictly
`α`-stable Lévy process (`α < 1`, no drift) whose negative is a subordinator is the one with skewness `β = -1`
(all jumps downward).
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law of the negative of a strictly `α`-stable subordinator with scale `c`: `α < 1` and `μ` is strictly
stable with skewness `-1`. -/
def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ

end BipolarUniversality
