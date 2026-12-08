/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- Adapted from DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b, Apache-2.0), file DirectedDistances/PaperProofs/Section1/BusemannConvergenceIdentified.lean (`StablePartitionLaw`)
module

public import DirectedDistances.Probability.WholeLineGlueLaw

/-!
# `LevyPartitionLaw`: law of a Lévy process with a prescribed characteristic exponent

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8 ("stable Lévy process").  Copy of DLQG1's
`StablePartitionLaw` (Apache-2.0, `DirectedDistances/PaperProofs/Section1/BusemannConvergenceIdentified.lean`),
generic in the exponent `Ψ`; copied because the home module of the original has a very large import closure.
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law, on càdlàg paths started at `0`, of a Lévy process whose increment over a time interval of length
`h` has characteristic function `exp (-h Ψ(u))`: the joint characteristic function of the consecutive increments over
every partition `0 = t₀ ≤ t₁ ≤ … ≤ t_k` is `∏ⱼ exp (-(tⱼ₊₁ - tⱼ) Ψ(uⱼ))` (stationary independent increments with
exponent `Ψ`, zero drift location). -/
def LevyPartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)),
    (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp
        (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))

end BipolarUniversality
