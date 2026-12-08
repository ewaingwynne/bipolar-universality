/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step

/-!
# `DiagWeights`: the weights `Ω⁰` of Section 1.5 (`γ = 0`)

`paper.txt:L879-884`, PDF p. 15: weights `Ω⁰ = (ω⁰_{a,b})_{a,b ≥ 1}` satisfying (1.3) and (1.4) (but not (1.5)) such
that `ω⁰_{a,b} ≠ 0` only if `a = b`. Fields `η`, `η_pos`, `moment` are (1.3) and `sum_left`, `sum_right` are (1.4),
copied verbatim from the frozen `BipolarBusemann.Weights`; the field `diag` replaces its `nonDiag` ((1.5)).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Weights `Ω⁰` with `ω⁰_{a,b} = 0` for `a ≠ b`, satisfying (1.3) and (1.4). -/
structure DiagWeights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  diag : ∀ a b : ℕ+, a ≠ b → ω a b = 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤

end BipolarUniversality
