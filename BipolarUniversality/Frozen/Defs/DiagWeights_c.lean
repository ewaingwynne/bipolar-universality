/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.DiagWeights

/-!
# `DiagWeights.c`

(1.25), `paper.txt:L886-894`, PDF p. 15: `c = (1 + ∑_{h ≥ 1} ω⁰_{h,h})⁻¹` (the sum over all `a, b` equals the diagonal
sum since `Ω⁰` is diagonal).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `c = (1 + ∑_{a,b} ω⁰_{a,b})⁻¹`. -/
noncomputable def DiagWeights.c (D : DiagWeights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞))⁻¹

end BipolarUniversality
