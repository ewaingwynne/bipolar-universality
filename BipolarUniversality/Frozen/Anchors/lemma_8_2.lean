/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarUniversality.Frozen.Defs.diamL
public import BipolarUniversality.Frozen.Defs.diamS
public import BipolarUniversality.Frozen.Defs.drawupMax
import BipolarUniversality.Internal.Anchors.lemma_8_2

/-! # Lemma 8.2 (`diam_L = diam_S = 1 + D_n`)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 8.2. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) :=

  by exact BipolarUniversality.Internal.lemma_8_2 D

end BipolarUniversality
