/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.KMSW.tauR
public import BipolarBusemann.Frozen.KMSW.eventR
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
import BipolarUniversality.Internal.Anchors.lemma_7_1_integrable

/-! # Lemma 7.1, (7.4)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 7.1 (7.4): `E[L(τ) + 1 | E] < ∞`. -/
theorem lemma_7_1_integrable (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ ξ, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)
      ∂(cond W.lawZ (eventR r)) < ⊤ :=

  by exact BipolarUniversality.Internal.lemma_7_1_integrable W r hr

end BipolarUniversality
