module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarUniversality.Internal.Sec8.Grading
public import BipolarUniversality.Internal.Sec8.AeDiag

/-! # Lemma 8.1 (all directed paths between two vertices have the same length)

-/

@[expose] public section

namespace BipolarUniversality.Sec8

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 8.1. -/
theorem lemma_8_1_proof (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length := by
  filter_upwards [ae_lawZ_diag D] with ξ hξ
  intro x y p q
  exact paths_length_eq ξ hξ p q

end BipolarUniversality.Sec8
