/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
import BipolarUniversality.Internal.Anchors.lemma_8_1

/-! # Lemma 8.1 (all directed paths between two vertices have the same length)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 8.1. -/
theorem lemma_8_1 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length :=

  by exact BipolarUniversality.Internal.lemma_8_1 D

end BipolarUniversality
