/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
import BipolarUniversality.Internal.Anchors.lemma_8_1

/-!
# Lemma 8.1 (all directed paths between two vertices have the same length)

`paper.txt:L5034-5037`, PDF p. 78: almost surely, for any pair of vertices `x, y` of `M⁰_{-∞,∞}`, any two directed
paths from `x` to `y` have the same length. `M⁰_{-∞,∞}` is the frozen infinite map `Vtx ξ` (with its quiver) built from
the increments `ξ`, here of law `ν⁰`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 8.1. -/
theorem lemma_8_1 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.lemma_8_1 D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
