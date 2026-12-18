/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarUniversality.Frozen.Defs.FacesIn
public import BipolarUniversality.Frozen.Defs.weightRepJ
public import Mathlib
import BipolarUniversality.Internal.Anchors.lemma_3_5

/-! # Lemma 3.5 (KMSW bijection and law of the encoded map, for walks with steps in a subset `𝒥`)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- Lemma 3.5. For `𝒥 ∋ (1,-1)` and `n, ℓ, r ≥ 1`: (1) the KMSW procedure restricts to a bijection between the cone walks
with all steps in `𝒥` and the classes of `M_{n,ℓ,r}` with only `𝒥`-faces; (2) if the conditioning event (all steps in `𝒥`, end
point, cone) has positive probability, the image of the walk under the KMSW procedure has the law (3.5) for some
normalizing constant `C > 0`. -/
theorem lemma_3_5 (W : Weights) (𝒥 : Set Step) (h𝒥 : Step.east ∈ 𝒥) (n ℓ r : ℕ)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    ((∀ w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) →
        ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c ∧ FacesIn 𝒥 c) ∧
      (∀ c : Mnlr n ℓ r, FacesIn 𝒥 c →
        ∃! w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) ∧ KReps (runSteps w.1) c)) ∧
    (0 < W.lawZ (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥}) →
      ∃ C : NNReal, 0 < C ∧ ∀ M : Rep n ℓ r, FacesIn 𝒥 (Quotient.mk (isoSetoid n ℓ r) M) →
        ProbabilityTheory.cond W.lawZ
            (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥})
            {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) (Quotient.mk (isoSetoid n ℓ r) M)} =
          (C : ENNReal)⁻¹ * (weightRepJ W.ω 𝒥 M : ENNReal)) :=

  by exact BipolarUniversality.Internal.lemma_3_5 W 𝒥 h𝒥 n ℓ r hn hℓ hr

end BipolarUniversality
