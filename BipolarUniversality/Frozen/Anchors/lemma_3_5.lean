/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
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

/-!
# Lemma 3.5 (KMSW bijection and law of the encoded map, for walks with steps in a subset `𝒥`)

`paper.txt:L1526-1553`, PDF p. 26 (Lemma 3.5, [KMSW19, Theorem 2], [BGW26a, Theorem 2.5 and Corollary 2.6]).  Let `𝒥 ⊆ 𝓘` contain the step `(1,-1)` (`Step.east`) and let `ℓ, r, n ≥ 1`.
(1) The KMSW procedure restricts to a bijection between (a) walks with increments in `𝒥` that start at `(0,0)`, end at `(ℓ-1,-r+1)`, have `n-1` steps and stay in `[0,∞) × [-r+1,∞)` (`ConeWalk n ℓ r` with all steps in `𝒥`), and (b) bipolar-oriented maps with `n` edges, `ℓ` left and `r` right boundary edges, whose non-external faces all have types `(y+1,-x+1)` with `(x,y) ∈ 𝒥 \ {(1,-1)}` (`FacesIn 𝒥`).
(2) If the walk `Z|[0,n-1]` with i.i.d. steps of law `ν`, conditioned on all increments lying in `𝒥`, on ending at `(ℓ-1,-r+1)` and on staying in the cone, is an event of positive probability, then the image `M_n` of `Z` under the KMSW procedure has law (3.5): `P(M_n = 𝔪) = (C^𝒥_{n,ℓ,r})⁻¹ ∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,-x+1})^{f_{y+1,-x+1}(𝔪)}` for every map `𝔪` as in (1)(b), for a normalizing constant `C^𝒥_{n,ℓ,r} > 0`.
The two conjuncts share only the data `(𝒥, n, ℓ, r)` (no shared witness).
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.lemma_3_5 W 𝒥 h𝒥 n ℓ r hn hℓ hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
