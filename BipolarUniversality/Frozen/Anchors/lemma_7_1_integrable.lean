/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.KMSW.tauR
public import BipolarBusemann.Frozen.KMSW.eventR
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
import BipolarUniversality.Internal.Anchors.lemma_7_1_integrable

/-!
# Lemma 7.1, (7.4)

`paper.txt:L4646-4674`, PDF p. 73. `Z = (L, R)` is the walk with i.i.d. `ν`-steps from `(0,0)`, `τ` the first `n ≥ 1`
with `R(n) = -r` (frozen `tauR r`), `E = {L(n) ≥ 0 ∀ n ∈ [0,τ]}` (frozen `eventR r`). Claim (7.4):
`E[L(τ) + 1 | E] < ∞`. Claim (7.3) is exactly the sealed `BipolarBusemann.lemma_2_18` ([BGW26a, Lemma 2.18], as the
paper says) and is re-used, not restated. `.toNat` is exact on `E`, where `L(τ) ≥ 0`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 7.1 (7.4): `E[L(τ) + 1 | E] < ∞`. -/
theorem lemma_7_1_integrable (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ ξ, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)
      ∂(cond W.lawZ (eventR r)) < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.lemma_7_1_integrable W r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
