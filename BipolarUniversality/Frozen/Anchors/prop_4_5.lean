/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib
import BipolarUniversality.Internal.Anchors.prop_4_5

/-!
# Proposition 4.5 (probability of the events `E^k_{ij}`)

`paper.txt:L1719-1722`, PDF p. 29 (Proposition 4.5; events (4.8), `τ` (4.7)).  For all `i ≥ k ≥ 1` and `j ≥ 0`, `P(E^k_{ij}) = ν(-i,j) / ν(1,-1)`, for the walk `𝒵` with increments `ξ 1, ξ 2, …` (the KMSW encoding walk of `(M_{0,∞}, λ_0)`) under `W.lawZ`.  Values in `ℝ≥0∞` (`ν(1,-1) = c > 0`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.5: `P(E^k_{ij}) = ν(-i,j) / ν(1,-1)` for all `i ≥ k ≥ 1`, `j ≥ 0`. -/
theorem prop_4_5 (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    W.lawZ (EEvent k i j) = W.nuMass (Step.face i j) / W.nuMass Step.east :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_5 W k i j hk hki
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
