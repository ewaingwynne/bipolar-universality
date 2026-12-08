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
import BipolarUniversality.Internal.Anchors.prop_1_7_iii

/-!
# Proposition 1.7 (iii): bounds on the increments for `k ≥ 1`

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_iii`).  In the LDP case `𝒳(k) - 𝒳(k-1) ≤ -1` for `k ≥ 1`; in the SDP case `𝒳(k) - 𝒳(k-1) ≥ -1` for `k ≥ 1` (almost surely).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (iii) ([BGW26a, Theorem 1.7 (iii)]): almost surely, for all `k ≥ 1`, the LDP increment is `≤ -1`
and the SDP increment is `≥ -1`. -/
theorem prop_1_7_iii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_1_7_iii W xdp X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
