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
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarUniversality.Internal.Anchors.prop_1_5


/-!
# Proposition 1.5 (existence and uniqueness of the Busemann function of `M_{0,∞}`)

`paper.txt:L389-403`, PDF pp. 7-8 (re-export of [BGW26a, Theorem 1.6], the sealed `BipolarBusemann.thm_1_6`).  Almost surely the Busemann function `𝒳 : ℤ → ℤ` of `M_{0,∞}` along the boundary vertices `{x_k}_{k ∈ ℤ}` (Definition 4.1 / (1.12)) exists, and it has a measurable version.  The second conjunct strengthens the printed statement exactly as in the dependency (the paper takes a measurable version for granted).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.5 (`paper.txt:L389-403`; re-export of `BipolarBusemann.thm_1_6`): for `XDP ∈ {LDP, SDP}`, almost surely the
Busemann function of `M_{0,∞}` along `{x_k}_{k ∈ ℤ}` exists, and it has a measurable version. -/
theorem prop_1_5 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_1_5 W xdp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
