/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
import BipolarUniversality.Internal.Anchors.prop_4_7

/-!
# Proposition 4.7 (independence of the two sides of the leftmost geodesic)

`paper.txt:L1907-1911`, PDF p. 32 (re-export of [BGW26a, Proposition 3.7 and Lemma 4.5]: the sealed `BipolarBusemann.prop_3_7` for the quadrant and the internal `BipolarBusemann.Internal.Section4.lemma45` for `M_{0,∞}`).  For every `k ∈ ℤ`, with `P_{x_k}` the leftmost XDP geodesic in `M_{0,∞}` from `x_k` to `∞`, the submaps `M̌^L_{x_k,∞}` and `M̌^R_{x_k,∞}` of `M_{0,∞}` lying to the left and to the right of `P_{x_k}` (including the vertices and edges on `P_{x_k}`) are independent.  They are random rooted maps (points of `Option LocalMap`; `none` if undefined); the first conjunct (almost sure definedness) is the one of the dependency.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.7 ([BGW26a, Proposition 3.7 and Lemma 4.5]): for every `k ∈ ℤ`, the submaps of `M_{0,∞}` to the left
(`side = true`) and to the right (`side = false`) of the leftmost (`left = true`) XDP geodesic from `x_k` to `∞` are almost
surely defined and independent. -/
theorem prop_4_7 (W : Weights) (xdp : XDPKind) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap true xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap true xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap true xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap true xdp false (shiftSeq ξ 0) k) W.lawZ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_7 W xdp k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
