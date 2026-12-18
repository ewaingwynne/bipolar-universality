/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap
import BipolarUniversality.Internal.Anchors.prop_4_7

/-! # Proposition 4.7 (independence of the two sides of the leftmost geodesic)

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

  by exact BipolarUniversality.Internal.prop_4_7 W xdp k

end BipolarUniversality
