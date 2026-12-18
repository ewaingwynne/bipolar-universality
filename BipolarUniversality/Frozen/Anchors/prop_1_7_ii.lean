/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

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
import BipolarUniversality.Internal.Anchors.prop_1_7_ii

/-! # Proposition 1.7 (ii): stationary increments

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (ii) ([BGW26a, Theorem 1.7 (ii)]): stationary increments for `k ≥ 1` and for `k ≤ 0`. -/
theorem prop_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) :=

  by exact BipolarUniversality.Internal.prop_1_7_ii W xdp X hX hB

end BipolarUniversality
