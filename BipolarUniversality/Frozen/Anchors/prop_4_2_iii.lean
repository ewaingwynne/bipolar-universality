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
import BipolarUniversality.Internal.Anchors.prop_4_2_iii

/-! # Proposition 4.2 (iii): bounds on the increments of `𝒴`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (iii) ([BGW26a, Proposition 1.8 (iii)]): almost surely, for all `k ≥ 1`, the LDP increment of `𝒴` is
`≤ -1` and the SDP increment is `≥ -1`. -/
theorem prop_4_2_iii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) :=

  by exact BipolarUniversality.Internal.prop_4_2_iii W xdp Y hY hB

end BipolarUniversality
