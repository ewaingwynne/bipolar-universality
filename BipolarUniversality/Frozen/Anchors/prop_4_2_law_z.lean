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
import BipolarUniversality.Internal.Anchors.prop_4_2_law_z

/-! # Proposition 4.2, last claim: `𝒴_{-1} =ᵈ 𝒴`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2, last claim ([BGW26a, Proposition 1.8]): for measurable versions `Y` of the Busemann function along
`{y_k}_{k ≥ 0}` and `Y₁` of the Busemann function `𝒴_{-1}` along `{z_k}_{k ≥ 0}`, `𝒴_{-1} =ᵈ 𝒴`. -/
theorem prop_4_2_law_z (W : Weights) (xdp : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ :=

  by exact BipolarUniversality.Internal.prop_4_2_law_z W xdp Y hY hBY Y₁ hY₁ hBY₁

end BipolarUniversality
