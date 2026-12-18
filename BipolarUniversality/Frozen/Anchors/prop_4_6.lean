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
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib
import BipolarUniversality.Internal.Anchors.prop_4_6

/-! # Proposition 4.6 (conditional independence of three Busemann increments)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.6. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`, under `W.lawZ` conditioned on `E^k_{ij}` the increments
`𝒴(0) - 𝒴(i+1-k)`, `𝒴(i+1-k) - 𝒳(-1)`, `𝒴_{-1}(0) - 𝒴_{-1}(1)` are jointly independent and have the laws of
`𝒴'(0) - 𝒴'(i+1-k)`, `𝒳'(j+1) - 𝒳'(0)`, `𝒴''(0) - 𝒴''(1)` respectively (the unconditional laws of the same functions). -/
theorem prop_4_6 (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBZ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    iIndepFun ![fun ξ => Y ξ 0 - Y ξ (i + 1 - k), fun ξ => Y ξ (i + 1 - k) - X ξ (-1),
        fun ξ => Y₁ ξ 0 - Y₁ ξ 1] (cond W.lawZ (EEvent k i j)) ∧
    IdentDistrib (fun ξ => Y ξ 0 - Y ξ (i + 1 - k)) (fun ξ => Y ξ 0 - Y ξ (i + 1 - k))
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y ξ (i + 1 - k) - X ξ (-1)) (fun ξ => X ξ (j + 1) - X ξ 0)
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y₁ ξ 0 - Y₁ ξ 1) (fun ξ => Y ξ 0 - Y ξ 1)
      (cond W.lawZ (EEvent k i j)) W.lawZ :=

  by exact BipolarUniversality.Internal.prop_4_6 W xdp X hX hBX Y hY hBY Y₁ hY₁ hBZ k i j hk hki hν

end BipolarUniversality
