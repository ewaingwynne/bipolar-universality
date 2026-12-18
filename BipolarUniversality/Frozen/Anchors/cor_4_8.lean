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
import BipolarUniversality.Internal.Anchors.cor_4_8

/-! # Corollary 4.8 (decomposition of `𝒳(0) - 𝒳(-1)`)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Corollary 4.8. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`: conditionally on `E^k_{ij}` (on which `(A,B) = (i+1-k, j+1)`),
`𝒳(0) - 𝒳(-1) =ᵈ -𝒴'(i+1-k) + 𝒳'(j+1)` with `𝒴', 𝒳'` independent copies of `𝒴`, `𝒳`. -/
theorem cor_4_8 (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    (cond W.lawZ (EEvent k i j)).map (fun ξ => X ξ 0 - X ξ (-1)) =
      (W.lawZ.prod W.lawZ).map
        (fun p : (ℤ → Step) × (ℤ → Step) => -(Y p.1 (i + 1 - k)) + X p.2 (j + 1)) :=

  by exact BipolarUniversality.Internal.cor_4_8 W xdp X hX hBX Y hY hBY k i j hk hki hν

end BipolarUniversality
