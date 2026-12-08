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
import BipolarUniversality.Internal.Anchors.prop_4_6

/-!
# Proposition 4.6 (conditional independence of three Busemann increments)

`paper.txt:L1875-1906`, PDF pp. 31-32 (Proposition 4.6, (4.9), Figure 5).  Suppose `ν(-i,j) > 0`, so that `P(E^k_{ij}) > 0` (Proposition 4.5).  Conditioning on `E^k_{ij}`, the three random variables `I_{x_0,y_{i+1-k}} = 𝒴(0) - 𝒴(i+1-k)`, `I_{y_{i+1-k},x_{-1}} = 𝒴(i+1-k) - 𝒳(-1)`, `I_{z_0,z_1} = 𝒴_{-1}(0) - 𝒴_{-1}(1)` are jointly independent; moreover their conditional laws are those of `𝒴'(0) - 𝒴'(i+1-k)`, `𝒳'(j+1) - 𝒳'(0)`, `𝒴''(0) - 𝒴''(1)` for independent copies `𝒴', 𝒴''` of `𝒴` and `𝒳'` of `𝒳`, independent of all events `E^k_{ij}`.
Formalization (for measurable versions `X`, `Y`, `Y₁` of `𝒳`, `𝒴`, `𝒴_{-1}`): under `cond W.lawZ (E^k_{ij})` the three functions are jointly independent (`iIndepFun`), and each has the same law as the corresponding unconditional function under `W.lawZ`.  By the joint independence this is exactly "the conditional law is the product law of independent copies, independent of the events".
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_6 W xdp X hX hBX Y hY hBY Y₁ hY₁ hBZ k i j hk hki hν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
