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
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib
import BipolarUniversality.Internal.Anchors.thm_1_9_va

/-!
# Theorem 1.9 (va): tail estimates for the LDP Busemann function

`paper.txt:L473-513`, PDF p. 9 (Theorem 1.9 (va), (1.14)-(1.17); AUTO-7).  Let XDP = LDP and let `𝒳` be the Busemann function of Proposition 1.5.  There is a constant `c_L > 0` such that as `k → ∞`: `P(𝒳(1) - 𝒳(0) < -k) = c_L k^{-d_L/2} + o(k^{-d_L/2})` (1.14), `P(𝒳(0) - 𝒳(-1) > k) = c_L^+ k^{-d_L/2} + o(k^{-d_L/2})` (1.15), `P(𝒳(0) - 𝒳(-1) < -k) = c_L^- k^{-d_L/2} + o(k^{-d_L/2})` (1.16), where `c_L^+ = c_L σ_L σ_R / (2 ν(1,-1))` and `c_L^- = -ρ c_L σ_L σ_R / ν(1,-1)` (1.17) (substituted below).
One anchor with a shared witness `c_L`; `d_L = dL (gammaOf W)`, `σ_L, σ_R, ρ` the frozen `sigmaL, sigmaR, rho`, `ν(1,-1) = nuMass east`; `k → ∞` over real `k`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Theorem 1.9 (va): for every measurable version `X` of the LDP Busemann function there is `c_L > 0` with (1.14)-(1.16),
the constants `c_L^±` of (1.17) being substituted. -/
theorem thm_1_9_va (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cL : ℝ, 0 < cL ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.thm_1_9_va W X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
