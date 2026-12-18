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
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib
public import BipolarUniversality.Frozen.Defs.laplacePsi
public import BipolarUniversality.Frozen.Defs.laplacePhi
import BipolarUniversality.Internal.Anchors.prop_2_3

/-! # Proposition 2.3 (Laplace expansions for the SDP case)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Proposition 2.3: for measurable versions `X` (along `{x_k}`) and `Y` (along `{y_k}`) of the SDP Busemann functions, there is
`c_s > 0` with (2.6) and (2.7). -/
theorem prop_2_3 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cs : ℝ, 0 < cs ∧
      ((fun y : ℝ => laplacePsi W XDPKind.sdp X y -
          (1 + ((cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dS (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.sdp Y y -
          (1 + (((W.sigmaR / W.sigmaL) * cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dS (gammaOf W) / 2)) :=

  by exact BipolarUniversality.Internal.prop_2_3 W X hX hBX Y hY hBY

end BipolarUniversality
