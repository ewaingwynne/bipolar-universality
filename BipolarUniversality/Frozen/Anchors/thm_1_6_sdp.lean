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
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsNegStableSubordinatorLaw
public import BipolarUniversality.Frozen.Defs.IsSpectrallyPositiveStableLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import Mathlib
import BipolarUniversality.Internal.Anchors.thm_1_6_sdp

/-! # Theorem 1.6, SDP case: scaling limit of the Busemann function

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (SDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (SDP), the rescaled
Busemann function `{k^{-2/d_S} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (a strictly `d_S/2`-stable Lévy process with only upward jumps) and the reversal
of `X|(-∞,0]` of law `μL` (a strictly `d_S/2`-stable Lévy process with skewness `-sk_S`), with `γ = gammaOf W`. -/
theorem thm_1_6_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=

  by exact BipolarUniversality.Internal.thm_1_6_sdp W X hX hB

end BipolarUniversality
