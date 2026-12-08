/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Thm16.Sdp
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb_centered

/-!
# Theorem 1.6 (SDP), assembly

`thm_1_6_sdp_proof`: the conditional `Thm16.thm_1_6_sdp_of_thm_1_9` applied to the sealed `thm_1_9_vb` and
`thm_1_9_vb_centered`.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

theorem thm_1_6_sdp_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=
  thm_1_6_sdp_of_thm_1_9 W X hX hB (BipolarUniversality.thm_1_9_vb W X hX hB)
    (BipolarUniversality.thm_1_9_vb_centered W X hX hB)

end BipolarUniversality.Thm16
