/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Thm16.Ldp
public import BipolarUniversality.Frozen.Anchors.thm_1_9_va

/-!
# Theorem 1.6 (LDP), assembly

`thm_1_6_ldp_proof`: the conditional `Thm16.thm_1_6_ldp_of_thm_1_9` applied to the sealed `thm_1_9_va`.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

theorem thm_1_6_ldp_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=
  thm_1_6_ldp_of_thm_1_9 W X hX hB (BipolarUniversality.thm_1_9_va W X hX hB)

end BipolarUniversality.Thm16
