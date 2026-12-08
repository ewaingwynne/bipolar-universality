module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatDict
public import BipolarUniversality.Internal.Section7.Cor112
public import BipolarUniversality.Internal.Section7.HatPairLaw
public import BipolarUniversality.Internal.Section7.StepWalkTails

/-!
# Section 7: transfer between the two-sided law and the quadrant law (hat cell lemmas)

* `hat_lawZ_le`: if `G ⊆ {ξ | Ẑ(ξ) ∈ S}` with `Ẑ(ξ) = Zhat (shiftSeq ξ 0)`, then `P_Z(G) ≤ μ(S)` for every
  `μ` with `IsQuadrantLaw W 0 μ` (`μ` is the image of `W.lawZ` under `Ẑ`);
* `lawZ_tauS_gt_le`, `lawZ_ae_goodSeq`, `measurableSet_lawZ_tauS_gt`: the free hitting times and the good event
  read through `shiftSeq ξ 0`;
* `real_inter_ge`: a lower bound for `P(A ∩ B ∩ C)` from lower bounds for two measurable events and an almost
  sure event.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open BipolarBusemann BipolarUniversality BipolarBusemann.Internal.Section4
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218
  BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Exhaust

theorem hat_lawZ_le (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (S : Set (ℕ → Step)) (G : Set (ℤ → Step))
    (hG : G ⊆ (fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' S) : W.lawZ.real G ≤ μ.real S := by
  have hprob := quadLaw_isProb W hμ
  have hq := zl_br1_isQuadrantLaw W
  have hprob' : IsProbabilityMeasure (W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0)) :=
    quadLaw_isProb W hq
  have heq : μ = W.lawZ.map fun ξ => Zhat (shiftSeq ξ 0) :=
    (quadLaw_eq_Phat W hμ).trans (quadLaw_eq_Phat W hq).symm
  have h1 : W.lawZ ((fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹' S) ≤ μ S := by
    rw [heq]; exact Measure.le_map_apply (zl_aemeasurable_Zhat_shift W) S
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hG).trans h1)

theorem lawZ_tauS_gt_le (W : Weights) (r n : ℕ) :
    W.lawZ.real {ξ | (n : ℕ∞) < tauS r (shiftSeq ξ 0)} = W.lawN.real {ζ | (n : ℕ∞) < tauS r ζ} := by
  exact real_preimage_eq (F := fun ξ => shiftSeq ξ 0) zl_measurable_shift0 (zl_map_shift0 W)
    (measurableSet_hatTauR_gt r n)

theorem lawZ_ae_goodSeq (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ 0) :=
  ae_of_ae_map zl_measurable_shift0.aemeasurable (by rw [zl_map_shift0]; exact zl_ae_goodSeq W)

theorem measurableSet_lawZ_tauS_gt (r n : ℕ) :
    MeasurableSet {ξ : ℤ → Step | (n : ℕ∞) < tauS r (shiftSeq ξ 0)} :=
  zl_measurable_shift0 (measurableSet_hatTauR_gt r n)

/-- Lower bound for the probability of an intersection of two measurable events and a.s. event. -/
theorem real_inter_ge {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {A B C : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : ∀ᵐ x ∂P, x ∈ C) {a b : ℝ}
    (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) : 1 - (a + b) ≤ P.real (A ∩ B ∩ C) := by
  have hCc : P Cᶜ = 0 := ae_iff.1 hC
  have h1 : P.real (A ∩ B ∩ C)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    have : (A ∩ B ∩ C)ᶜ ⊆ (Aᶜ ∪ Bᶜ) ∪ Cᶜ := by
      intro x hx
      simp only [mem_compl_iff, mem_inter_iff, not_and_or] at hx
      simp only [mem_union, mem_compl_iff]
      tauto
    calc P.real (A ∩ B ∩ C)ᶜ ≤ P.real ((Aᶜ ∪ Bᶜ) ∪ Cᶜ) := measureReal_mono this
      _ ≤ P.real (Aᶜ ∪ Bᶜ) + P.real Cᶜ := measureReal_union_le _ _
      _ ≤ P.real Aᶜ + P.real Bᶜ + P.real Cᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ = P.real Aᶜ + P.real Bᶜ := by simp [Measure.real, hCc]
  have h2 : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA
  have h3 : P.real Bᶜ = 1 - P.real B := probReal_compl_eq_one_sub hB
  have h4 : P.real (A ∩ B ∩ C)ᶜ + P.real (A ∩ B ∩ C) ≥ 1 := by
    have := measureReal_union_le (μ := P) (A ∩ B ∩ C)ᶜ (A ∩ B ∩ C)
    rw [compl_union_self, probReal_univ] at this
    linarith
  linarith


end BipolarUniversality.Section7

end
