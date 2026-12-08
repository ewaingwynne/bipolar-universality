module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairLaw
public import BipolarUniversality.Internal.Section7.HatLdpLower
public import BipolarUniversality.Internal.Sec7Base.Def72Prob

/-!
# Section 7: transfer of hat-stage events to `uTiltedLaw` through the atoms of Lemma 7.4

If every marked class `p` that occurs as the hat pair of a good quadrant walk `ζ` in an event `E` lies in a set
`G` of marked classes, then `μ.real E ≤ (uTiltedLaw W r).real G` (`hat_transfer_class`): `E` is almost surely
contained in the disjoint union of the atoms `hatSet r hr p`, `p ∈ G`, whose masses are
`uTiltedLaw W r {p}` (`lemma_7_4_law`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory BipolarBusemann.Internal.Section4

theorem hat_transfer_class (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (r : ℕ) (hr : 1 ≤ r) (E : Set (ℕ → Step)) (G : Set (MRightMarked r))
    (hsub : ∀ ζ ∈ E, (∀ j, 0 ≤ (ZwalkN ζ j).1) → (∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) →
      ∀ p, HatPairIs r ζ p → p ∈ G) :
    μ.real E ≤ (uTiltedLaw W r).real G := by
  have hcount : Countable (MRightMarked r) := by
    unfold MRightMarked; infer_instance
  have hae := BipolarBusemann.Internal.Section4.ae_qbGood W hμ
  have hdisj : Pairwise (Function.onFun Disjoint (hatSet r hr)) := fun p p' hpp' =>
    Set.disjoint_left.2 fun ζ h h' => hatSet_unique r hr h h'  |> fun e => hpp' e
  obtain ⟨hlaw, -⟩ := lemma_7_4_law W μ hμ r hr
  have h1 : μ E ≤ μ (⋃ p ∈ G, hatSet r hr p) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with ζ hg hζ
    obtain ⟨hL, hR, -⟩ := hat_good_data hg r hr
    obtain ⟨p, hp⟩ := exists_hatSet_of_good r hr hg
    have := hsub ζ hζ hL hR p ((hatPairIs_iff r hr hg p).2 hp)
    exact Set.mem_biUnion this hp
  have hGc : G.Countable := Set.to_countable G
  have h2 : μ (⋃ p ∈ G, hatSet r hr p) = ∑' p : G, μ (hatSet r hr p) :=
    measure_biUnion hGc (fun p _ q _ hpq => hdisj hpq) (fun p _ => measurableSet_hatSet r hr p)
  have h3 : uTiltedLaw W r G = ∑' p : G, uTiltedLaw W r {(p : MRightMarked r)} := by
    have : G = ⋃ p ∈ G, ({p} : Set (MRightMarked r)) := by simp
    conv_lhs => rw [this]
    exact measure_biUnion hGc (fun p _ q _ hpq => by simpa using hpq)
      (fun p _ => MeasurableSpace.measurableSet_top)
  have h4 : ∑' p : G, μ (hatSet r hr p) = ∑' p : G, uTiltedLaw W r {(p : MRightMarked r)} := by
    refine tsum_congr fun p => ?_
    have hiff : {ζ | HatPairIs r ζ p} =ᵐ[μ] hatSet r hr p := Filter.eventuallyEqSet_iff.2
      (hae.mono fun ζ hg => hatPairIs_iff r hr hg p)
    rw [← hlaw p, measure_congr hiff]
  have hfin := (Sec7Base.def_7_2_prob_proof W r hr)
  have := quadLaw_isProb W hμ
  calc μ.real E = (μ E).toReal := rfl
    _ ≤ (μ (⋃ p ∈ G, hatSet r hr p)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) h1
    _ = (uTiltedLaw W r G).toReal := by rw [h2, h4, h3]
    _ = (uTiltedLaw W r).real G := rfl

end BipolarUniversality.Section7

end
