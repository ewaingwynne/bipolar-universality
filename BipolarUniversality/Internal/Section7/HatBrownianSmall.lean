module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatFcltPort

/-!
# Section 7: small-time behaviour of the conditioned limit path

For the second coordinate `X = ρ A + sqrt (1 - ρ²) B₃` of the limit path of `lemma_3_11` (on the product Wiener
space `Wiener4`), `X(0) = 0` and `X` is continuous, hence
`P(X reaches `-c` (up to any `η`) on `[0, a]) → 0` as `a → 0` (`hat_w4_small_time`).  The event is
sandwiched in a measurable event indexed by rationals, to which continuity from above applies.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Brownian

/-- second coordinate of the conditioned limit path -/
noncomputable def hatLimX (ρ : ℝ) (ω : Wiener4) (t : ℝ≥0) : ℝ := (conditionedLimitPath ρ w4B ω t).2

theorem continuous_hatLimX (ρ : ℝ) (ω : Wiener4) : Continuous (hatLimX ρ ω) := by
  unfold hatLimX conditionedLimitPath
  have := fun j => continuous_w4B j ω
  fun_prop

theorem hatLimX_zero (ρ : ℝ) (ω : Wiener4) : hatLimX ρ ω 0 = 0 := by
  simp [hatLimX, conditionedLimitPath, w4B_zero]

theorem measurable_hatLimX (ρ : ℝ) (t : ℝ≥0) : Measurable (hatLimX ρ · t) := by
  unfold hatLimX conditionedLimitPath
  have := fun j => measurable_w4B j t
  fun_prop

def hatSmallSet (ρ c : ℝ) (k : ℕ) : Set Wiener4 :=
  {ω | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ 1 / (k + 1) ∧ hatLimX ρ ω (q : ℝ).toNNReal < -c / 2}

theorem measurableSet_hatSmallSet (ρ c : ℝ) (k : ℕ) : MeasurableSet (hatSmallSet ρ c k) := by
  have : hatSmallSet ρ c k = ⋃ q : ℚ, {ω | 0 ≤ q ∧ (q : ℝ) ≤ 1 / (k + 1) ∧ hatLimX ρ ω (q : ℝ).toNNReal < -c / 2} := by
    ext ω; simp [hatSmallSet]
  rw [this]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases h : 0 ≤ q ∧ (q : ℝ) ≤ 1 / (k + 1)
  · simp only [h.1, h.2, true_and]
    exact measurableSet_lt (measurable_hatLimX ρ _) measurable_const
  · have : {ω : Wiener4 | 0 ≤ q ∧ (q : ℝ) ≤ 1 / (k + 1) ∧ hatLimX ρ ω (q : ℝ).toNNReal < -c / 2} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; tauto
    rw [this]; exact MeasurableSet.empty

theorem antitone_hatSmallSet (ρ c : ℝ) : Antitone (hatSmallSet ρ c) := by
  intro j k hjk ω ⟨q, hq0, hq1, hq2⟩
  refine ⟨q, hq0, hq1.trans ?_, hq2⟩
  gcongr

theorem iInter_hatSmallSet (ρ : ℝ) {c : ℝ} (hc : 0 < c) : ⋂ k, hatSmallSet ρ c k = ∅ := by
  ext ω
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  have hcont := (continuous_hatLimX ρ ω).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont (c / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun ⟨q, hq0, hq1, hq2⟩ => ?_⟩
  have hq : dist ((q : ℝ).toNNReal) 0 < δ := by
    rw [NNReal.dist_eq]
    have hq0' : (0:ℝ) ≤ q := by exact_mod_cast hq0
    simp only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ hq0', abs_of_nonneg hq0']
    linarith
  have := h hq
  rw [hatLimX_zero, Real.dist_eq] at this
  have := (abs_lt.1 this).1
  linarith

theorem hat_reach_subset_small {ρ c : ℝ} (hc : 0 < c) {a : ℝ≥0} {k : ℕ} (hak : (a : ℝ) ≤ 1 / (k + 1))
    {ω : Wiener4} (hω : (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath ρ w4B ω) : HatPathSp) ∈ hatReachLE (Set.Icc 0 a) (-c)) :
    ω ∈ hatSmallSet ρ c k := by
  obtain ⟨t, ⟨-, hta⟩, ht⟩ := hω (c / 4) (by linarith)
  change hatLimX ρ ω t ≤ -c + c / 4 at ht
  have hcont := (continuous_hatLimX ρ ω).continuousAt (x := t)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont (c / 4) (by linarith)
  have htpos : (0 : ℝ) < t := by
    rcases (bot_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at ht
      change hatLimX ρ ω 0 ≤ _ at ht
      rw [hatLimX_zero] at ht
      linarith
    · exact_mod_cast h0
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max ((t:ℝ) - δ) 0 < t from max_lt (by linarith) htpos)
  have hq0 : (0:ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  refine ⟨q, by exact_mod_cast hq0.le, ?_, ?_⟩
  · have : (t : ℝ) ≤ a := by exact_mod_cast hta
    linarith
  · have hd : dist ((q : ℝ).toNNReal) t < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0.le, abs_lt]
      have := lt_of_le_of_lt (le_max_left _ _) hq1
      constructor <;> linarith
    have := h hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]

theorem hat_w4_small_time {ρ c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, w4Measure.real {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath ρ w4B ω) : HatPathSp) ∈
          hatReachLE (Set.Icc 0 (Real.toNNReal (1 / (k + 1)))) (-c)} ≤ ε := by
  have hT := tendsto_measure_iInter_atTop (μ := w4Measure)
    (fun k => (measurableSet_hatSmallSet ρ c k).nullMeasurableSet) (antitone_hatSmallSet ρ c)
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_hatSmallSet ρ hc, measure_empty] at hT
  have := (hT.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε))).exists
  obtain ⟨k, hk⟩ := this
  refine ⟨k, ?_⟩
  have hsub : {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath ρ w4B ω) : HatPathSp) ∈
          hatReachLE (Set.Icc 0 (Real.toNNReal (1 / (k + 1)))) (-c)} ⊆ hatSmallSet ρ c k := by
    intro ω hω
    refine hat_reach_subset_small hc ?_ hω
    rw [Real.coe_toNNReal _ (by positivity)]
  have := (measure_mono hsub).trans_lt hk
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hε.le this.le

end BipolarUniversality.Section7

end
