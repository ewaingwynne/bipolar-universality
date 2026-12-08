module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.IdentDistrib

/-!
# Lemma 6.3, first half: a mean that is not `≤ 0` forces `S_n → ∞`

Source: `paper.txt:L3624-L3640` (Lemma 6.3, "This implies that `E[X] ≤ 0`"), PDF p. 57.

If `D_i` are identically distributed, pairwise independent, `≥ -1` almost surely, and the partial sums
`∑_{i<n} D_i` are almost surely negative infinitely often, then `D_0` is integrable with mean `≤ 0`.
Proof: otherwise some truncation `min (D_0, M)` has positive mean (`exists_truncation_pos`, by monotone
convergence), and the strong law of large numbers for the truncations (`strong_law_ae_real`) makes the
partial sums eventually positive.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open Function

namespace BipolarUniversality.Sec6

theorem exists_truncation_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → ℝ} (hD : Measurable D) (hge : ∀ᵐ ω ∂μ, -1 ≤ D ω)
    (hnot : ¬ (Integrable D μ ∧ ∫ ω, D ω ∂μ ≤ 0)) :
    ∃ M : ℕ, 0 < ∫ ω, min (D ω) M ∂μ := by
  -- lintegral of D + 1
  set L : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (D ω + 1) ∂μ with hL
  have hL1 : 1 < L := by
    by_cases hint : Integrable D μ
    · have hpos : 0 < ∫ ω, D ω ∂μ := by
        by_contra h
        exact hnot ⟨hint, not_lt.1 h⟩
      have hint1 : Integrable (fun ω => D ω + 1) μ := hint.add (integrable_const 1)
      have : L = ENNReal.ofReal (∫ ω, (D ω + 1) ∂μ) := by
        rw [hL, ofReal_integral_eq_lintegral_ofReal hint1]
        filter_upwards [hge] with ω hω
        simp only [Pi.zero_apply]; linarith
      rw [this, integral_add hint (integrable_const 1)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    · have : L = ⊤ := by
        by_contra hne
        apply hint
        have h1 : Integrable (fun ω => D ω + 1) μ := by
          refine (lintegral_ofReal_ne_top_iff_integrable (hD.add_const 1).aestronglyMeasurable ?_).1 hne
          filter_upwards [hge] with ω hω using by simp only [Pi.zero_apply]; linarith
        exact (h1.sub (integrable_const (1:ℝ))).congr (Eventually.of_forall fun ω => by simp)
      rw [this]; exact ENNReal.one_lt_top
  -- monotone convergence
  have hsup : L = ⨆ M : ℕ, ∫⁻ ω, ENNReal.ofReal (min (D ω) M + 1) ∂μ := by
    rw [hL, ← lintegral_iSup]
    · congr 1; ext ω
      apply le_antisymm
      · obtain ⟨M, hM⟩ := exists_nat_ge (D ω)
        exact le_iSup_of_le M (by rw [min_eq_left hM])
      · exact iSup_le fun M => ENNReal.ofReal_le_ofReal (by linarith [min_le_left (D ω) (M:ℝ)])
    · intro M; exact ENNReal.measurable_ofReal.comp ((hD.min measurable_const).add_const 1)
    · intro M N hMN ω
      apply ENNReal.ofReal_le_ofReal
      have : (M:ℝ) ≤ N := by exact_mod_cast hMN
      linarith [min_le_min_left (D ω) this]
  rw [hsup] at hL1
  obtain ⟨M, hM⟩ := lt_iSup_iff.1 hL1
  refine ⟨M, ?_⟩
  have hM0 : (-1 : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hint : Integrable (fun ω => min (D ω) M + 1) μ := by
    refine Integrable.of_bound (C := (M : ℝ) + 1)
      ((hD.min measurable_const).add_const 1).aestronglyMeasurable ?_
    filter_upwards [hge] with ω hω
    have h1 := le_min hω hM0
    have h2 := min_le_right (D ω) (M : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hnn : 0 ≤ᵐ[μ] fun ω => min (D ω) M + 1 := by
    filter_upwards [hge] with ω hω
    have h1 := le_min hω hM0
    simp only [Pi.zero_apply]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hM
  have hM' : 1 < ∫ ω, (min (D ω) M + 1) ∂μ := by
    rw [← ENNReal.ofReal_one] at hM
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 hM
  have hmin : Integrable (fun ω => min (D ω) M) μ :=
    (hint.sub (integrable_const (1:ℝ))).congr (Eventually.of_forall fun ω => by simp)
  rw [integral_add hmin (integrable_const 1)] at hM'
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hM'
  linarith

theorem integrable_mean_nonpos_of_infinitely_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (D i))
    (hge : ∀ i, ∀ᵐ ω ∂μ, -1 ≤ D i ω)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on D)) (hident : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hneg : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ∑ i ∈ range n, D i ω < 0) :
    Integrable (D 0) μ ∧ ∫ ω, D 0 ω ∂μ ≤ 0 := by
  by_contra hnot
  obtain ⟨M, hM⟩ := exists_truncation_pos (hm 0) (hge 0) hnot
  set φ : ℝ → ℝ := fun x => min x M with hφ
  have hφm : Measurable φ := measurable_id.min measurable_const
  set Z : ℕ → Ω → ℝ := fun i ω => φ (D i ω) with hZ
  have hZ0 : Integrable (Z 0) μ := by
    refine Integrable.of_bound (C := max (M : ℝ) 1) ((hφm.comp (hm 0)).aestronglyMeasurable) ?_
    filter_upwards [hge 0] with ω hω
    have h1 : -1 ≤ φ (D 0 ω) := le_min hω (by have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith)
    have h2 : φ (D 0 ω) ≤ M := min_le_right _ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> [linarith [le_max_right (M : ℝ) 1]; linarith [le_max_left (M : ℝ) 1]]
  have hZind : Pairwise ((· ⟂ᵢ[μ] ·) on Z) := fun i j hij => (hindep hij).comp hφm hφm
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i => (hident i).comp hφm
  have hlaw := strong_law_ae_real Z hZ0 hZind hZid
  have hmean : ∫ ω, Z 0 ω ∂μ = ∫ ω, min (D 0 ω) M ∂μ := rfl
  have hF : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hlaw, hneg] with ω h1 h2
    have h3 : ∀ᶠ n : ℕ in atTop, 0 < (∑ i ∈ range n, Z i ω) / n :=
      h1.eventually (lt_mem_nhds (by rw [hmean]; exact hM))
    have h4 : ∀ᶠ n : ℕ in atTop, 0 < ∑ i ∈ range n, D i ω := by
      filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have : 0 < ∑ i ∈ range n, Z i ω := by
        by_contra hh
        have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) hn0'.le
        linarith
      exact this.trans_le (sum_le_sum fun i _ => min_le_left _ _)
    obtain ⟨n, hn1, hn2⟩ := (h4.and_frequently h2).exists
    linarith
  obtain ⟨_, h⟩ := hF.exists
  exact h

end BipolarUniversality.Sec6
