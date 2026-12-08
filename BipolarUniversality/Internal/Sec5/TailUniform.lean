/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.TailAlg

/-!
# Uniform tail bound for sums (5.46)

`paper.txt:L3470-3499`, PDF pp. 55-56.  If `U₀, U₁, …` are a.s. non-negative with
`P(U_r > t) ≤ K t^{-ν}` for all `t ≥ 1` (`0 < ν < 1`) then there is `C` with
`P(∑_{r<a} U_r > k) ≤ C a k^{-ν}` for all `a` and `k ≥ 1` (`tail_sum_bound`).
The proof is the union bound plus Markov's inequality on the truncated sums, using the truncated
first moment bound `E[U 1{U ≤ k}] ≤ K' k^{1-ν}` (`integral_truncAt_le`).
-/

@[expose] public section

namespace BipolarUniversality.Sec5

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

section

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A tail limit gives a global tail bound for `t ≥ 1`. -/
theorem TailLim.exists_bound {U : Ω → ℝ} {ν c : ℝ} (hν : 0 < ν) (h : TailLim μ U ν c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < U ω} ≤ K * t ^ (-ν) := by
  have h2 : Tendsto (fun k : ℝ => k ^ ν * μ.real {ω | k < U ω}) atTop (𝓝 c) := h
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (lt_add_one c)))
  set T := max t₀ 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTν : 0 ≤ T ^ ν := Real.rpow_nonneg (by linarith) _
  have hK0 : 0 ≤ max (c + 1) (T ^ ν) := le_trans hTν (le_max_right _ _)
  refine ⟨max (c + 1) (T ^ ν), hK0, ?_⟩
  intro t ht
  have htpos : 0 < t := by linarith
  have hrp : 0 < t ^ (-ν) := Real.rpow_pos_of_pos htpos _
  by_cases hbig : T ≤ t
  · have h3 := ht₀ t (le_trans (le_max_left _ _) hbig)
    have e : μ.real {ω | t < U ω} = t ^ (-ν) * (t ^ ν * μ.real {ω | t < U ω}) := by
      rw [← mul_assoc, ← Real.rpow_add htpos]; simp
    rw [e, mul_comm]
    exact mul_le_mul (le_trans h3.le (le_max_left _ _)) le_rfl hrp.le hK0
  · push Not at hbig
    have h1 : μ.real {ω | t < U ω} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ T ^ ν * t ^ (-ν) := by
      have : T ^ ν * t ^ (-ν) = (T / t) ^ ν := by
        rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv, Real.div_rpow (by linarith) htpos.le]
      rw [this]
      exact Real.one_le_rpow (by rw [le_div_iff₀ htpos]; linarith) hν.le
    calc μ.real {ω | t < U ω} ≤ 1 := h1
      _ ≤ T ^ ν * t ^ (-ν) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hrp.le

/-- `∑_{m=1}^{n} m^{-ν} ≤ n^{1-ν} / (1-ν)`. -/
theorem sum_rpow_neg_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1) ^ (-ν) ≤ (n : ℝ) ^ (1 - ν) / (1 - ν) := by
  have hs : 0 < 1 - ν := by linarith
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow hs.ne']; simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb : ((1 : ℝ) + (-(1 / ((n : ℝ) + 1)))) ^ (1 - ν) ≤
        1 + (1 - ν) * (-(1 / ((n : ℝ) + 1))) := by
      apply rpow_one_add_le_one_add_mul_self
      · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hn1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        linarith
      · exact hs.le
      · linarith
    have e1 : (1 : ℝ) + (-(1 / ((n : ℝ) + 1))) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp; ring
    rw [e1, Real.div_rpow (Nat.cast_nonneg n) hn1.le] at hb
    have e2 : ((n : ℝ) + 1) ^ (1 - ν) = ((n : ℝ) + 1) ^ (-ν) * ((n : ℝ) + 1) := by
      rw [show (1 - ν) = -ν + 1 by ring, Real.rpow_add hn1, Real.rpow_one]
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - ν) := Real.rpow_pos_of_pos hn1 _
    have h3 : (n : ℝ) ^ (1 - ν) ≤ ((n : ℝ) + 1) ^ (1 - ν) *
        (1 + (1 - ν) * (-(1 / ((n : ℝ) + 1)))) := by
      have := mul_le_mul_of_nonneg_left hb hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    have h4 : ((n : ℝ) + 1) ^ (1 - ν) * (1 + (1 - ν) * (-(1 / ((n : ℝ) + 1)))) =
        ((n : ℝ) + 1) ^ (1 - ν) - (1 - ν) * ((n : ℝ) + 1) ^ (-ν) := by
      rw [e2]; field_simp; ring
    push_cast
    have h5 : (n : ℝ) ^ (1 - ν) / (1 - ν) + ((n : ℝ) + 1) ^ (-ν) ≤
        ((n : ℝ) + 1) ^ (1 - ν) / (1 - ν) := by
      rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
      linarith
    linarith

/-- The truncation `U 1{U ≤ k}`. -/
noncomputable def truncAt (U : Ω → ℝ) (k : ℝ) (ω : Ω) : ℝ := if U ω ≤ k then U ω else 0

omit [MeasurableSpace Ω] in
theorem truncAt_le_sum {U : Ω → ℝ} {k : ℝ} {ω : Ω} :
    truncAt U k ω ≤ ∑ m ∈ Finset.range ⌈k⌉₊, Set.indicator {ω | (m : ℝ) < U ω} (fun _ => (1 : ℝ)) ω := by
  unfold truncAt
  by_cases h : U ω ≤ k
  · simp only [h, ↓reduceIte]
    have hfil : (Finset.range ⌈k⌉₊).filter (fun m : ℕ => (m : ℝ) < U ω) = Finset.range ⌈U ω⌉₊ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h2⟩; exact (Nat.lt_ceil).2 h2
      · intro h2
        refine ⟨lt_of_lt_of_le h2 (Nat.ceil_le_ceil h), (Nat.lt_ceil).1 h2⟩
    have : ∑ m ∈ Finset.range ⌈k⌉₊, Set.indicator {ω | (m : ℝ) < U ω} (fun _ => (1 : ℝ)) ω =
        (⌈U ω⌉₊ : ℝ) := by
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter, hfil]
      simp
    rw [this]
    exact Nat.le_ceil _
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The truncated first moment: `E[U 1{U ≤ k}] ≤ (1 + K/(1-ν)) k^{1-ν}` for `k ≥ 1`. -/
theorem integral_truncAt_le {U : Ω → ℝ} {ν K : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hK : 0 ≤ K)
    (hU : Measurable U) (hU0 : 0 ≤ᵐ[μ] U)
    (hKt : ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < U ω} ≤ K * t ^ (-ν)) {k : ℝ} (hk : 1 ≤ k) :
    ∫ ω, truncAt U k ω ∂μ ≤ (1 + K / (1 - ν)) * k ^ (1 - ν) := by
  have hs : 0 < 1 - ν := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hkpos : 0 < k := by linarith
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, ⌈k⌉₊ = M' + 1 := by
    refine ⟨⌈k⌉₊ - 1, ?_⟩
    have : 0 < ⌈k⌉₊ := Nat.ceil_pos.2 hkpos
    omega
  have hM'k : (M' : ℝ) < k := by
    have h1 : (⌈k⌉₊ : ℝ) < k + 1 := Nat.ceil_lt_add_one hk0
    rw [hM'] at h1
    push_cast at h1
    linarith
  -- pointwise bound by a sum of indicators
  have hmeasI : ∀ m : ℕ, MeasurableSet {ω | (m : ℝ) < U ω} := fun m =>
    measurableSet_lt measurable_const hU
  have hint_g : Integrable (fun ω => ∑ m ∈ Finset.range (M' + 1),
      Set.indicator {ω | (m : ℝ) < U ω} (fun _ => (1 : ℝ)) ω) μ := by
    apply integrable_finsetSum
    intro m _
    exact (integrable_const (1 : ℝ)).indicator (hmeasI m)
  have h1 : ∫ ω, truncAt U k ω ∂μ ≤ ∫ ω, ∑ m ∈ Finset.range (M' + 1),
      Set.indicator {ω | (m : ℝ) < U ω} (fun _ => (1 : ℝ)) ω ∂μ := by
    apply integral_mono_of_nonneg
    · filter_upwards [hU0] with ω hω
      simp only [Pi.zero_apply] at hω
      unfold truncAt
      split_ifs <;> simp [hω]
    · exact hint_g
    · filter_upwards [hU0] with ω hω
      simp only [Pi.zero_apply] at hω
      have := truncAt_le_sum (U := U) (k := k) (ω := ω)
      rwa [hM'] at this
  have h2 : ∫ ω, ∑ m ∈ Finset.range (M' + 1),
      Set.indicator {ω | (m : ℝ) < U ω} (fun _ => (1 : ℝ)) ω ∂μ =
      ∑ m ∈ Finset.range (M' + 1), μ.real {ω | (m : ℝ) < U ω} := by
    rw [integral_finsetSum _ (fun m _ => (integrable_const (1 : ℝ)).indicator (hmeasI m))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_indicator_const _ (hmeasI m)]
    simp
  have h2' : ∑ m ∈ Finset.range (M' + 1), μ.real {ω | (m : ℝ) < U ω} =
      ∑ m ∈ Finset.range M', μ.real {ω | ((m + 1 : ℕ) : ℝ) < U ω} +
        μ.real {ω | ((0 : ℕ) : ℝ) < U ω} :=
    Finset.sum_range_succ' (fun m : ℕ => μ.real {ω | (m : ℝ) < U ω}) M'
  have h3 : ∑ m ∈ Finset.range M', μ.real {ω | ((m + 1 : ℕ) : ℝ) < U ω} ≤
      ∑ m ∈ Finset.range M', K * ((m : ℝ) + 1) ^ (-ν) := by
    apply Finset.sum_le_sum
    intro m _
    have := hKt ((m : ℝ) + 1) (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    push_cast
    exact this
  rw [← Finset.mul_sum] at h3
  have h4 := sum_rpow_neg_le hν0 hν1 M'
  have h5 : (M' : ℝ) ^ (1 - ν) ≤ k ^ (1 - ν) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M') hM'k.le hs.le
  have h6 : (1 : ℝ) ≤ k ^ (1 - ν) := Real.one_le_rpow hk hs.le
  have h7 : μ.real {ω | ((0 : ℕ) : ℝ) < U ω} ≤ 1 := measureReal_le_one
  have h8 : K * ((M' : ℝ) ^ (1 - ν) / (1 - ν)) ≤ K / (1 - ν) * k ^ (1 - ν) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hK) hs.le
  calc ∫ ω, truncAt U k ω ∂μ ≤ _ := h1
    _ = _ := h2
    _ = _ := h2'
    _ ≤ 1 + K * ∑ m ∈ Finset.range M', ((m : ℝ) + 1) ^ (-ν) := by linarith
    _ ≤ 1 + K * ((M' : ℝ) ^ (1 - ν) / (1 - ν)) := by
      have := mul_le_mul_of_nonneg_left h4 hK; linarith
    _ ≤ (1 + K / (1 - ν)) * k ^ (1 - ν) := by nlinarith

theorem measurable_truncAt {U : Ω → ℝ} (hU : Measurable U) (k : ℝ) : Measurable (truncAt U k) := by
  unfold truncAt
  exact Measurable.ite (measurableSet_le hU measurable_const) hU measurable_const

theorem integrable_truncAt {U : Ω → ℝ} (hU : Measurable U) (hU0 : 0 ≤ᵐ[μ] U) (k : ℝ) :
    Integrable (truncAt U k) μ := by
  apply (integrable_const |k|).mono' (measurable_truncAt hU k).aestronglyMeasurable
  filter_upwards [hU0] with ω hω
  simp only [Pi.zero_apply] at hω
  unfold truncAt
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_nonneg hω]; exact h.trans (le_abs_self k)
  · simp only [norm_zero]
    exact abs_nonneg k

omit [IsProbabilityMeasure μ] in
theorem truncAt_nonneg {U : Ω → ℝ} (hU0 : 0 ≤ᵐ[μ] U) (k : ℝ) : 0 ≤ᵐ[μ] truncAt U k := by
  filter_upwards [hU0] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  unfold truncAt
  split_ifs <;> simp [hω]

/-- **(5.46)**: uniform bound for sums. -/
theorem tail_sum_bound {U : ℕ → Ω → ℝ} {ν K : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hK : 0 ≤ K)
    (hmeas : ∀ r, Measurable (U r)) (hnn : ∀ r, 0 ≤ᵐ[μ] U r)
    (hKt : ∀ r : ℕ, ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < U r ω} ≤ K * t ^ (-ν)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ) (k : ℝ), 1 ≤ k →
      μ.real {ω | k < ∑ r ∈ Finset.range a, U r ω} ≤ C * a * k ^ (-ν) := by
  have hs : 0 < 1 - ν := by linarith
  set K' : ℝ := 1 + K / (1 - ν) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨K + K', by positivity, ?_⟩
  intro a k hk
  have hkpos : 0 < k := by linarith
  set T : Ω → ℝ := fun ω => ∑ r ∈ Finset.range a, truncAt (U r) k ω with hT
  have hsub : {ω | k < ∑ r ∈ Finset.range a, U r ω} ⊆
      (⋃ r ∈ Finset.range a, {ω | k < U r ω}) ∪ {ω | k ≤ T ω} := by
    intro ω hω
    by_cases h : ∃ r ∈ Finset.range a, k < U r ω
    · obtain ⟨r, hr, hrk⟩ := h
      left
      exact Set.mem_biUnion hr hrk
    · right
      push Not at h
      have : ∀ r ∈ Finset.range a, truncAt (U r) k ω = U r ω := by
        intro r hr
        unfold truncAt
        simp only [h r hr, ↓reduceIte]
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hT]
      simp only
      rw [Finset.sum_congr rfl this]
      exact hω.le
  have h1 : μ.real {ω | k < ∑ r ∈ Finset.range a, U r ω} ≤
      ∑ r ∈ Finset.range a, μ.real {ω | k < U r ω} + μ.real {ω | k ≤ T ω} := by
    calc _ ≤ μ.real ((⋃ r ∈ Finset.range a, {ω | k < U r ω}) ∪ {ω | k ≤ T ω}) :=
          measureReal_mono hsub
      _ ≤ μ.real (⋃ r ∈ Finset.range a, {ω | k < U r ω}) + μ.real {ω | k ≤ T ω} :=
          measureReal_union_le _ _
      _ ≤ _ := by gcongr; exact measureReal_biUnion_finset_le _ _
  have hkpow : 0 < k ^ (-ν) := Real.rpow_pos_of_pos hkpos _
  have h2 : ∑ r ∈ Finset.range a, μ.real {ω | k < U r ω} ≤ a * (K * k ^ (-ν)) := by
    calc _ ≤ ∑ r ∈ Finset.range a, K * k ^ (-ν) :=
          Finset.sum_le_sum fun r _ => hKt r k hk
      _ = _ := by simp
  -- Markov
  have hTint : Integrable T μ := by
    apply integrable_finsetSum
    intro r _
    exact integrable_truncAt (hmeas r) (hnn r) k
  have hTnn : 0 ≤ᵐ[μ] T := by
    have h := ae_all_iff.2 (fun r : ℕ => truncAt_nonneg (hnn r) k)
    filter_upwards [h] with ω hω
    simp only [Pi.zero_apply, hT]
    exact Finset.sum_nonneg fun r _ => hω r
  have hMark := mul_meas_ge_le_integral_of_nonneg hTnn hTint k
  have hTi : ∫ ω, T ω ∂μ ≤ a * (K' * k ^ (1 - ν)) := by
    rw [hT, integral_finsetSum _ (fun r _ => integrable_truncAt (hmeas r) (hnn r) k)]
    calc _ ≤ ∑ r ∈ Finset.range a, K' * k ^ (1 - ν) :=
          Finset.sum_le_sum fun r _ =>
            integral_truncAt_le hν0 hν1 hK (hmeas r) (hnn r) (hKt r) hk
      _ = _ := by simp
  have hkk : k ^ (1 - ν) = k ^ (-ν) * k := by
    rw [show (1 - ν) = -ν + 1 by ring, Real.rpow_add hkpos, Real.rpow_one]
  have h3 : μ.real {ω | k ≤ T ω} ≤ a * (K' * k ^ (-ν)) := by
    have : k * μ.real {ω | k ≤ T ω} ≤ k * (a * (K' * k ^ (-ν))) := by
      calc _ ≤ _ := hMark
        _ ≤ a * (K' * k ^ (1 - ν)) := hTi
        _ = _ := by rw [hkk]; ring
    exact le_of_mul_le_mul_left this hkpos
  calc _ ≤ _ := h1
    _ ≤ a * (K * k ^ (-ν)) + a * (K' * k ^ (-ν)) := add_le_add h2 h3
    _ = _ := by ring

end

end BipolarUniversality.Sec5
