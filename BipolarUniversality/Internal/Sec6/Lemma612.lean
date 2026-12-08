module

public import Mathlib

/-!
# Lemma 6.12 (one-sided tail bounds for centered i.i.d. sums bounded below)

Source: `paper.txt:L4222-L4330` (Lemma 6.12 and its proof), PDF pp. 67-69.

`lemma_6_12`: if `Z ℓ` are i.i.d. real random variables with `E Z = 0`, `Z ≥ -1` a.s. and
`P(Z > t) ≤ C₀ t^{-α}` for `t ≥ 1` (`1 < α < 2`), there is `C > 0` with
`P(∑_{ℓ<m} Z ℓ > t) ≤ C m t^{-α}` and `P(∑_{ℓ<m} Z ℓ < -t) ≤ C m t^{-α}` for all `m` and `t ≥ 1`.

The proof is a re-route of the paper's (Bennett inequality / exponential moment): since `α < 2`, a
truncation of `Z` at level `t` has second moment `≲ t^{2-α}` (layer cake), and the Chebyshev inequality for
the centred sum of truncations gives the same order `m t^{-α}`.  For the lower tail we truncate from above
at `t` (`min (Z, t)`), whose mean is `-E (Z - t)⁺ ≥ -C t^{1-α}`, and treat separately the regime
`m t^{-α} > c` where the bound is trivial.  Both statements are proved here.
-/

@[expose] public section

namespace BipolarUniversality.Sec6
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lintegral_sq_trunc_le {Z : Ω → ℝ} (hZ : Measurable Z) {α C1 : ℝ} (hα2 : α < 2)
    (hC1 : 0 ≤ C1) (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < Z ω} ≤ C1 * t ^ (-α)) {M : ℝ}
    (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal ((min (max (Z ω) 0) M) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * C1 * M ^ (2 - α) / (2 - α)) := by
  have hf : Measurable fun ω => min (max (Z ω) 0) M := (hZ.max measurable_const).min measurable_const
  have hnn : 0 ≤ᵐ[P] fun ω => min (max (Z ω) 0) M :=
    Eventually.of_forall fun ω => le_min (le_max_right _ _) hM.le
  have hg : ∀ t > (0 : ℝ), IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 t := fun t _ =>
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have key := lintegral_comp_eq_lintegral_meas_lt_mul P hnn hf.aemeasurable hg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
      have : (0 : ℝ) < t := ht
      positivity))
  have hlhs : ∀ ω, ∫ t in (0 : ℝ)..(min (max (Z ω) 0) M), 2 * t = (min (max (Z ω) 0) M) ^ 2 := by
    intro ω
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [show ∫⁻ ω, ENNReal.ofReal ((min (max (Z ω) 0) M) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..(min (max (Z ω) 0) M), 2 * t) ∂P from
    lintegral_congr fun ω => by rw [hlhs]]
  rw [key]
  -- pointwise bound
  have hpt : ∀ t ∈ Ioi (0 : ℝ), P {a | t < min (max (Z a) 0) M} * ENNReal.ofReal (2 * t) ≤
      (Ioo (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (2 * C1 * t ^ (1 - α))) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases htM : t < M
    · rw [indicator_of_mem (mem_Ioo.2 ⟨ht0, htM⟩)]
      have h1 : P {a | t < min (max (Z a) 0) M} ≤ P {a | t < Z a} := by
        apply measure_mono
        intro a ha
        simp only [mem_ofPred_eq, lt_min_iff] at ha ⊢
        rcases lt_max_iff.1 ha.1 with h | h
        · exact h
        · exact absurd h (not_lt.2 ht0.le)
      have h2 : P {a | t < Z a} ≤ ENNReal.ofReal (C1 * t ^ (-α)) := by
        have := htail t ht0
        rw [measureReal_def] at this
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 this
      calc _ ≤ ENNReal.ofReal (C1 * t ^ (-α)) * ENNReal.ofReal (2 * t) :=
            mul_le_mul' (h1.trans h2) le_rfl
        _ = ENNReal.ofReal (2 * C1 * t ^ (1 - α)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.rpow_sub ht0, Real.rpow_neg ht0.le, Real.rpow_one]
            field_simp
    · rw [indicator_of_notMem (fun h => htM (mem_Ioo.1 h).2)]
      have : {a | t < min (max (Z a) 0) M} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, lt_min_iff, mem_empty_iff_false, iff_false]
        exact fun h => htM h.2
      rw [this]; simp
  calc ∫⁻ t in Ioi 0, P {a | t < min (max (Z a) 0) M} * ENNReal.ofReal (2 * t)
      ≤ ∫⁻ t in Ioi 0, (Ioo (0 : ℝ) M).indicator (fun t => ENNReal.ofReal (2 * C1 * t ^ (1 - α))) t :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∫⁻ t in Ioo 0 M, ENNReal.ofReal (2 * C1 * t ^ (1 - α)) := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 Ioo_subset_Ioi_self]
    _ = ENNReal.ofReal (2 * C1 * M ^ (2 - α) / (2 - α)) := by
        have hr : (-1 : ℝ) < 1 - α := by linarith
        have hint : IntegrableOn (fun t : ℝ => 2 * C1 * t ^ (1 - α)) (Ioc 0 M) := by
          have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) hr)
          exact (this.1.const_mul (2 * C1))
        have hint' : IntegrableOn (fun t : ℝ => 2 * C1 * t ^ (1 - α)) (Ioo 0 M) :=
          hint.mono_set Ioo_subset_Ioc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint'
          ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => by
            have : (0 : ℝ) < t := ht.1
            positivity))]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr)]
        have h0 : (0 : ℝ) ^ (1 - α + 1) = 0 := Real.zero_rpow (by linarith)
        rw [h0, show 1 - α + 1 = 2 - α by ring]
        ring


theorem lintegral_shift_trunc_le {Z : Ω → ℝ} (hZ : Measurable Z) {α C1 : ℝ} (hα1 : 1 < α)
    (hC1 : 0 ≤ C1) (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < Z ω} ≤ C1 * t ^ (-α)) {M : ℝ}
    (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal (max (Z ω - M) 0) ∂P ≤ ENNReal.ofReal (C1 * M ^ (1 - α) / (α - 1)) := by
  have hf : Measurable fun ω => max (Z ω - M) 0 := (hZ.sub_const M).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt P (f := fun ω => max (Z ω - M) 0)
    (Eventually.of_forall fun ω => le_max_right _ _) hf.aemeasurable]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), P {a | t < max (Z a - M) 0} ≤
      (Ioi M).indicator (fun s => ENNReal.ofReal (C1 * s ^ (-α))) (M + t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [indicator_of_mem (mem_Ioi.2 (by linarith))]
    have h1 : P {a | t < max (Z a - M) 0} ≤ P {a | M + t < Z a} := by
      apply measure_mono
      intro a ha
      simp only [mem_ofPred_eq] at ha ⊢
      rcases lt_max_iff.1 ha with h | h
      · linarith
      · exact absurd h (not_lt.2 ht0.le)
    refine h1.trans ?_
    have := htail (M + t) (by linarith)
    rw [measureReal_def] at this
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 this
  calc ∫⁻ t in Ioi 0, P {a | t < max (Z a - M) 0}
      ≤ ∫⁻ t in Ioi 0, (Ioi M).indicator (fun s => ENNReal.ofReal (C1 * s ^ (-α))) (M + t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∫⁻ s in Ioi M, ENNReal.ofReal (C1 * s ^ (-α)) := by
        have hind : ∀ t : ℝ, (Ioi M).indicator (fun s => ENNReal.ofReal (C1 * s ^ (-α))) (M + t) =
            (Ioi (0 : ℝ)).indicator (fun t => (Ioi M).indicator
              (fun s => ENNReal.ofReal (C1 * s ^ (-α))) (M + t)) t := by
          intro t
          by_cases ht : (0 : ℝ) < t
          · rw [indicator_of_mem (mem_Ioi.2 ht)]
          · rw [indicator_of_notMem (by simpa using ht)]
            rw [indicator_of_notMem]
            simp only [mem_Ioi, not_lt] at ht ⊢
            linarith
        rw [← lintegral_indicator measurableSet_Ioi]
        simp_rw [← hind]
        rw [lintegral_add_left_eq_self (μ := volume) (fun s => (Ioi M).indicator
          (fun s => ENNReal.ofReal (C1 * s ^ (-α))) s) M,
          lintegral_indicator measurableSet_Ioi]
    _ = ENNReal.ofReal (C1 * M ^ (1 - α) / (α - 1)) := by
        have hint : IntegrableOn (fun s : ℝ => C1 * s ^ (-α)) (Ioi M) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) hM).const_mul C1
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
            have : (0 : ℝ) < t := lt_trans hM ht
            positivity))]
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hM,
          show -α + 1 = 1 - α by ring]
        have : (1 - α) ≠ 0 := by linarith
        field_simp
        ring


theorem cheb_sum {V : ℕ → Ω → ℝ} (hind : iIndepFun V P) (hid : ∀ ℓ, IdentDistrib (V ℓ) (V 0) P P)
    (hmem : MemLp (V 0) 2 P) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|} ≤
      m * (∫ ω, (V 0 ω) ^ 2 ∂P) / c ^ 2 := by
  have hmemℓ : ∀ ℓ, MemLp (V ℓ) 2 P := fun ℓ =>
    (hid ℓ).symm.memLp_snd hmem
  have hS : MemLp (∑ ℓ ∈ Finset.range m, V ℓ) 2 P := MeasureTheory.memLp_finsetSum' _ fun ℓ _ => hmemℓ ℓ
  have hch := meas_ge_le_variance_div_sq hS hc
  have hmean : P[∑ ℓ ∈ Finset.range m, V ℓ] = m * ∫ ω, V 0 ω ∂P := by
    simp only [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum _ fun ℓ _ => (hmemℓ ℓ).integrable one_le_two]
    rw [Finset.sum_congr rfl fun ℓ _ => (hid ℓ).integral_eq]
    simp
  have hvar : variance (∑ ℓ ∈ Finset.range m, V ℓ) P = m * variance (V 0) P := by
    rw [IndepFun.variance_sum (fun ℓ _ => hmemℓ ℓ)
      (fun i _ j _ hij => hind.indepFun hij)]
    rw [Finset.sum_congr rfl fun ℓ _ => (hid ℓ).variance_eq]
    simp
  have hv0 : variance (V 0) P ≤ ∫ ω, (V 0 ω) ^ 2 ∂P := by
    simpa using variance_le_expectation_sq (μ := P) hmem.aestronglyMeasurable
  rw [hmean, hvar] at hch
  have hset : {ω | c ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|} =
      {ω | c ≤ |(∑ ℓ ∈ Finset.range m, V ℓ) ω - m * ∫ ω, V 0 ω ∂P|} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans ?_
  rw [ENNReal.toReal_ofReal (by
    have : 0 ≤ variance (V 0) P := variance_nonneg _ _
    positivity)]
  have : (m : ℝ) * variance (V 0) P / c ^ 2 ≤ m * (∫ ω, (V 0 ω) ^ 2 ∂P) / c ^ 2 := by
    gcongr
  exact this


/-- Second-moment bound for a truncation `φ (Z 0)`. -/
theorem trunc_second_moment {Z : Ω → ℝ} (hZ : Measurable Z) {α C1 : ℝ} (hα2 : α < 2)
    (hC1 : 0 ≤ C1) (htail : ∀ t : ℝ, 0 < t → P.real {ω | t < Z ω} ≤ C1 * t ^ (-α))
    (hlow : ∀ᵐ ω ∂P, -1 ≤ Z ω) {M : ℝ} (hM : 1 ≤ M) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ2 : ∀ z : ℝ, -1 ≤ z → φ z ^ 2 ≤ 1 + (min (max z 0) M) ^ 2)
    (hφb : ∀ z : ℝ, -1 ≤ z → |φ z| ≤ M) :
    MemLp (fun ω => φ (Z ω)) 2 P ∧
      ∫ ω, (φ (Z ω)) ^ 2 ∂P ≤ 1 + 2 * C1 * M ^ (2 - α) / (2 - α) := by
  have hM0 : 0 < M := by linarith
  refine ⟨MemLp.of_bound (hφ.comp hZ).aestronglyMeasurable M ?_, ?_⟩
  · filter_upwards [hlow] with ω hω
    simpa using hφb _ hω
  · have hg : Measurable fun ω => (min (max (Z ω) 0) M) ^ 2 :=
      ((hZ.max measurable_const).min measurable_const).pow_const 2
    have hgb : ∀ ω, (min (max (Z ω) 0) M) ^ 2 ≤ M ^ 2 := fun ω => by
      have h0 : 0 ≤ min (max (Z ω) 0) M := le_min (le_max_right _ _) hM0.le
      exact pow_le_pow_left₀ h0 (min_le_right _ _) 2
    have hgint : Integrable (fun ω => (min (max (Z ω) 0) M) ^ 2) P :=
      Integrable.of_bound hg.aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hgb ω)
    have hVint : Integrable (fun ω => (φ (Z ω)) ^ 2) P :=
      (MemLp.of_bound (hφ.comp hZ).aestronglyMeasurable M (by
        filter_upwards [hlow] with ω hω
        simpa using hφb _ hω) : MemLp (fun ω => φ (Z ω)) 2 P).integrable_sq
    have h1 : ∫ ω, (φ (Z ω)) ^ 2 ∂P ≤ ∫ ω, (1 + (min (max (Z ω) 0) M) ^ 2) ∂P := by
      refine integral_mono_ae hVint (integrable_const 1 |>.add hgint) ?_
      filter_upwards [hlow] with ω hω using hφ2 _ hω
    have h2 : ∫ ω, (min (max (Z ω) 0) M) ^ 2 ∂P ≤ 2 * C1 * M ^ (2 - α) / (2 - α) := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
        hg.aestronglyMeasurable]
      have := lintegral_sq_trunc_le (P := P) hZ hα2 hC1 htail hM0
      have hpos : 0 ≤ 2 * C1 * M ^ (2 - α) / (2 - α) := by
        have : 0 < 2 - α := by linarith
        positivity
      calc _ ≤ (ENNReal.ofReal (2 * C1 * M ^ (2 - α) / (2 - α))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top this
        _ = _ := ENNReal.toReal_ofReal hpos
    calc _ ≤ _ := h1
      _ = 1 + ∫ ω, (min (max (Z ω) 0) M) ^ 2 ∂P := by
        rw [integral_add (integrable_const 1) hgint]; simp
      _ ≤ _ := by linarith


section Lemma612

variable {Z : ℕ → Ω → ℝ} {α C0 C1 : ℝ}

theorem upper_tail_612 (hmeas : ∀ ℓ, Measurable (Z ℓ)) (hind : iIndepFun Z P)
    (hid : ∀ ℓ, IdentDistrib (Z ℓ) (Z 0) P P) (hα2 : α < 2) (hC1 : 0 ≤ C1)
    (hint : Integrable (Z 0) P) (hmean : ∫ ω, Z 0 ω ∂P = 0) (hlow : ∀ᵐ ω ∂P, -1 ≤ Z 0 ω)
    (htail1 : ∀ t : ℝ, 0 < t → P.real {ω | t < Z 0 ω} ≤ C1 * t ^ (-α))
    (htail0 : ∀ t : ℝ, 1 ≤ t → P.real {ω | t < Z 0 ω} ≤ C0 * t ^ (-α))
    (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    P.real {ω | t < ∑ ℓ ∈ Finset.range m, Z ℓ ω} ≤
      m * C0 * t ^ (-α) + m * (1 + 2 * C1 * t ^ (2 - α) / (2 - α)) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  set φ : ℝ → ℝ := fun z => if z ≤ t then z else 0 with hφdef
  have hφ : Measurable φ := Measurable.ite measurableSet_Iic measurable_id measurable_const
  obtain ⟨hmem, hsec⟩ := trunc_second_moment (hmeas 0) hα2 hC1 htail1 hlow ht hφ
    (fun z hz => by
      simp only [hφdef]
      split_ifs with h
      · rcases le_total z 0 with h0 | h0
        · have : (min (max z 0) t) = 0 := by
            rw [max_eq_right h0]; exact min_eq_left ht0.le
          rw [this]; nlinarith
        · have : (min (max z 0) t) = z := by rw [max_eq_left h0]; exact min_eq_left h
          rw [this]; linarith
      · simp; positivity)
    (fun z hz => by
      simp only [hφdef]
      split_ifs with h
      · rw [abs_le]; constructor <;> linarith
      · simp; linarith)
  set V : ℕ → Ω → ℝ := fun ℓ ω => φ (Z ℓ ω) with hV
  have hVind : iIndepFun V P := hind.comp (fun _ => φ) (fun _ => hφ)
  have hVid : ∀ ℓ, IdentDistrib (V ℓ) (V 0) P P := fun ℓ => (hid ℓ).comp hφ
  have hEV : ∫ ω, V 0 ω ∂P ≤ 0 := by
    rw [← hmean]
    refine integral_mono (hmem.integrable one_le_two) hint (fun ω => ?_)
    simp only [hV, hφdef]
    split_ifs with h
    · exact le_rfl
    · linarith [not_le.1 h]
  have hinc : {ω | t < ∑ ℓ ∈ Finset.range m, Z ℓ ω} ⊆
      (⋃ ℓ ∈ Finset.range m, {ω | t < Z ℓ ω}) ∪
        {ω | t ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|} := by
    intro ω hω
    by_cases hall : ∀ ℓ ∈ Finset.range m, Z ℓ ω ≤ t
    · right
      have : ∑ ℓ ∈ Finset.range m, V ℓ ω = ∑ ℓ ∈ Finset.range m, Z ℓ ω :=
        Finset.sum_congr rfl fun ℓ hℓ => by simp [hV, hφdef, hall ℓ hℓ]
      have hm : (m : ℝ) * ∫ ω, V 0 ω ∂P ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hEV
      simp only [mem_ofPred_eq] at hω ⊢
      rw [this]
      exact (le_abs_self _).trans' (by linarith)
    · left
      push Not at hall
      obtain ⟨ℓ, hℓ, hlt⟩ := hall
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨ℓ, hℓ, hlt⟩
  have hb1 : P.real (⋃ ℓ ∈ Finset.range m, {ω | t < Z ℓ ω}) ≤ m * (C0 * t ^ (-α)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ ℓ ∈ Finset.range m, C0 * t ^ (-α) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have : P.real {ω | t < Z ℓ ω} = P.real {ω | t < Z 0 ω} := by
            have := (hid ℓ).measure_mem_eq (measurableSet_Ioi (a := t))
            exact congrArg ENNReal.toReal this
          rw [this]; exact htail0 t ht
      _ = _ := by simp
  have hb2 := cheb_sum hVind hVid hmem m ht0
  have hb3 : (m : ℝ) * (∫ ω, (V 0 ω) ^ 2 ∂P) / t ^ 2 ≤
      m * (1 + 2 * C1 * t ^ (2 - α) / (2 - α)) / t ^ 2 := by
    gcongr
  calc _ ≤ P.real ((⋃ ℓ ∈ Finset.range m, {ω | t < Z ℓ ω}) ∪
        {ω | t ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|}) :=
        measureReal_mono hinc
    _ ≤ _ := (measureReal_union_le _ _)
    _ ≤ _ := by linarith [hb1, hb2, hb3]


theorem lower_tail_612 (hmeas : ∀ ℓ, Measurable (Z ℓ)) (hind : iIndepFun Z P)
    (hid : ∀ ℓ, IdentDistrib (Z ℓ) (Z 0) P P) (hα1 : 1 < α) (hα2 : α < 2) (hC1 : 0 < C1)
    (hint : Integrable (Z 0) P) (hmean : ∫ ω, Z 0 ω ∂P = 0) (hlow : ∀ᵐ ω ∂P, -1 ≤ Z 0 ω)
    (htail1 : ∀ t : ℝ, 0 < t → P.real {ω | t < Z 0 ω} ≤ C1 * t ^ (-α))
    (m : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (hcase : (m : ℝ) * t ^ (-α) ≤ 1 / (2 * (C1 / (α - 1)))) :
    P.real {ω | ∑ ℓ ∈ Finset.range m, Z ℓ ω < -t} ≤
      4 * (m * (1 + 2 * C1 * t ^ (2 - α) / (2 - α))) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hα0 : 0 < α - 1 := by linarith
  set C2 : ℝ := C1 / (α - 1) with hC2
  have hC2pos : 0 < C2 := div_pos hC1 hα0
  set φ : ℝ → ℝ := fun z => min z t with hφdef
  have hφ : Measurable φ := measurable_id.min measurable_const
  obtain ⟨hmem, hsec⟩ := trunc_second_moment (hmeas 0) hα2 hC1.le htail1 hlow ht hφ
    (fun z hz => by
      simp only [hφdef]
      rcases le_total z t with h | h
      · rw [min_eq_left h]
        rcases le_total z 0 with h0 | h0
        · have : (min (max z 0) t) = 0 := by
            rw [max_eq_right h0]; exact min_eq_left ht0.le
          rw [this]; nlinarith
        · have : (min (max z 0) t) = z := by rw [max_eq_left h0]; exact min_eq_left h
          rw [this]; linarith
      · rw [min_eq_right h]
        have : (min (max z 0) t) = t := by
          rw [max_eq_left (by linarith)]; exact min_eq_right h
        rw [this]; linarith)
    (fun z hz => by
      simp only [hφdef]
      rw [abs_le]; constructor
      · exact le_min (by linarith) (by linarith)
      · exact (min_le_right _ _).trans le_rfl)
  set V : ℕ → Ω → ℝ := fun ℓ ω => φ (Z ℓ ω) with hV
  have hVind : iIndepFun V P := hind.comp (fun _ => φ) (fun _ => hφ)
  have hVid : ∀ ℓ, IdentDistrib (V ℓ) (V 0) P P := fun ℓ => (hid ℓ).comp hφ
  -- lower bound on the mean
  have hshift : ∫ ω, max (Z 0 ω - t) 0 ∂P ≤ C2 * t ^ (1 - α) := by
    have hZm := hmeas 0
    have hnn : 0 ≤ᵐ[P] fun ω => max (Z 0 ω - t) 0 := Eventually.of_forall fun ω => le_max_right _ _
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((hZm.sub_const t).max measurable_const).aestronglyMeasurable]
    have := lintegral_shift_trunc_le (P := P) hZm hα1 hC1.le htail1 ht0
    have hpos : 0 ≤ C1 * t ^ (1 - α) / (α - 1) := by positivity
    calc _ ≤ (ENNReal.ofReal (C1 * t ^ (1 - α) / (α - 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = _ := by rw [ENNReal.toReal_ofReal hpos, hC2]; ring
  have hEV : -(C2 * t ^ (1 - α)) ≤ ∫ ω, V 0 ω ∂P := by
    have hid' : ∀ ω, V 0 ω = Z 0 ω - max (Z 0 ω - t) 0 := fun ω => by
      simp only [hV, hφdef]
      rcases le_total (Z 0 ω) t with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hpint : Integrable (fun ω => max (Z 0 ω - t) 0) P := (hint.sub (integrable_const t)).pos_part
    have : ∫ ω, V 0 ω ∂P = ∫ ω, Z 0 ω ∂P - ∫ ω, max (Z 0 ω - t) 0 ∂P := by
      rw [← integral_sub hint hpint]
      exact integral_congr_ae (Eventually.of_forall hid')
    rw [this, hmean]; linarith
  have hmδ : (m : ℝ) * (C2 * t ^ (1 - α)) ≤ t / 2 := by
    have e : t ^ (1 - α) = t * t ^ (-α) := by
      rw [show 1 - α = 1 + -α by ring, Real.rpow_add ht0, Real.rpow_one]
    have h1 : (m : ℝ) * t ^ (-α) * (2 * C2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hcase (by positivity : (0 : ℝ) ≤ 2 * C2)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    rw [e]
    nlinarith [mul_pos ht0 hC2pos]
  have hinc : {ω | ∑ ℓ ∈ Finset.range m, Z ℓ ω < -t} ⊆
      {ω | t / 2 ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : ∑ ℓ ∈ Finset.range m, V ℓ ω ≤ ∑ ℓ ∈ Finset.range m, Z ℓ ω :=
      Finset.sum_le_sum fun ℓ _ => min_le_left _ _
    have h2 : -((m : ℝ) * (C2 * t ^ (1 - α))) ≤ (m : ℝ) * ∫ ω, V 0 ω ∂P := by
      have := mul_le_mul_of_nonneg_left hEV (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    have : (∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P ≤ -(t / 2) := by linarith
    exact (neg_le_abs _).trans' (by linarith)
  have hb2 := cheb_sum hVind hVid hmem m (by positivity : 0 < t / 2)
  calc _ ≤ P.real {ω | t / 2 ≤ |(∑ ℓ ∈ Finset.range m, V ℓ ω) - m * ∫ ω, V 0 ω ∂P|} :=
        measureReal_mono hinc
    _ ≤ _ := hb2
    _ ≤ _ := by
      have e : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
      rw [e, div_div_eq_mul_div]
      have : (m : ℝ) * (∫ ω, (V 0 ω) ^ 2 ∂P) * 4 ≤ 4 * (m * (1 + 2 * C1 * t ^ (2 - α) / (2 - α))) := by
        have := mul_le_mul_of_nonneg_left hsec (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        linarith
      gcongr


/-- **Lemma 6.12** (one-sided Fuk-Nagaev-type bounds for centered i.i.d. sums bounded below). -/
theorem lemma_6_12 (hmeas : ∀ ℓ, Measurable (Z ℓ)) (hind : iIndepFun Z P)
    (hid : ∀ ℓ, IdentDistrib (Z ℓ) (Z 0) P P) (hα1 : 1 < α) (hα2 : α < 2) (hC0 : 0 ≤ C0)
    (hint : Integrable (Z 0) P) (hmean : ∫ ω, Z 0 ω ∂P = 0) (hlow : ∀ᵐ ω ∂P, -1 ≤ Z 0 ω)
    (htail : ∀ t : ℝ, 1 ≤ t → P.real {ω | t < Z 0 ω} ≤ C0 * t ^ (-α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t : ℝ), 1 ≤ t →
      P.real {ω | t < ∑ ℓ ∈ Finset.range m, Z ℓ ω} ≤ C * m * t ^ (-α) ∧
      P.real {ω | ∑ ℓ ∈ Finset.range m, Z ℓ ω < -t} ≤ C * m * t ^ (-α) := by
  set C1 : ℝ := max 1 C0 with hC1def
  have hC1 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hα0 : 0 < α - 1 := by linarith
  have hα20 : 0 < 2 - α := by linarith
  have htail1 : ∀ t : ℝ, 0 < t → P.real {ω | t < Z 0 ω} ≤ C1 * t ^ (-α) := by
    intro t ht0
    by_cases ht : 1 ≤ t
    · exact (htail t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht0.le _))
    · push Not at ht
      have h1 : 1 ≤ t ^ (-α) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.le (by linarith)
      calc _ ≤ (1 : ℝ) := measureReal_le_one
        _ ≤ 1 * t ^ (-α) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _)
  set K : ℝ := 1 + 2 * C1 / (2 - α) with hK
  have hKpos : 0 < K := by positivity
  set C2 : ℝ := C1 / (α - 1) with hC2
  have hC2pos : 0 < C2 := div_pos hC1 hα0
  have hB : ∀ t : ℝ, 1 ≤ t → (1 + 2 * C1 * t ^ (2 - α) / (2 - α)) / t ^ 2 ≤ K * t ^ (-α) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h1 : 1 ≤ t ^ (2 - α) := Real.one_le_rpow ht hα20.le
    have e : t ^ (-α) = t ^ (2 - α) / t ^ 2 := by
      have h2 : t ^ (2 - α) = t ^ (2 : ℝ) * t ^ (-α) := by
        rw [← Real.rpow_add ht0]; ring_nf
      rw [h2, Real.rpow_two]
      field_simp
    rw [e, ← mul_div_assoc]
    gcongr
    calc 1 + 2 * C1 * t ^ (2 - α) / (2 - α) ≤ t ^ (2 - α) + 2 * C1 * t ^ (2 - α) / (2 - α) := by
          linarith
      _ = K * t ^ (2 - α) := by rw [hK]; ring
  refine ⟨C0 + 5 * K + 2 * C2, by positivity, fun m t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have htp : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht0 _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · have := upper_tail_612 (C0 := C0) hmeas hind hid hα2 hC1.le hint hmean hlow htail1 htail m ht
    have h2 : (m : ℝ) * (1 + 2 * C1 * t ^ (2 - α) / (2 - α)) / t ^ 2 ≤ m * (K * t ^ (-α)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hB t ht) hm0
    have : (m : ℝ) * C0 * t ^ (-α) + m * (K * t ^ (-α)) ≤ (C0 + 5 * K + 2 * C2) * m * t ^ (-α) := by
      nlinarith [mul_nonneg hm0 htp.le, mul_pos hKpos hC2pos, mul_nonneg (mul_nonneg hm0 htp.le) hKpos.le,
        mul_nonneg (mul_nonneg hm0 htp.le) hC2pos.le]
    linarith
  · by_cases hcase : (m : ℝ) * t ^ (-α) ≤ 1 / (2 * C2)
    · have := lower_tail_612 hmeas hind hid hα1 hα2 hC1 hint hmean hlow htail1 m ht hcase
      have h2 : 4 * ((m : ℝ) * (1 + 2 * C1 * t ^ (2 - α) / (2 - α))) / t ^ 2 ≤
          4 * (m * (K * t ^ (-α))) := by
        calc 4 * ((m : ℝ) * (1 + 2 * C1 * t ^ (2 - α) / (2 - α))) / t ^ 2
            = 4 * m * ((1 + 2 * C1 * t ^ (2 - α) / (2 - α)) / t ^ 2) := by ring
          _ ≤ 4 * m * (K * t ^ (-α)) := by gcongr; exact hB t ht
          _ = _ := by ring
      nlinarith [mul_nonneg hm0 htp.le, mul_pos hKpos hC2pos, mul_nonneg (mul_nonneg hm0 htp.le) hKpos.le,
        mul_nonneg (mul_nonneg hm0 htp.le) hC2pos.le, mul_nonneg (mul_nonneg hm0 htp.le) hC0]
    · push Not at hcase
      have h1 : P.real {ω | ∑ ℓ ∈ Finset.range m, Z ℓ ω < -t} ≤ 1 := measureReal_le_one
      have : 1 < (m : ℝ) * t ^ (-α) * (2 * C2) := by
        rw [div_lt_iff₀ (by positivity)] at hcase; linarith
      nlinarith [mul_nonneg hm0 htp.le, mul_pos hKpos hC2pos, mul_nonneg (mul_nonneg hm0 htp.le) hKpos.le,
        mul_nonneg (mul_nonneg hm0 htp.le) hC2pos.le, mul_nonneg (mul_nonneg hm0 htp.le) hC0]

end Lemma612

end BipolarUniversality.Sec6
