/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib

/-!
# Power-law tails of sums and differences of independent variables

Abstract probability for Step 2 and Step 3 of the proof of (1.15)-(1.16) (`paper.txt:L3395-3463`,
PDF pp. 54-55).  For a random variable `U` we say `Tail μ U ν c` when
`k^ν P(U > k) → c` as `k → ∞` (equivalently `P(U > k) = c k^{-ν} + o(k^{-ν})`,
`tailAsymp_iff`).  We prove:

* `tail_add`: for independent a.s. non-negative `U`, `V`, tail constants add (`(5.42)`, pair form);
* `tail_sum`: the same for a finite i.i.d.-type family (`(5.42)`);
* `tail_sub`: if `V ≥ 0` is independent of `U`, then `U - V` has the tail constant of `U` (`(5.45)`).
-/

@[expose] public section

namespace BipolarUniversality.Sec5

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `P(U > k) = c k^{-ν} + o(k^{-ν})`. -/
def TailAsymp (μ : Measure Ω) (U : Ω → ℝ) (ν c : ℝ) : Prop :=
  (fun k : ℝ => μ.real {ω | k < U ω} - c * k ^ (-ν)) =o[atTop] fun k : ℝ => k ^ (-ν)

/-- The scaled tail `k^ν P(U > k)` converges to `c`. -/
def TailLim (μ : Measure Ω) (U : Ω → ℝ) (ν c : ℝ) : Prop :=
  Tendsto (fun k : ℝ => k ^ ν * μ.real {ω | k < U ω}) atTop (𝓝 c)

theorem tailAsymp_iff (μ : Measure Ω) (U : Ω → ℝ) (ν c : ℝ) :
    TailAsymp μ U ν c ↔ TailLim μ U ν c := by
  unfold TailAsymp TailLim
  have hzero : ∀ᶠ k : ℝ in atTop, k ^ (-ν) = 0 → μ.real {ω | k < U ω} - c * k ^ (-ν) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact fun h => ((Real.rpow_pos_of_pos hk (-ν)).ne' h).elim
  rw [isLittleO_iff_tendsto' hzero]
  rw [← tendsto_sub_nhds_zero_iff (x := c)]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hk' : k ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  rw [sub_div, mul_div_assoc, div_self hk', mul_one, Real.rpow_neg hk.le, div_inv_eq_mul, mul_comm]

/-! ### Elementary limit helpers -/

theorem eventually_lt_of_eps {h m : ℝ → ℝ} {ℓ : ℝ} (hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 ℓ))
    (H : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, h k ≤ m ε + δ) :
    ∀ b : ℝ, ℓ < b → ∀ᶠ k in atTop, h k < b := by
  intro b hb
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε < b := hm.eventually (gt_mem_nhds hb)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
  filter_upwards [H ε hε2.1 hε2.2 ((b - m ε) / 2) (by linarith)] with k hk
  linarith

theorem eventually_gt_of_eps {h m : ℝ → ℝ} {ℓ : ℝ} (hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 ℓ))
    (H : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, m ε - δ ≤ h k) :
    ∀ b : ℝ, b < ℓ → ∀ᶠ k in atTop, b < h k := by
  intro b hb
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < m ε := hm.eventually (lt_mem_nhds hb)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, hε1, hε2⟩ := (h1.and h2).exists
  filter_upwards [H ε hε2.1 hε2.2 ((m ε - b) / 2) (by linarith)] with k hk
  linarith

/-- Rescaling the argument of a tail limit. -/
theorem TailLim.comp_mul {μ : Measure Ω} {U : Ω → ℝ} {ν c : ℝ} (h : TailLim μ U ν c)
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k : ℝ => k ^ ν * μ.real {ω | l * k < U ω}) atTop (𝓝 (l ^ (-ν) * c)) := by
  have h1 : Tendsto (fun k : ℝ => l * k) atTop atTop := tendsto_id.const_mul_atTop hl
  have h2 := (h.comp h1).const_mul (l ^ (-ν))
  apply h2.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  simp only [Function.comp_apply]
  rw [Real.mul_rpow hl.le hk.le]
  have : l ^ (-ν) * l ^ ν = 1 := by rw [← Real.rpow_add hl]; simp
  linear_combination (k ^ ν * μ.real {ω | l * k < U ω}) * this

theorem TailLim.measureReal_tendsto_zero {μ : Measure Ω} {U : Ω → ℝ} {ν c : ℝ} (h : TailLim μ U ν c)
    (hν : 0 < ν) : Tendsto (fun k : ℝ => μ.real {ω | k < U ω}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℝ => k ^ (-ν)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hν
  have := h0.mul h
  simp only [zero_mul] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [← mul_assoc, ← Real.rpow_add hk]
  simp

theorem TailLim.congr_ae {μ : Measure Ω} {U V : Ω → ℝ} {ν c : ℝ} (h : TailLim μ U ν c)
    (hUV : U =ᵐ[μ] V) : TailLim μ V ν c := by
  unfold TailLim at *
  have : ∀ k : ℝ, μ.real {ω | k < V ω} = μ.real {ω | k < U ω} := by
    intro k
    apply measureReal_congr
    filter_upwards [hUV] with ω hω
    simp [hω]
  simpa only [this] using h

section

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem measureReal_le_of_ae {s t : Set Ω} [IsFiniteMeasure μ] (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) :
    μ.real s ≤ μ.real t := by
  unfold Measure.real
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

omit [IsProbabilityMeasure μ] in
/-- Independent events multiply (real-valued form). -/
theorem measureReal_union_indep {U V : Ω → ℝ}
    (hind : IndepFun U V μ) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (U ⁻¹' s ∩ V ⁻¹' t) = μ.real (U ⁻¹' s) * μ.real (V ⁻¹' t) := by
  have := hind.measure_inter_preimage_eq_mul s t hs ht
  simp only [Measure.real, this, ENNReal.toReal_mul]

/-- Tail constants of independent non-negative variables add. -/
theorem TailLim.add {U V : Ω → ℝ} {ν c₁ c₂ : ℝ} (hν : 0 < ν)
    (_hU : Measurable U) (hV : Measurable V) (hU0 : 0 ≤ᵐ[μ] U) (hV0 : 0 ≤ᵐ[μ] V)
    (hind : IndepFun U V μ) (hu : TailLim μ U ν c₁) (hv : TailLim μ V ν c₂) :
    TailLim μ (U + V) ν (c₁ + c₂) := by
  unfold TailLim
  set h : ℝ → ℝ := fun k => k ^ ν * μ.real {ω | k < (U + V) ω} with hh
  have hpV := hv.measureReal_tendsto_zero hν
  have hpU := hu.measureReal_tendsto_zero hν
  -- lower bound
  have hlow : ∀ k : ℝ, μ.real {ω | k < U ω} + μ.real {ω | k < V ω} -
      μ.real {ω | k < U ω} * μ.real {ω | k < V ω} ≤ μ.real {ω | k < (U + V) ω} := by
    intro k
    have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | k < U ω} ∪ {ω | k < V ω} → ω ∈ {ω | k < (U + V) ω} := by
      filter_upwards [hU0, hV0] with ω h1 h2 hω
      simp only [Pi.zero_apply] at h1 h2
      rcases hω with hω | hω
      · simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linarith
      · simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linarith
    have hmeasV : MeasurableSet {ω | k < V ω} := measurableSet_lt measurable_const hV
    have hI := measureReal_union_add_inter (μ := μ) (s := {ω | k < U ω}) hmeasV
    have hpr := measureReal_union_indep hind (Set.Ioi k) (Set.Ioi k) measurableSet_Ioi
      measurableSet_Ioi
    have hpr' : μ.real ({ω | k < U ω} ∩ {ω | k < V ω}) =
        μ.real {ω | k < U ω} * μ.real {ω | k < V ω} := hpr
    have hmono : μ.real ({ω | k < U ω} ∪ {ω | k < V ω}) ≤ μ.real {ω | k < (U + V) ω} := by
      exact measureReal_le_of_ae hsub
    linarith
  have hlowT : Tendsto (fun k : ℝ => k ^ ν * (μ.real {ω | k < U ω} + μ.real {ω | k < V ω} -
      μ.real {ω | k < U ω} * μ.real {ω | k < V ω})) atTop (𝓝 (c₁ + c₂ - c₁ * 0)) := by
    have : (fun k : ℝ => k ^ ν * (μ.real {ω | k < U ω} + μ.real {ω | k < V ω} -
      μ.real {ω | k < U ω} * μ.real {ω | k < V ω})) = fun k =>
        k ^ ν * μ.real {ω | k < U ω} + k ^ ν * μ.real {ω | k < V ω} -
          (k ^ ν * μ.real {ω | k < U ω}) * μ.real {ω | k < V ω} := by
      funext k; ring
    rw [this]
    exact (Filter.Tendsto.sub (Filter.Tendsto.add hu hv) (Filter.Tendsto.mul hu hpV))
  have hl : ∀ b : ℝ, b < c₁ + c₂ → ∀ᶠ k in atTop, b < h k := by
    intro b hb
    have hb' : b < c₁ + c₂ - c₁ * 0 := by simpa using hb
    filter_upwards [hlowT.eventually (lt_mem_nhds hb'), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    have := hlow k
    have h2 : k ^ ν * (μ.real {ω | k < U ω} + μ.real {ω | k < V ω} -
      μ.real {ω | k < U ω} * μ.real {ω | k < V ω}) ≤ h k :=
      mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos hk0 ν).le
    linarith
  -- upper bound
  have hu' : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℝ, 0 ≤ k →
      μ.real {ω | k < (U + V) ω} ≤ μ.real {ω | (1 - ε) * k < U ω} +
        μ.real {ω | (1 - ε) * k < V ω} +
        μ.real {ω | ε * k < U ω} * μ.real {ω | ε * k < V ω} := by
    intro ε hε0 hε1 k hk
    have hsub : {ω | k < (U + V) ω} ⊆
        ({ω | (1 - ε) * k < U ω} ∪ {ω | (1 - ε) * k < V ω}) ∪
          ({ω | ε * k < U ω} ∩ {ω | ε * k < V ω}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hω
      by_cases h1 : (1 - ε) * k < U ω
      · exact Or.inl (Or.inl h1)
      by_cases h2 : (1 - ε) * k < V ω
      · exact Or.inl (Or.inr h2)
      right
      push Not at h1 h2
      constructor <;> simp only [Set.mem_ofPred_eq] <;> nlinarith
    have hpr := measureReal_union_indep hind (Set.Ioi (ε * k)) (Set.Ioi (ε * k))
      measurableSet_Ioi measurableSet_Ioi
    calc μ.real {ω | k < (U + V) ω}
        ≤ μ.real (({ω | (1 - ε) * k < U ω} ∪ {ω | (1 - ε) * k < V ω}) ∪
          ({ω | ε * k < U ω} ∩ {ω | ε * k < V ω})) := measureReal_mono hsub
      _ ≤ μ.real ({ω | (1 - ε) * k < U ω} ∪ {ω | (1 - ε) * k < V ω}) +
          μ.real ({ω | ε * k < U ω} ∩ {ω | ε * k < V ω}) := measureReal_union_le _ _
      _ ≤ (μ.real {ω | (1 - ε) * k < U ω} + μ.real {ω | (1 - ε) * k < V ω}) +
          μ.real ({ω | ε * k < U ω} ∩ {ω | ε * k < V ω}) := by
        gcongr; exact measureReal_union_le _ _
      _ = _ := by rw [show ({ω | ε * k < U ω} ∩ {ω | ε * k < V ω}) =
            U ⁻¹' Set.Ioi (ε * k) ∩ V ⁻¹' Set.Ioi (ε * k) from rfl, hpr]; rfl
  have hm : Tendsto (fun ε : ℝ => (1 - ε) ^ (-ν) * (c₁ + c₂)) (𝓝[>] (0 : ℝ)) (𝓝 (c₁ + c₂)) := by
    have hc : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (-ν) * (c₁ + c₂)) 0 := by
      apply ContinuousAt.mul _ continuousAt_const
      apply ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id)
      left; norm_num
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hup : ∀ b : ℝ, c₁ + c₂ < b → ∀ᶠ k in atTop, h k < b := by
    refine eventually_lt_of_eps hm ?_
    intro ε hε0 hε1 δ hδ
    have hl1 : 0 < 1 - ε := by linarith
    have t1 := Filter.Tendsto.add (hu.comp_mul hl1) (hv.comp_mul hl1)
    have t2 := Filter.Tendsto.mul (hu.comp_mul hε0) (hpV.comp (tendsto_id.const_mul_atTop hε0))
    have t3 := Filter.Tendsto.add t1 t2
    have hlim : (1 - ε) ^ (-ν) * c₁ + (1 - ε) ^ (-ν) * c₂ + ε ^ (-ν) * c₁ * 0 =
        (1 - ε) ^ (-ν) * (c₁ + c₂) := by ring
    rw [hlim] at t3
    filter_upwards [t3.eventually (gt_mem_nhds (show (1 - ε) ^ (-ν) * (c₁ + c₂) <
        (1 - ε) ^ (-ν) * (c₁ + c₂) + δ by linarith)), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    have := hu' ε hε0 hε1 k hk0.le
    have h3 : h k ≤ k ^ ν * (μ.real {ω | (1 - ε) * k < U ω} +
        μ.real {ω | (1 - ε) * k < V ω} +
        μ.real {ω | ε * k < U ω} * μ.real {ω | ε * k < V ω}) :=
      mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos hk0 ν).le
    have h4 : k ^ ν * (μ.real {ω | (1 - ε) * k < U ω} +
        μ.real {ω | (1 - ε) * k < V ω} +
        μ.real {ω | ε * k < U ω} * μ.real {ω | ε * k < V ω}) =
        (k ^ ν * μ.real {ω | (1 - ε) * k < U ω} + k ^ ν * μ.real {ω | (1 - ε) * k < V ω}) +
        (k ^ ν * μ.real {ω | ε * k < U ω}) * μ.real {ω | ε * k < V ω} := by ring
    simp only [Function.comp_apply, id_eq] at hk
    linarith
  exact tendsto_order.2 ⟨hl, hup⟩

/-- Subtracting an independent non-negative variable does not change the tail constant. -/
theorem TailLim.sub_nonneg {U V : Ω → ℝ} {ν c : ℝ} (_hν : 0 < ν)
    (hV : Measurable V) (hV0 : 0 ≤ᵐ[μ] V)
    (hind : IndepFun U V μ) (hu : TailLim μ U ν c) :
    TailLim μ (U - V) ν c := by
  have hu2 : Tendsto (fun k : ℝ => k ^ ν * μ.real {ω | k < U ω}) atTop (𝓝 c) := hu
  unfold TailLim
  set h : ℝ → ℝ := fun k => k ^ ν * μ.real {ω | k < (U - V) ω} with hh
  have hup : ∀ b : ℝ, c < b → ∀ᶠ k in atTop, h k < b := by
    intro b hb
    filter_upwards [hu2.eventually (gt_mem_nhds hb), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    have hsub : μ.real {ω | k < (U - V) ω} ≤ μ.real {ω | k < U ω} := by
      apply measureReal_le_of_ae
      filter_upwards [hV0] with ω h1
      simp only [Pi.zero_apply] at h1
      intro hω
      simp only [Pi.sub_apply] at hω ⊢
      linarith
    have := mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hk0 ν).le
    linarith
  have hcdf : Tendsto (fun x : ℝ => μ.real (V ⁻¹' Set.Iic x)) atTop (𝓝 1) := by
    have : IsProbabilityMeasure (μ.map V) :=
      ⟨by rw [Measure.map_apply hV MeasurableSet.univ]; simp⟩
    have h0 := tendsto_measure_Iic_atTop (μ.map V)
    rw [measure_univ] at h0
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h0
    simp only [ENNReal.toReal_one] at h1
    refine h1.congr (fun x => ?_)
    simp [Measure.real, Measure.map_apply hV measurableSet_Iic]
  have hm : Tendsto (fun ε : ℝ => (1 + ε) ^ (-ν) * c) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have hc : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (-ν) * c) 0 := by
      apply ContinuousAt.mul _ continuousAt_const
      apply ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      left; norm_num
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hlow : ∀ b : ℝ, b < c → ∀ᶠ k in atTop, b < h k := by
    refine eventually_gt_of_eps hm ?_
    intro ε hε0 hε1 δ hδ
    have hl1 : 0 < 1 + ε := by linarith
    have t1 := Filter.Tendsto.mul (hu.comp_mul hl1) (hcdf.comp (tendsto_id.const_mul_atTop hε0))
    simp only [mul_one] at t1
    filter_upwards [t1.eventually (lt_mem_nhds (show (1 + ε) ^ (-ν) * c - δ <
        (1 + ε) ^ (-ν) * c by linarith)), eventually_gt_atTop (0 : ℝ)] with k hk hk0
    have hsub : {ω | (1 + ε) * k < U ω} ∩ (V ⁻¹' Set.Iic (ε * k)) ⊆ {ω | k < (U - V) ω} := by
      intro ω ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Pi.sub_apply] at h1 h2 ⊢
      nlinarith
    have hpr := measureReal_union_indep hind (Set.Ioi ((1 + ε) * k)) (Set.Iic (ε * k))
      measurableSet_Ioi measurableSet_Iic
    have h3 : μ.real {ω | (1 + ε) * k < U ω} * μ.real (V ⁻¹' Set.Iic (ε * k)) ≤
        μ.real {ω | k < (U - V) ω} := by
      calc _ = μ.real (U ⁻¹' Set.Ioi ((1 + ε) * k) ∩ V ⁻¹' Set.Iic (ε * k)) := hpr.symm
        _ ≤ _ := measureReal_mono hsub
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hk0 ν).le
    simp only [Function.comp_apply, id_eq] at hk
    have h5 : k ^ ν * (μ.real {ω | (1 + ε) * k < U ω} * μ.real (V ⁻¹' Set.Iic (ε * k))) =
        (k ^ ν * μ.real {ω | (1 + ε) * k < U ω}) * μ.real (V ⁻¹' Set.Iic (ε * k)) := by ring
    linarith
  exact tendsto_order.2 ⟨hlow, hup⟩

end

/-- Tail constants of a finite independent family of non-negative variables add. -/
theorem TailLim.sum {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ} {ν c : ℝ} (hν : 0 < ν)
    (hmeas : ∀ r, Measurable (U r)) (hnn : ∀ r, 0 ≤ᵐ[μ] U r) (hind : iIndepFun U μ)
    (hc : ∀ r, TailLim μ (U r) ν c) (a : ℕ) :
    TailLim μ (∑ r ∈ Finset.range a, U r) ν (a * c) := by
  induction a with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    unfold TailLim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    have e : {ω : Ω | k < (0 : Ω → ℝ) ω} = ∅ := by
      ext ω; simpa using hk
    rw [e]; simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    have hnnS : 0 ≤ᵐ[μ] ∑ r ∈ Finset.range a, U r := by
      have h := ae_all_iff.2 (fun r : ℕ => hnn r)
      filter_upwards [h] with ω hω
      simp only [Pi.zero_apply, Finset.sum_apply]
      exact Finset.sum_nonneg fun r _ => hω r
    have hmS : Measurable (∑ r ∈ Finset.range a, U r) := by
      rw [Finset.sum_fn]
      exact Finset.measurable_sum _ fun r _ => hmeas r
    exact TailLim.add hν hmS (hmeas a) hnnS (hnn a)
      (hind.indepFun_finsetSum_of_notMem hmeas Finset.notMem_range_self) ih (hc a)

end BipolarUniversality.Sec5
