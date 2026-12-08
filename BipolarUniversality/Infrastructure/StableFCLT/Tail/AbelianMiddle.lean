module

public import BipolarUniversality.Infrastructure.StableFCLT.Tail.Integrand

/-!
# Stable FCLT tail packet P2: the finite-window Abelian lemma

A summation-by-parts identity for `C¹` test functions against a finite measure on a window
`(A, B]`, and `abelian_middle`: if `P(Z > x) = C x^{-α} + o(x^{-α})` then
`s^{-α} E[g_α(sZ); A/s < Z ≤ B/s] → C α ∫_A^B g_α(y) y^{-α-1} dy` as `s ↓ 0`
(design `review/plans/fclt-design.md`, §3.4, packet P2, statement `(T1-mid)`).
-/

open MeasureTheory Filter Set
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- Summation by parts on a window: for a `C¹` function `g` and a finite measure `ν`,
`∫_{(A,B]} g dν = g(A) ν(A,B] + ∫_A^B g'(u) ν(u,B] du`. -/
theorem setIntegral_Ioc_eq_deriv {g g' : ℝ → ℂ} (hg : ∀ u, HasDerivAt g (g' u) u)
    (hg' : Continuous g') {A B : ℝ} (hAB : A ≤ B) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ w in Ioc A B, g w ∂ν =
      g A * ((ν.real (Ioc A B) : ℝ) : ℂ) +
        ∫ u in A..B, g' u * ((ν.real (Ioc u B) : ℝ) : ℂ) := by
  set μ1 : Measure ℝ := ν.restrict (Ioc A B) with hμ1
  set μ2 : Measure ℝ := volume.restrict (Ioc A B) with hμ2
  have : IsFiniteMeasure μ1 := by rw [hμ1]; infer_instance
  have : IsFiniteMeasure μ2 := by
    rw [hμ2]; exact ⟨by simp⟩
  let F : ℝ → ℝ → ℂ := fun w u => if u < w then g' u else 0
  have hFmeas : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hg'.measurable.comp measurable_snd) measurable_const
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u ∈ Icc A B, ‖g' u‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hg'.continuousOn
  have hFint : Integrable (Function.uncurry F) (μ1.prod μ2) := by
    refine Integrable.of_bound (C := max M 0) hFmeas.aestronglyMeasurable ?_
    have h1 : ∀ᵐ w ∂μ1, w ∈ Ioc A B := by
      rw [hμ1]; exact ae_restrict_mem measurableSet_Ioc
    have h2 : ∀ᵐ u ∂μ2, u ∈ Ioc A B := by
      rw [hμ2]; exact ae_restrict_mem measurableSet_Ioc
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [h1] with w hw
      filter_upwards [h2] with u hu
      simp only [Function.uncurry, F]
      split_ifs
      · exact (hM u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)
      · simp
    · exact measurableSet_le (hFmeas.norm) measurable_const
  have hinner : ∀ w ∈ Ioc A B, g w = g A + ∫ u, F w u ∂μ2 := by
    intro w hw
    have hint : ∫ u, F w u ∂μ2 = ∫ u in A..w, g' u := by
      have hF : (fun u => F w u) = (Iio w).indicator g' := by
        funext u; simp [F, indicator, mem_Iio]
      have hset : Iio w ∩ Ioc A B = Ioo A w := by
        ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hw.2⟩
      rw [hF, hμ2, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.1.le]
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u)
      (hg'.intervalIntegrable _ _)]
    ring
  have hcongr : ∫ w in Ioc A B, g w ∂ν = ∫ w, (g A + ∫ u, F w u ∂μ2) ∂μ1 :=
    setIntegral_congr_fun measurableSet_Ioc hinner
  have hI2 : Integrable (fun w => ∫ u, F w u ∂μ2) μ1 := hFint.integral_prod_left
  rw [hcongr, integral_add (integrable_const _) hI2, integral_const]
  have hswap : ∫ w, ∫ u, F w u ∂μ2 ∂μ1 = ∫ u, ∫ w, F w u ∂μ1 ∂μ2 :=
    integral_integral_swap hFint
  rw [hswap]
  have hμ1real : μ1.real univ = ν.real (Ioc A B) := by
    simp [hμ1, Measure.real]
  rw [hμ1real, Complex.real_smul, mul_comm]
  congr 1
  rw [hμ2, intervalIntegral.integral_of_le hAB]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hF : (fun w => F w u) = (Ioi u).indicator (fun _ => g' u) := by
    funext w; simp [F, indicator, mem_Ioi]
  rw [hF, integral_indicator_const _ measurableSet_Ioi]
  have hset : Ioi u ∩ Ioc A B = Ioc u B := by
    ext w; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hu.1.trans h1, h2⟩
  have : μ1.real (Ioi u) = ν.real (Ioc u B) := by
    simp only [hμ1, Measure.real, Measure.restrict_apply measurableSet_Ioi, hset]
  rw [this, Complex.real_smul, mul_comm]

/-- The derivative `gAlphaDeriv α` is continuous. -/
theorem continuous_gAlphaDeriv (α : ℝ) : Continuous (gAlphaDeriv α) := by
  unfold gAlphaDeriv; fun_prop

/-- `‖gAlphaDeriv α u‖ ≤ 2`. -/
theorem norm_gAlphaDeriv_le (α u : ℝ) : ‖gAlphaDeriv α u‖ ≤ 2 := by
  unfold gAlphaDeriv
  calc _ ≤ ‖Complex.I * Complex.exp (Complex.I * (u : ℂ))‖ +
        ‖(if 1 < α then Complex.I else 0)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
      gcongr
      · rw [norm_mul, Complex.norm_I, Complex.norm_exp_I_mul_ofReal]; simp
      · split_ifs <;> simp
    _ = 2 := by norm_num

/-! ### Tail asymptotics -/

section TailLemmas

open Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- From `P(Z > x) - C x^{-α} = o(x^{-α})`: `x^α P(Z > x) → C`. -/
theorem tendsto_rpow_mul_tail {P : Measure Ω} {Z : Ω → ℝ} {α C : ℝ}
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α)) :
    Tendsto (fun x : ℝ => x ^ α * P.real {ω | x < Z ω}) atTop (𝓝 C) := by
  have h := hup.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (P.real {ω | x < Z ω} - C * x ^ (-α)) / x ^ (-α) + C)
      atTop (𝓝 (0 + C)) := h.add tendsto_const_nhds
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hp : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  rw [Real.rpow_neg hx.le]
  field_simp
  ring

/-- Scaled tail at a fixed level: `s^{-α} P(Z > u/s) → C u^{-α}` as `s ↓ 0`. -/
theorem tendsto_scaled_tail {P : Measure Ω} {Z : Ω → ℝ} {α C : ℝ}
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α)) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun s : ℝ => s ^ (-α) * P.real {ω | u / s < Z ω}) (𝓝[>] 0)
      (𝓝 (C * u ^ (-α))) := by
  have h1 := tendsto_rpow_mul_tail hup
  have hs : Tendsto (fun s : ℝ => u / s) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
  have h2 := (h1.comp hs).const_mul (u ^ (-α))
  rw [mul_comm] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
  simp only [Function.comp]
  rw [Real.div_rpow hu.le hs0.le, Real.rpow_neg hu.le, Real.rpow_neg hs0.le]
  have hu' : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have hs' : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
  field_simp

/-- A tail bound `P(Z > x) ≤ K x^{-α}` for `x ≥ X₀`, from the asymptotics. -/
theorem exists_tail_bound_atTop {P : Measure Ω} {Z : Ω → ℝ} {α C : ℝ}
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α)) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x ^ α * P.real {ω | x < Z ω} ≤ |C| + 1 := by
  have h1 := tendsto_rpow_mul_tail hup
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ α * P.real {ω | x < Z ω} < C + 1 :=
    h1.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h2.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨max X 1, by positivity, fun x hx => ?_⟩
  have := (hX x ((le_max_left _ _).trans hx)).1
  linarith [le_abs_self C]

/-- The probability that `s Z` lies in `(u, B]` as a difference of tails. -/
theorem map_real_Ioc_eq (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {s : ℝ} (hs : 0 < s) {u B : ℝ} (huB : u ≤ B) :
    ((P.map fun ω => s * Z ω).real (Ioc u B)) =
      P.real {ω | u / s < Z ω} - P.real {ω | B / s < Z ω} := by
  have hm : Measurable fun ω => s * Z ω := hZ.const_mul s
  rw [map_measureReal_apply hm measurableSet_Ioc]
  have hpre : (fun ω => s * Z ω) ⁻¹' Ioc u B =
      {ω | u / s < Z ω} \ {ω | B / s < Z ω} := by
    ext ω
    simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, mem_ofPred_eq, not_lt]
    rw [div_lt_iff₀ hs, le_div_iff₀ hs, mul_comm s, mul_comm (Z ω) s]
  rw [hpre, measureReal_sdiff]
  · intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right huB hs.le) hω
  · exact measurableSet_lt measurable_const hZ

/-- The window integral of `g_α(sZ)` in terms of tails. -/
theorem window_integral_eq (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (α : ℝ) {s : ℝ} (hs : 0 < s) {A B : ℝ} (hAB : A ≤ B) :
    ∫ ω in {ω | A / s < Z ω ∧ Z ω ≤ B / s}, gAlpha α (s * Z ω) ∂P =
      gAlpha α A * ((P.real {ω | A / s < Z ω} - P.real {ω | B / s < Z ω} : ℝ) : ℂ) +
        ∫ u in A..B, gAlphaDeriv α u *
          ((P.real {ω | u / s < Z ω} - P.real {ω | B / s < Z ω} : ℝ) : ℂ) := by
  have hm : Measurable fun ω => s * Z ω := hZ.const_mul s
  have : IsProbabilityMeasure (P.map fun ω => s * Z ω) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hset : {ω | A / s < Z ω ∧ Z ω ≤ B / s} = (fun ω => s * Z ω) ⁻¹' Ioc A B := by
    ext ω
    simp only [mem_preimage, mem_Ioc, mem_ofPred_eq]
    rw [div_lt_iff₀ hs, le_div_iff₀ hs, mul_comm (Z ω) s, mul_comm]
  rw [hset, ← setIntegral_map measurableSet_Ioc (continuous_gAlpha α).aestronglyMeasurable
    hm.aemeasurable, setIntegral_Ioc_eq_deriv (hasDerivAt_gAlpha α) (continuous_gAlphaDeriv α) hAB,
    map_real_Ioc_eq P hZ hs hAB]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hAB] at hu
  simp only [map_real_Ioc_eq P hZ hs hu.2]

end TailLemmas

/-! ### Integration by parts for the limit integral -/

/-- `∫_{(A,B]} g y^{-α-1} dy` by parts: the Lévy-side counterpart of `setIntegral_Ioc_eq_deriv`. -/
theorem middle_identity (α : ℝ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    gAlpha α A * (((A ^ (-α) - B ^ (-α) : ℝ)) : ℂ) +
        ∫ u in A..B, gAlphaDeriv α u * ((u ^ (-α) - B ^ (-α) : ℝ) : ℂ) =
      (α : ℂ) * ∫ y in Ioc A B, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ) := by
  have hpos : ∀ x ∈ uIcc A B, 0 < x := fun x hx => by
    rw [uIcc_of_le hAB] at hx; exact hA.trans_le hx.1
  have hc1 : ContinuousOn (fun u : ℝ => gAlphaDeriv α u * ((u ^ (-α) - B ^ (-α) : ℝ) : ℂ))
      (uIcc A B) := by
    intro x hx
    have := hpos x hx
    apply ContinuousAt.continuousWithinAt
    have h1 := Real.continuousAt_rpow_const x (-α) (Or.inl this.ne')
    have h2 : ContinuousAt (fun u : ℝ => ((u ^ (-α) - B ^ (-α) : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (h1.sub continuousAt_const)
    exact (continuous_gAlphaDeriv α).continuousAt.mul h2
  have hc2 : ContinuousOn (fun u : ℝ => gAlpha α u * ((u ^ (-α - 1) : ℝ) : ℂ)) (uIcc A B) := by
    intro x hx
    have := hpos x hx
    apply ContinuousAt.continuousWithinAt
    have h1 := Real.continuousAt_rpow_const x (-α - 1) (Or.inl this.ne')
    exact (continuous_gAlpha α).continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp h1)
  have hderiv : ∀ x ∈ uIcc A B, HasDerivAt (fun y : ℝ => gAlpha α y * ((y ^ (-α) - B ^ (-α) : ℝ) : ℂ))
      (gAlphaDeriv α x * ((x ^ (-α) - B ^ (-α) : ℝ) : ℂ) +
        (-(α : ℂ)) * (gAlpha α x * ((x ^ (-α - 1) : ℝ) : ℂ))) x := by
    intro x hx
    have hx0 := hpos x hx
    have hr : HasDerivAt (fun y : ℝ => y ^ (-α)) (-α * x ^ (-α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hr2 : HasDerivAt (fun y : ℝ => ((y ^ (-α) - B ^ (-α) : ℝ) : ℂ))
        ((-α * x ^ (-α - 1) : ℝ) : ℂ) x :=
      (hr.sub_const (B ^ (-α))).ofReal_comp
    have := (hasDerivAt_gAlpha α x).mul hr2
    convert this using 1
    push_cast
    ring
  have hc3 : ContinuousOn
      (fun u : ℝ => (-(α : ℂ)) * (gAlpha α u * ((u ^ (-α - 1) : ℝ) : ℂ))) (uIcc A B) :=
    continuousOn_const.mul hc2
  have hint := (hc1.add hc3).intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_add hc1.intervalIntegrable hc3.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hftc
  rw [sub_self, Complex.ofReal_zero, mul_zero, zero_sub] at hftc
  rw [← intervalIntegral.integral_of_le hAB]
  linear_combination hftc

/-! ### The finite-window Abelian lemma -/

section Middle

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The tail function `x ↦ P(Z > x)` is antitone. -/
theorem antitone_tailReal (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    Antitone fun x : ℝ => P.real {ω | x < Z ω} := by
  intro x y hxy
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt hxy hω

/-- Quantitative scaled tail bound from `x^α P(Z > x) ≤ K` for `x ≥ X₀`. -/
theorem scaled_tail_le {P : Measure Ω} {Z : Ω → ℝ} {α K X₀ : ℝ}
    (hXb : ∀ x : ℝ, X₀ ≤ x → x ^ α * P.real {ω | x < Z ω} ≤ K) {s u : ℝ} (hs : 0 < s)
    (hu : 0 < u) (hx : X₀ ≤ u / s) :
    s ^ (-α) * P.real {ω | u / s < Z ω} ≤ K * u ^ (-α) := by
  have h := hXb _ hx
  have hu' : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have hs' : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have e : s ^ (-α) * P.real {ω | u / s < Z ω} =
      u ^ (-α) * ((u / s) ^ α * P.real {ω | u / s < Z ω}) := by
    rw [Real.div_rpow hu.le hs.le, Real.rpow_neg hu.le, Real.rpow_neg hs.le]
    field_simp
  rw [e, mul_comm K]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.le _)

/-- **(T1-mid)** Finite-window Abelian lemma: for `0 < A < B`,
`s^{-α} E[g_α(sZ); A/s < Z ≤ B/s] → C α ∫_A^B g_α(y) y^{-α-1} dy` as `s ↓ 0`. -/
theorem abelian_middle (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {α C : ℝ} (hα0 : 0 < α)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) *
        ∫ ω in {ω | A / s < Z ω ∧ Z ω ≤ B / s}, gAlpha α (s * Z ω) ∂P)
      (𝓝[>] 0)
      (𝓝 (((C * α : ℝ) : ℂ) * ∫ y in Ioc A B, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ))) := by
  obtain ⟨X₀, hX₀, hXb⟩ := exists_tail_bound_atTop hup
  have hB : 0 < B := hA.trans hAB
  set T : ℝ → ℝ := fun x => P.real {ω | x < Z ω} with hT
  have hTanti : Antitone T := antitone_tailReal P Z
  have hTnn : ∀ x, 0 ≤ T x := fun x => measureReal_nonneg
  -- the integrand family
  let F : ℝ → ℝ → ℂ := fun s u =>
    gAlphaDeriv α u * ((s ^ (-α) * (T (u / s) - T (B / s)) : ℝ) : ℂ)
  have hdct : Tendsto (fun s : ℝ => ∫ u in A..B, F s u) (𝓝[>] 0)
      (𝓝 (∫ u in A..B, gAlphaDeriv α u * ((C * u ^ (-α) - C * B ^ (-α) : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * ((|C| + 1) * A ^ (-α))) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun s => ?_
      have hm : Measurable fun u : ℝ => T (u / s) :=
        hTanti.measurable.comp (measurable_id.div_const s)
      refine Measurable.aestronglyMeasurable ?_
      exact (continuous_gAlphaDeriv α).measurable.mul
        (Complex.measurable_ofReal.comp (measurable_const.mul (hm.sub measurable_const)))
    · have hmem : Ioo (0 : ℝ) (A / X₀) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hmem] with s hs
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le hAB.le] at hu
      have hs0 : 0 < s := hs.1
      have hu0 : 0 < u := hA.trans hu.1
      have hx : X₀ ≤ u / s := by
        rw [le_div_iff₀ hs0]
        have := hs.2
        rw [lt_div_iff₀ hX₀] at this
        nlinarith [hu.1]
      have h1 := scaled_tail_le hXb hs0 hu0 hx
      have h2 : u ^ (-α) ≤ A ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hA hu.1.le (by linarith)
      have h3 : T (B / s) ≤ T (u / s) := hTanti (div_le_div_of_nonneg_right hu.2 hs0.le)
      have h4 : 0 ≤ s ^ (-α) * (T (u / s) - T (B / s)) :=
        mul_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)
      have h5 : s ^ (-α) * (T (u / s) - T (B / s)) ≤ s ^ (-α) * T (u / s) := by
        have := Real.rpow_nonneg hs0.le (-α)
        nlinarith [hTnn (B / s)]
      simp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4]
      have hK : 0 ≤ |C| + 1 := by positivity
      have hq : s ^ (-α) * (T (u / s) - T (B / s)) ≤ (|C| + 1) * A ^ (-α) :=
        h5.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hK))
      exact mul_le_mul (norm_gAlphaDeriv_le α u) hq h4 (by norm_num)
    · refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le hAB.le] at hu
      have hu0 : 0 < u := hA.trans hu.1
      have h1 := tendsto_scaled_tail hup hu0
      have h2 := tendsto_scaled_tail hup hB
      have h3 : Tendsto (fun s : ℝ => s ^ (-α) * (T (u / s) - T (B / s))) (𝓝[>] 0)
          (𝓝 (C * u ^ (-α) - C * B ^ (-α))) := by
        simpa [mul_sub] using h1.sub h2
      exact tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto _).comp h3)
  have hfirst : Tendsto (fun s : ℝ => gAlpha α A *
      ((s ^ (-α) * (T (A / s) - T (B / s)) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (gAlpha α A * ((C * A ^ (-α) - C * B ^ (-α) : ℝ) : ℂ))) := by
    have h1 := tendsto_scaled_tail hup hA
    have h2 := tendsto_scaled_tail hup hB
    have h3 : Tendsto (fun s : ℝ => s ^ (-α) * (T (A / s) - T (B / s))) (𝓝[>] 0)
        (𝓝 (C * A ^ (-α) - C * B ^ (-α))) := by
      simpa [mul_sub] using h1.sub h2
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp h3)
  have hsum := hfirst.add hdct
  have hval : gAlpha α A * ((C * A ^ (-α) - C * B ^ (-α) : ℝ) : ℂ) +
      ∫ u in A..B, gAlphaDeriv α u * ((C * u ^ (-α) - C * B ^ (-α) : ℝ) : ℂ) =
      ((C * α : ℝ) : ℂ) * ∫ y in Ioc A B, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ) := by
    have h := middle_identity α hA hAB.le
    have e1 : ∫ u in A..B, gAlphaDeriv α u * ((C * u ^ (-α) - C * B ^ (-α) : ℝ) : ℂ) =
        (C : ℂ) * ∫ u in A..B, gAlphaDeriv α u * ((u ^ (-α) - B ^ (-α) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      push_cast; ring
    rw [e1]
    push_cast at h ⊢
    linear_combination (C : ℂ) * h
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [F]
  rw [window_integral_eq P hZ α hs hAB.le, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [T]
    push_cast; ring

end Middle

end

end

end BipolarUniversality.StableFCLT
