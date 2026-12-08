module

public import BipolarUniversality.Internal.Sec6.Ratio

/-!
# Lemma 6.3, second half: finite means force `a = b = 0`

Source: `paper.txt:L3640-L3672` (Lemma 6.3, "We now show that `E[X] = 0` and `E[Y] = 0`"), PDF p. 57.

For laws `qG`, `qH` on `ℤ` with finite first absolute moments satisfying the relation (6.4)
(`Rel61`), both means vanish.  `tendsto_lawDefect_div` is the expansion `ε(t) = -i a t + o(t)`
(`[Dur19, Theorem 3.3.18]`); `sdp_ratio_gen` is Proposition 6.2 for arbitrary laws (no mean assumption,
cf. `sdp_ratio`); `zero_means_of_rel61` runs the case analysis of the paper (argument or modulus of
`ε(t)/δ(t)` would contradict (6.5)).
-/

public section

open Complex Filter Topology Asymptotics
open BipolarUniversality.CharFun BipolarUniversality.Sec5 BipolarUniversality.Sec6Aux

namespace BipolarUniversality.Sec6

theorem tendsto_lawDefect_div {q : ℤ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hs : Summable fun k : ℤ => |(k : ℝ)| * q k) :
    Tendsto (fun t : ℝ => lawDefect q t / t) (𝓝[>] 0)
      (𝓝 (-I * ((∑' k : ℤ, (k : ℝ) * q k : ℝ) : ℂ))) := by
  have hone : HasSum (fun k : ℤ => (q k : ℂ)) 1 := by simpa using Complex.hasSum_ofReal.2 hq1
  have hrepr : ∀ t : ℝ, lawDefect q t / t = ∑' k : ℤ, (q k : ℂ) * ((1 - cexp (I * t * k)) / t) := by
    intro t
    have hsum := summable_lawChar_term_real q hq0 hq1 t
    have h1 : lawDefect q t = ∑' k : ℤ, ((q k : ℂ) - (q k : ℂ) * cexp (I * t * k)) := by
      rw [Summable.tsum_sub hone.summable hsum, hone.tsum_eq]; rfl
    rw [h1, ← tsum_div_const]
    refine tsum_congr fun k => ?_
    ring
  simp_rw [hrepr]
  have hlim : -I * ((∑' k : ℤ, (k : ℝ) * q k : ℝ) : ℂ) = ∑' k : ℤ, (q k : ℂ) * (-I * k) := by
    push_cast
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℤ => |(k : ℝ)| * q k) hs ?_ ?_
  · intro k
    have hd : HasDerivAt (fun t : ℝ => cexp (I * k * (t : ℂ))) (I * k) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).ofReal_comp).const_mul (I * k)).cexp
      simpa using this
    have hs' := (hasDerivAt_iff_tendsto_slope.1 hd)
    have hs'' : Tendsto (fun t : ℝ => (1 - cexp (I * t * k)) / t) (𝓝[≠] 0) (𝓝 (-(I * k))) := by
      have := hs'.neg
      refine this.congr fun t => ?_
      simp only [slope_def_module, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, Complex.real_smul, Complex.ofReal_inv]
      rw [show I * (t : ℂ) * k = I * k * t by ring]
      ring
    have := (hs''.mono_left (nhdsWithin_mono _ (fun x hx => (Set.mem_Ioi.1 hx).ne'))).const_mul (q k : ℂ)
    convert this using 2
    ring
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    have ht' : (0:ℝ) < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k), norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht'.le, norm_sub_rev]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * k)
    have h' : ‖cexp (I * t * k) - 1‖ ≤ t * |(k:ℝ)| := by
      have : I * (t:ℂ) * k = I * ((t * k : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      refine h.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht']
    rw [mul_comm |(k:ℝ)|]
    calc q k * (‖cexp (I * t * k) - 1‖ / t) ≤ q k * (t * |(k:ℝ)| / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' ht'.le) (hq0 k)
      _ = q k * |(k:ℝ)| := by field_simp

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

/-- Proposition 6.2 (SDP form) for arbitrary laws on `ℤ` (no mean assumption). -/
theorem sdp_ratio_gen (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hG0 : ∀ k, 0 ≤ qG k) (hG1 : HasSum qG 1) (hGne : ∃ k l : ℤ, 0 < qG k ∧ 0 < qG l ∧ k ≠ l)
    (hH0 : ∀ k, 0 ≤ qH k) (hH1 : HasSum qH 1) (hHne : ∃ k l : ℤ, 0 < qH k ∧ 0 < qH l ∧ k ≠ l)
    (h61 : Rel61 σL σR ρ η qG qH) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t ∈ Set.Ioo 0 r₁,
        lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
        |(lawDefect qG t).arg + (lawDefect qH t).arg - lam.arg| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ∧
        |Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖) - Real.log (σL / σR)| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η := by
  have e1 : ∀ t : ℝ, 1 - (starRingEnd ℂ) (lawChar (refl qG) t) = lawDefect qG t := fun t => by
    rw [lawChar_refl_real, Complex.conj_conj]; rfl
  have e2 : ∀ t : ℝ, lawDefect (refl qH) t = 1 - (starRingEnd ℂ) (lawChar qH t) := fun t => by
    unfold lawDefect; rw [lawChar_refl_real]
  have h51 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar (refl qG) t)) ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * ((1 - (starRingEnd ℂ) (lawChar (refl qG) t)) *
            lawDefect (refl qH) t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * lawDefect (refl qH) t ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => (‖1 - (starRingEnd ℂ) (lawChar (refl qG) t)‖ + ‖lawDefect (refl qH) t‖) ^ (2 + η) := by
    simp only [e1, e2]
    exact h61
  obtain ⟨r₁, hr₁, lam, hlam, C₁, K, hC₁, hK, hb⟩ := lemma54_pos hσL hσR hρ0 hρ1 hη0
    (refl_nonneg hG0) (hasSum_refl hG1) (refl_two_pos hGne)
    (refl_nonneg hH0) (hasSum_refl hH1) (refl_two_pos hHne) h51
  refine ⟨r₁, hr₁, lam, hlam, C₁, hC₁, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hb t ht
  simp only [lawDefect_refl_real] at h1 h2 h3 h4
  have hre1 : 0 ≤ (lawDefect qG t).re := lawDefect_re_nonneg qG hG0 hG1 t
  have hre2 : 0 ≤ (lawDefect qH t).re := lawDefect_re_nonneg qH hH0 hH1 t
  refine ⟨fun h0 => h1 (by rw [h0]; simp), fun h0 => h2 (by rw [h0]; simp), ?_, ?_⟩
  · rw [arg_conj_eq_neg (Or.inr hre1), arg_conj_eq_neg (Or.inr hre2)] at h3
    simp only [Complex.norm_conj] at h3
    rw [← abs_neg]
    convert h3 using 2; ring
  · simpa only [Complex.norm_conj] using h4

theorem arg_neg_I_mul_ofReal {a : ℝ} (ha : a ≠ 0) :
    (-I * (a : ℂ)).arg = if 0 < a then -(Real.pi / 2) else Real.pi / 2 := by
  split_ifs with h
  · rw [show -I * (a : ℂ) = (a : ℂ) * (-I) by ring, Complex.arg_real_mul _ h, Complex.arg_neg_I]
  · have : a < 0 := lt_of_le_of_ne (not_lt.1 h) ha
    rw [show -I * (a : ℂ) = ((-a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.arg_real_mul _ (by linarith), Complex.arg_I]

theorem zero_means_of_rel61 (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hG0 : ∀ k, 0 ≤ qG k) (hG1 : HasSum qG 1) (hGne : ∃ k l : ℤ, 0 < qG k ∧ 0 < qG l ∧ k ≠ l)
    (hGs : Summable fun k : ℤ => |(k : ℝ)| * qG k)
    (hH0 : ∀ k, 0 ≤ qH k) (hH1 : HasSum qH 1) (hHne : ∃ k l : ℤ, 0 < qH k ∧ 0 < qH l ∧ k ≠ l)
    (hHs : Summable fun k : ℤ => |(k : ℝ)| * qH k)
    (h61 : Rel61 σL σR ρ η qG qH) :
    (∑' k : ℤ, (k : ℝ) * qG k) = 0 ∧ (∑' k : ℤ, (k : ℝ) * qH k) = 0 := by
  obtain ⟨r₁, hr₁, lam, hlam, C₁, hC₁, hb⟩ := sdp_ratio_gen hσL hσR hρ0 hρ1 hη0 hG0 hG1 hGne hH0 hH1 hHne h61
  set a := ∑' k : ℤ, (k : ℝ) * qG k with ha_def
  set b := ∑' k : ℤ, (k : ℝ) * qH k with hb_def
  have hTG := tendsto_lawDefect_div hG0 hG1 hGs
  have hTH := tendsto_lawDefect_div hH0 hH1 hHs
  rw [← ha_def] at hTG
  rw [← hb_def] at hTH
  have hmem : Set.Ioo 0 r₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr₁
  -- small defects
  have hεt : Tendsto (fun t : ℝ => lawDefect qG t) (𝓝[>] 0) (𝓝 0) := by
    have := hTG.mul (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => (t : ℂ)) (s := Set.Ioi 0)
      (Complex.continuous_ofReal.tendsto' 0 0 (by simp)))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.1 ht).ne'
    field_simp
  have hδt : Tendsto (fun t : ℝ => lawDefect qH t) (𝓝[>] 0) (𝓝 0) := by
    have := hTH.mul (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => (t : ℂ)) (s := Set.Ioi 0)
      (Complex.continuous_ofReal.tendsto' 0 0 (by simp)))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.1 ht).ne'
    field_simp
  have hat : Tendsto (fun t : ℝ => C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => ‖lawDefect qG t‖ + ‖lawDefect qH t‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hεt.norm.add hδt.norm
    have h1 := (Real.continuousAt_rpow_const 0 η (Or.inr hη0.le)).tendsto.comp h0
    simpa [Real.zero_rpow hη0.ne'] using h1.const_mul C₁
  -- ratio of norms
  have hr : Tendsto (fun t : ℝ => ‖lawDefect qG t‖ / ‖lawDefect qH t‖) (𝓝[>] 0) (𝓝 (σL / σR)) := by
    have hlog : Tendsto (fun t : ℝ => Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖)) (𝓝[>] 0)
        (𝓝 (Real.log (σL / σR))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hat
      filter_upwards [hmem] with t ht
      exact (hb t ht).2.2.2
    have := (Real.continuous_exp.tendsto _).comp hlog
    rw [Real.exp_log (by positivity)] at this
    refine this.congr' ?_
    filter_upwards [hmem] with t ht
    have h1 := norm_pos_iff.2 (hb t ht).1
    have h2 := norm_pos_iff.2 (hb t ht).2.1
    simp only [Function.comp]
    rw [Real.exp_log (by positivity)]
  have hrt : ∀ t ∈ Set.Ioo (0:ℝ) r₁, ‖lawDefect qG t‖ / ‖lawDefect qH t‖ =
      ‖lawDefect qG t / t‖ / ‖lawDefect qH t / t‖ := by
    intro t ht
    have h0 : (0:ℝ) < t := ht.1
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h2 := norm_pos_iff.2 (hb t ht).2.1
    field_simp
  have hq : 0 < σL / σR := by positivity
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exact ⟨ha0, hb0⟩
    · exfalso
      have hnum : Tendsto (fun t : ℝ => ‖lawDefect qG t / t‖) (𝓝[>] 0) (𝓝 0) := by
        simpa [ha0] using hTG.norm
      have hden : Tendsto (fun t : ℝ => ‖lawDefect qH t / t‖) (𝓝[>] 0) (𝓝 ‖-I * (b : ℂ)‖) := hTH.norm
      have hbn : ‖-I * (b : ℂ)‖ ≠ 0 := by simpa using hb0
      have := hnum.div hden hbn
      rw [zero_div] at this
      have h2 := tendsto_nhds_unique (hr.congr' (by
        filter_upwards [hmem] with t ht; exact hrt t ht)) this
      exact hq.ne' (by rw [h2])
  · exfalso
    by_cases hb0 : b = 0
    · have hden : Tendsto (fun t : ℝ => ‖lawDefect qG t / t‖) (𝓝[>] 0) (𝓝 ‖-I * (a : ℂ)‖) := hTG.norm
      have hnum : Tendsto (fun t : ℝ => ‖lawDefect qH t / t‖) (𝓝[>] 0) (𝓝 0) := by
        simpa [hb0] using hTH.norm
      have han : ‖-I * (a : ℂ)‖ ≠ 0 := by simpa using ha0
      have h1 := hnum.div hden han
      rw [zero_div] at h1
      have h2 := hr.inv₀ hq.ne'
      have h3 : Tendsto (fun t : ℝ => (‖lawDefect qG t‖ / ‖lawDefect qH t‖)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        h1.congr' (by filter_upwards [hmem] with t ht; simp only [Pi.div_apply]; rw [hrt t ht, inv_div])
      have := tendsto_nhds_unique h2 h3
      exact (inv_pos.2 hq).ne' this
    · -- both nonzero: arguments
      have hcG : -I * (a : ℂ) ∈ Complex.slitPlane := by
        right; simpa using ha0
      have hcH : -I * (b : ℂ) ∈ Complex.slitPlane := by
        right; simpa using hb0
      have hargG : Tendsto (fun t : ℝ => (lawDefect qG t).arg) (𝓝[>] 0) (𝓝 (-I * (a : ℂ)).arg) := by
        refine ((Complex.continuousAt_arg hcG).tendsto.comp hTG).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Function.comp]
        have h0 : (0:ℝ) < t := ht
        conv_rhs => rw [show lawDefect qG t = (t : ℂ) * (lawDefect qG t / t) by
          field_simp [(by exact_mod_cast h0.ne' : (t:ℂ) ≠ 0)]]
        rw [Complex.arg_real_mul _ h0]
      have hargH : Tendsto (fun t : ℝ => (lawDefect qH t).arg) (𝓝[>] 0) (𝓝 (-I * (b : ℂ)).arg) := by
        refine ((Complex.continuousAt_arg hcH).tendsto.comp hTH).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Function.comp]
        have h0 : (0:ℝ) < t := ht
        conv_rhs => rw [show lawDefect qH t = (t : ℂ) * (lawDefect qH t / t) by
          field_simp [(by exact_mod_cast h0.ne' : (t:ℂ) ≠ 0)]]
        rw [Complex.arg_real_mul _ h0]
      have hsum : Tendsto (fun t : ℝ => (lawDefect qG t).arg + (lawDefect qH t).arg) (𝓝[>] 0)
          (𝓝 lam.arg) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hat
        filter_upwards [hmem] with t ht
        simpa [Real.norm_eq_abs] using (hb t ht).2.2.1
      have heq := tendsto_nhds_unique (hargG.add hargH) hsum
      rw [arg_neg_I_mul_ofReal ha0, arg_neg_I_mul_ofReal hb0] at heq
      have him : lam.im ≠ 0 := by
        rcases hlam with h | h
        · rw [h]; exact (lamPlus_im hσL hσR hρ0 (by linarith)).ne'
        · rw [h]; exact (lamMinus_im hσL hσR hρ0 (by linarith)).ne
      have hpi := Real.pi_pos
      have hlt := Complex.neg_pi_lt_arg lam
      have hle := Complex.arg_le_pi lam
      have hne0 : lam.arg ≠ 0 := fun h0 => him (Complex.arg_eq_zero_iff.1 h0).2
      have hnepi : lam.arg ≠ Real.pi := fun h0 => him (Complex.arg_eq_pi_iff.1 h0).2
      split_ifs at heq with h1 h2 h2
      · linarith
      · exact hne0 (by linarith)
      · exact hne0 (by linarith)
      · exact hnepi (by linarith)

end BipolarUniversality.Sec6
