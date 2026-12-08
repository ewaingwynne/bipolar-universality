module

public import BipolarUniversality.Internal.Sec6.Boundary
public import BipolarUniversality.Internal.Sec6.Engine

/-!
# The abstract SDP core: expansions of `ε(iy)` and `δ(iy)`

Source: `paper.txt:L4125-L4170`, PDF pp. 65-66 ((6.26)-(6.31)).

From the boundary bounds (`sdp_boundary`), the harmonic engine (`harmonic_engine`,
`exists_tendsto_re_of_grad`) and the real-axis structure of `ε(iy)`, `δ(iy)` (real, nonpositive, nonzero) we get
integers `n, m` and `c₁` with, for `α = (m - n) - arccos ρ / π`,
`ε(iy) = -√(σ_L/σ_R) e^{c₁/2} y^α (1 + o(1))` and `δ(iy) = -√(σ_R/σ_L) e^{c₁/2} y^α (1 + o(1))`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Sec5 BipolarUniversality.Sec6Aux
  BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec6

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem analyticAt_T1s (hG : SdpLaw qG) (hH : SdpLaw qH) {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ}
    (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (κ k : ℝ) {z : ℂ}
    (hz : z ∈ halfDiskOpen r) : AnalyticAt ℂ (T1s qG qH κ k) z := by
  have a1 := analyticAt_Lex hG hr (fun z hz => hcG.trans_le (hMG z hz)) hz
  have a2 := analyticAt_Lex hH hr (fun z hz => hcH.trans_le (hMH z hz)) hz
  have a3 : AnalyticAt ℂ (fun w : ℂ => Complex.log (-I * w)) z :=
    AnalyticAt.clog (by fun_prop) (neg_I_mul_mem_slitPlane' (halfDiskOpen_subset_punctured r hz))
  unfold T1s
  exact ((a1.add a2).sub (analyticAt_const.mul a3)).sub analyticAt_const

theorem analyticAt_T2s (hG : SdpLaw qG) (hH : SdpLaw qH) {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ}
    (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (c : ℝ) {z : ℂ}
    (hz : z ∈ halfDiskOpen r) : AnalyticAt ℂ (T2s qG qH c) z := by
  have a1 := analyticAt_Lex hG hr (fun z hz => hcG.trans_le (hMG z hz)) hz
  have a2 := analyticAt_Lex hH hr (fun z hz => hcH.trans_le (hMH z hz)) hz
  unfold T2s
  exact (a1.sub a2).sub analyticAt_const

theorem continuousOn_T1s (hG : SdpLaw qG) (hH : SdpLaw qH) {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ}
    (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (κ k : ℝ) :
    ContinuousOn (T1s qG qH κ k) (halfDiskPunctured r) := by
  have c1 := continuousOn_Lex hG hr (fun z hz => hcG.trans_le (hMG z hz))
  have c2 := continuousOn_Lex hH hr (fun z hz => hcH.trans_le (hMH z hz))
  have c3 : ContinuousOn (fun w : ℂ => Complex.log (-I * w)) (halfDiskPunctured r) :=
    ContinuousOn.clog (by fun_prop) fun z hz => neg_I_mul_mem_slitPlane' hz
  unfold T1s
  exact ((c1.add c2).sub (continuousOn_const.mul c3)).sub continuousOn_const

theorem continuousOn_T2s (hG : SdpLaw qG) (hH : SdpLaw qH) {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ}
    (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (c : ℝ) :
    ContinuousOn (T2s qG qH c) (halfDiskPunctured r) := by
  have c1 := continuousOn_Lex hG hr (fun z hz => hcG.trans_le (hMG z hz))
  have c2 := continuousOn_Lex hH hr (fun z hz => hcH.trans_le (hMH z hz))
  unfold T2s
  exact (c1.sub c2).sub continuousOn_const

theorem abs_im_T1s_le {r : ℝ} (hr : r ≤ 1 / 2) (κ k : ℝ) {z : ℂ}
    (hz : z ∈ halfDiskPunctured r) :
    |(T1s qG qH κ k z).im| ≤ 2 * (6 * Real.pi + 1) + |κ| * Real.pi + |k| := by
  have e1 := abs_im_Lex_le (q := qG) hr hz
  have e2 := abs_im_Lex_le (q := qH) hr hz
  have e3 : |(Complex.log (-I * z)).im| ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  have him : (T1s qG qH κ k z).im =
      (Lex qG z).im + (Lex qH z).im - κ * (Complex.log (-I * z)).im - k := by
    simp [T1s, Complex.mul_im]
  rw [him]
  have e4 : |κ * (Complex.log (-I * z)).im| ≤ |κ| * Real.pi := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg κ)
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  obtain ⟨c1, c2⟩ := abs_le.1 e4
  have hk1 := neg_abs_le k
  have hk2 := le_abs_self k
  rw [abs_le]
  constructor <;> linarith

theorem abs_re_T2s_le (hG : SdpLaw qG) (hH : SdpLaw qH) {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ}
    (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (c : ℝ) {z : ℂ}
    (hz : z ∈ halfDiskPunctured r) :
    |(T2s qG qH c z).re| ≤ ((|Real.log (cG / 4)| + |Real.log 4|) + (|Real.log (cH / 4)| + |Real.log 4|) + |c|)
      + 4 * |Real.log ‖z‖| := by
  rw [T2s_re]
  have e1 := abs_re_Lex_le hG hr hcG hMG hz
  have e2 := abs_re_Lex_le hH hr hcH hMH hz
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  rw [abs_le]
  constructor <;> linarith

theorem re_T1s_I_mul {r : ℝ} (hr : r ≤ 1 / 2) {cG cH : ℝ} (hcG : 0 < cG) (hcH : 0 < cH)
    (hMG : ∀ z ∈ halfDiskPunctured r, cG ≤ (defectM qG z).re)
    (hMH : ∀ z ∈ halfDiskPunctured r, cH ≤ (defectM qH z).re) (κ k : ℝ) {y : ℝ} (hy : 0 < y)
    (hz : (I * (y : ℂ)) ∈ halfDiskPunctured r) :
    (T1s qG qH κ k (I * y)).re = Real.log ‖lawDefect qG (I * y)‖ + Real.log ‖lawDefect qH (I * y)‖
      - κ * Real.log y := by
  have r1 := re_Lex hr (fun z hz => hcG.trans_le (hMG z hz)) hz
  have r2 := re_Lex hr (fun z hz => hcH.trans_le (hMH z hz)) hz
  simp only [T1s, Complex.sub_re, Complex.add_re, Complex.log_re, ofReal_mul_I_aux,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, r1, r2, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem lawDefect_I_mul_eq_neg_norm (h : SdpLaw qG) {y : ℝ} (hy : 0 ≤ y) :
    lawDefect qG (I * y) = ((-‖lawDefect qG (I * y)‖ : ℝ) : ℂ) := by
  have him := lawDefect_I_mul_im qG y
  have hre := lawDefect_I_mul_re_le h.nonneg h.sum_one h.supp h.mean hy
  have hz : lawDefect qG (I * y) = (((lawDefect qG (I * y)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  have hn : ‖lawDefect qG (I * y)‖ = -(lawDefect qG (I * y)).re := by
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
  rw [hn, neg_neg]
  exact hz

/-- **Abstract core of Proposition 2.3** (6.30), (6.31) with the exponent `α = (m - n) - arccos ρ / π`. -/
theorem sdp_core (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hη1 : η < 1) (hG : SdpLaw qG) (hH : SdpLaw qH) (h61 : Rel61 σL σR ρ η qG qH) :
    ∃ (n m : ℤ) (c₁ : ℝ),
      (fun y : ℝ => lawDefect qG (I * y) +
          ((√(σL / σR) * Real.exp (c₁ / 2) * y ^ (((m - n : ℤ) : ℝ) - Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (((m - n : ℤ) : ℝ) - Real.arccos ρ / Real.pi)) ∧
      (fun y : ℝ => lawDefect qH (I * y) +
          ((√(σR / σL) * Real.exp (c₁ / 2) * y ^ (((m - n : ℤ) : ℝ) - Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (((m - n : ℤ) : ℝ) - Real.arccos ρ / Real.pi)) := by
  have hpi := Real.pi_pos
  obtain ⟨r₀, cG, cH, n, m, C, hr₀, hr₀h, hcG, hcH, hMG, hMH, hC, hbd⟩ :=
    sdp_boundary hσL hσR hρ0 hρ1 hη0 hG hH h61
  set κ : ℝ := 2 * (((m - n : ℤ) : ℝ) * Real.pi - Real.arccos ρ) / Real.pi with hκ
  set k : ℝ := ((m + n : ℤ) : ℝ) * Real.pi with hk
  set c : ℝ := Real.log (σL / σR) with hc
  set α : ℝ := ((m - n : ℤ) : ℝ) - Real.arccos ρ / Real.pi with hα
  have h2α : 2 * α = κ := by rw [hα, hκ]; field_simp
  have hMGp : ∀ z ∈ halfDiskPunctured r₀, 0 < (defectM qG z).re := fun z hz => hcG.trans_le (hMG z hz)
  have hMHp : ∀ z ∈ halfDiskPunctured r₀, 0 < (defectM qH z).re := fun z hz => hcH.trans_le (hMH z hz)
  obtain ⟨⟨r₁, C', hr₁, hr₁r, hC', hg⟩, hT2⟩ := harmonic_engine (T1 := T1s qG qH κ k)
    (T2 := T2s qG qH c) (M := 2 * (6 * Real.pi + 1) + |κ| * Real.pi + |k|)
    (A := ((|Real.log (cG / 4)| + |Real.log 4|) + (|Real.log (cH / 4)| + |Real.log 4|) + |c|)) (B := 4)
    hr₀ hC.le hr₀h hη0 hη1
    (fun z hz => analyticAt_T1s hG hH hr₀h hcG hcH hMG hMH κ k hz)
    (fun z hz => analyticAt_T2s hG hH hr₀h hcG hcH hMG hMH c hz)
    (continuousOn_T1s hG hH hr₀h hcG hcH hMG hMH κ k) (continuousOn_T2s hG hH hr₀h hcG hcH hMG hMH c)
    (fun z hz => abs_im_T1s_le hr₀h κ k hz)
    (fun z hz => abs_re_T2s_le hG hH hr₀h hcG hcH hMG hMH c hz) hbd
  obtain ⟨L, hL⟩ := exists_tendsto_re_of_grad hr₁ hr₁r hη0
    (fun z hz => analyticAt_T1s hG hH hr₀h hcG hcH hMG hMH κ k hz) hg
  have hmem : ∀ y : ℝ, 0 < y → y < r₀ → (I * (y : ℂ)) ∈ halfDiskPunctured r₀ := by
    intro y hy0 hyr
    refine ⟨by simp [hy0.le], ?_, ?_⟩ <;> simp [abs_of_pos hy0, hy0, hyr]
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y < r₀ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr₀] with y hy hy'
    exact ⟨hy, hy'.2⟩
  set e : ℝ → ℝ := fun y => ‖lawDefect qG (I * y)‖ with he
  set d : ℝ → ℝ := fun y => ‖lawDefect qH (I * y)‖ with hd
  have hepos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < e y := by
    filter_upwards [hev] with y hy
    exact norm_pos_iff.2 (lawDefect_ne_zero hr₀h hMGp (hmem y hy.1 hy.2))
  have hdpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < d y := by
    filter_upwards [hev] with y hy
    exact norm_pos_iff.2 (lawDefect_ne_zero hr₀h hMHp (hmem y hy.1 hy.2))
  have hP : Tendsto (fun y => Real.log (e y) + Real.log (d y) - 2 * α * Real.log y)
      (𝓝[>] 0) (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [hev] with y hy
    rw [re_T1s_I_mul hr₀h hcG hcH hMG hMH κ k hy.1 (hmem y hy.1 hy.2), h2α]
  have hQ : Tendsto (fun y => Real.log (e y) - Real.log (d y) - c) (𝓝[>] 0) (𝓝 0) := by
    refine hT2.congr' ?_
    filter_upwards [hev] with y hy
    have hz := hmem y hy.1 hy.2
    rw [T2s_re, re_Lex hr₀h hMGp hz, re_Lex hr₀h hMHp hz]
  obtain ⟨hE, hD⟩ := ratio_sq_tendsto (c := c) hepos hdpos hP hQ
  have hy : 0 < σL / σR := by positivity
  have hexpc : Real.exp c = σL / σR := Real.exp_log hy
  have hg0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ^ α :=
    eventually_nhdsWithin_of_forall fun y hy0 => Real.rpow_pos_of_pos hy0 _
  have hnn1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ e y := Eventually.of_forall fun y => norm_nonneg _
  have hnn2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ d y := Eventually.of_forall fun y => norm_nonneg _
  have hE' := tendsto_div_of_sq hnn1 hg0 hE
  have hD' := tendsto_div_of_sq hnn2 hg0 hD
  have hKe : √(Real.exp (L + c)) = √(σL / σR) * Real.exp (L / 2) := by
    rw [Real.exp_add, Real.sqrt_mul (Real.exp_pos _).le, hexpc, ← Real.exp_half, mul_comm]
  have hKd : √(Real.exp (L - c)) = √(σR / σL) * Real.exp (L / 2) := by
    rw [Real.exp_sub, Real.sqrt_div (Real.exp_pos _).le, hexpc, ← Real.exp_half]
    have h1 : σR / σL = (σL / σR)⁻¹ := (inv_div σL σR).symm
    rw [h1, Real.sqrt_inv]
    ring
  refine ⟨n, m, L, ?_, ?_⟩
  · have hlo := isLittleO_of_tendsto_div hg0 hE'
    rw [hKe] at hlo
    refine isLittleO_norm_left.1 ?_
    refine (hlo.norm_left).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hz := lawDefect_I_mul_eq_neg_norm hG (le_of_lt (show (0 : ℝ) < y from hy0))
    rw [hz, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show -‖lawDefect qG (I * y)‖ + √(σL / σR) * Real.exp (L / 2) * y ^ α =
      -(‖lawDefect qG (I * y)‖ - √(σL / σR) * Real.exp (L / 2) * y ^ α) by ring, abs_neg]
  · have hlo := isLittleO_of_tendsto_div hg0 hD'
    rw [hKd] at hlo
    refine isLittleO_norm_left.1 ?_
    refine (hlo.norm_left).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hz := lawDefect_I_mul_eq_neg_norm hH (le_of_lt (show (0 : ℝ) < y from hy0))
    rw [hz, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show -‖lawDefect qH (I * y)‖ + √(σR / σL) * Real.exp (L / 2) * y ^ α =
      -(‖lawDefect qH (I * y)‖ - √(σR / σL) * Real.exp (L / 2) * y ^ α) by ring, abs_neg]

end BipolarUniversality.Sec6
