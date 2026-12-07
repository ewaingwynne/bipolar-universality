module

public import Mathlib

/-!
# Real-analysis lemmas for `γ` and `ρ`, (1.10) and (1.13)

For `ρ ∈ (-1, 0)` put `γ = √((4/π) arccos(-ρ))`.  Then `0 < γ < √2` and `ρ = -cos(γ² π / 4)`
(the paper's (1.10)), and `γ` is the unique number in `(0, √2)` with this property.  For
`0 < γ < √2` the exponents `(2 - γ²/2)/2` and `(2 + γ²/2)/2` lie in `(1/2, 1)` and `(1, 3/2)`,
and the skewness `(1 + 2ρ)/(1 - 2ρ)` has absolute value less than one.  Finally the bookkeeping of
the tail constants `c⁺ = c σ_L σ_R / (2 ν)` and `c⁻ = -c ρ σ_L σ_R / ν` of (1.13), for the
left-to-right (LDP) and the SDP skewness.

Everything is stated over the reals, without new global definitions.
-/

public section

namespace BipolarUniversality.Params

open Real

private theorem sq_lt_two_of_lt_sqrt {γ : ℝ} (h0 : 0 < γ) (h1 : γ < √2) : γ ^ 2 < 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- (1.10) inverted: for `ρ ∈ (-1, 0)`, `γ = √((4/π) arccos(-ρ))` has `0 < γ < √2` and
`ρ = -cos(γ² π / 4)`. -/
theorem gamma_spec {ρ : ℝ} (h1 : -1 < ρ) (h0 : ρ < 0) :
    0 < √(4 / π * arccos (-ρ)) ∧ √(4 / π * arccos (-ρ)) < √2 ∧
      ρ = -cos (√(4 / π * arccos (-ρ)) ^ 2 * π / 4) := by
  have hpi := Real.pi_pos
  have hac_pos : 0 < arccos (-ρ) := Real.arccos_pos.mpr (by linarith)
  have hac_lt : arccos (-ρ) < π / 2 := by
    rw [Real.arccos_lt_pi_div_two]; linarith
  have hsq : √(4 / π * arccos (-ρ)) ^ 2 = 4 / π * arccos (-ρ) := by
    rw [Real.sq_sqrt]; positivity
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · apply Real.sqrt_lt_sqrt (by positivity)
    calc 4 / π * arccos (-ρ) < 4 / π * (π / 2) := by gcongr
      _ = 2 := by field_simp; ring
  · rw [hsq]
    have : 4 / π * arccos (-ρ) * π / 4 = arccos (-ρ) := by field_simp
    rw [this, Real.cos_arccos (by linarith) (by linarith)]; ring

/-- Uniqueness: `√((4/π) arccos(-ρ))` is the only `γ ∈ (0, √2)` with `ρ = -cos(γ² π / 4)`. -/
theorem gamma_unique {ρ γ : ℝ} (h0 : 0 < γ) (h1 : γ < √2) (h : ρ = -cos (γ ^ 2 * π / 4)) :
    γ = √(4 / π * arccos (-ρ)) := by
  have hpi := Real.pi_pos
  have hs := sq_lt_two_of_lt_sqrt h0 h1
  have hθ0 : 0 ≤ γ ^ 2 * π / 4 := by positivity
  have hθ1 : γ ^ 2 * π / 4 ≤ π := by nlinarith
  have hneg : -ρ = cos (γ ^ 2 * π / 4) := by rw [h]; ring
  have hac : arccos (-ρ) = γ ^ 2 * π / 4 := by
    rw [hneg]; exact Real.arccos_cos hθ0 hθ1
  rw [hac]
  have : 4 / π * (γ ^ 2 * π / 4) = γ ^ 2 := by field_simp
  rw [this, Real.sqrt_sq h0.le]

/-- If `0 < γ < √2` then `ρ = -cos(γ² π / 4) ∈ (-1, 0)`. -/
theorem rho_mem_Ioo_of_gamma {γ : ℝ} (h0 : 0 < γ) (h1 : γ < √2) :
    -1 < -cos (γ ^ 2 * π / 4) ∧ -cos (γ ^ 2 * π / 4) < 0 := by
  have hpi := Real.pi_pos
  have hs := sq_lt_two_of_lt_sqrt h0 h1
  have hp : 0 < γ ^ 2 * π / 4 := by positivity
  have hq : γ ^ 2 * π / 4 < π / 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hq.le hp
    rw [Real.cos_zero] at this
    linarith
  · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, hq⟩]

/-- Ranges: `(2 - γ²/2)/2 ∈ (1/2, 1)` and `(2 + γ²/2)/2 ∈ (1, 3/2)` for `0 < γ < √2`. -/
theorem alpha_ranges {γ : ℝ} (h0 : 0 < γ) (h1 : γ < √2) :
    1 / 2 < (2 - γ ^ 2 / 2) / 2 ∧ (2 - γ ^ 2 / 2) / 2 < 1 ∧
      1 < (2 + γ ^ 2 / 2) / 2 ∧ (2 + γ ^ 2 / 2) / 2 < 3 / 2 := by
  have hs := sq_lt_two_of_lt_sqrt h0 h1
  have := sq_pos_of_pos h0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The skewness `(1 + 2ρ)/(1 - 2ρ)` has absolute value less than one when `ρ < 0`. -/
theorem abs_skew_lt_one {ρ : ℝ} (h : ρ < 0) : |(1 + 2 * ρ) / (1 - 2 * ρ)| < 1 := by
  have hpos : 0 < 1 - 2 * ρ := by linarith
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
  constructor <;> linarith

/-- `|(1+2ρ)/(1-2ρ)| < 1` for `ρ = -cos(γ² π / 4)`, `0 < γ < √2`. -/
theorem abs_skew_lt_one_of_gamma {γ : ℝ} (h0 : 0 < γ) (h1 : γ < √2) :
    |(1 + 2 * -cos (γ ^ 2 * π / 4)) / (1 - 2 * -cos (γ ^ 2 * π / 4))| < 1 :=
  abs_skew_lt_one (rho_mem_Ioo_of_gamma h0 h1).2

/-- Skewness bookkeeping, LDP: `c⁻ = -2ρ c⁺` with `c⁺ > 0` and `ρ < 1/2` gives
`(c⁺ - c⁻)/(c⁺ + c⁻) = (1 + 2ρ)/(1 - 2ρ)`. -/
theorem skew_ldp_of_ratio {ρ cp cm : ℝ} (hcp : 0 < cp) (hρ : ρ < 1 / 2)
    (h : cm = -ρ * 2 * cp) : (cp - cm) / (cp + cm) = (1 + 2 * ρ) / (1 - 2 * ρ) := by
  have h1 : 1 - 2 * ρ ≠ 0 := by linarith
  have h2 : cp + cm ≠ 0 := by
    have : cp + cm = cp * (1 - 2 * ρ) := by rw [h]; ring
    rw [this]; exact mul_ne_zero hcp.ne' h1
  rw [div_eq_div_iff h2 h1, h]; ring

/-- Skewness bookkeeping, SDP: `c⁺ = -2ρ c⁻` with `c⁻ > 0` and `ρ < 1/2` gives
`(c⁺ - c⁻)/(c⁺ + c⁻) = -(1 + 2ρ)/(1 - 2ρ)`. -/
theorem skew_sdp_of_ratio {ρ cp cm : ℝ} (hcm : 0 < cm) (hρ : ρ < 1 / 2)
    (h : cp = -ρ * 2 * cm) : (cp - cm) / (cp + cm) = -((1 + 2 * ρ) / (1 - 2 * ρ)) := by
  have h1 : 1 - 2 * ρ ≠ 0 := by linarith
  have h2 : cp + cm ≠ 0 := by
    have : cp + cm = cm * (1 - 2 * ρ) := by rw [h]; ring
    rw [this]; exact mul_ne_zero hcm.ne' h1
  rw [neg_div', div_eq_div_iff h2 h1, h]; ring

/-- LDP constants of (1.13): `c⁺ = c σ_L σ_R / (2ν)`, `c⁻ = -c ρ σ_L σ_R / ν` are positive
and `(c⁺ - c⁻)/(c⁺ + c⁻) = (1 + 2ρ)/(1 - 2ρ)`. -/
theorem skew_ldp {c σL σR ν ρ cp cm : ℝ} (hc : 0 < c) (hL : 0 < σL) (hR : 0 < σR) (hν : 0 < ν)
    (hρ : ρ < 0) (hcp : cp = c * σL * σR / (2 * ν)) (hcm : cm = -c * ρ * σL * σR / ν) :
    0 < cp ∧ 0 < cm ∧ cm = -ρ * 2 * cp ∧
      (cp - cm) / (cp + cm) = (1 + 2 * ρ) / (1 - 2 * ρ) := by
  have hcp0 : 0 < cp := by rw [hcp]; positivity
  have hcm0 : 0 < cm := by
    rw [hcm]
    have : 0 < -ρ := by linarith
    have h : 0 < c * (-ρ) * σL * σR / ν := by positivity
    convert h using 1; ring
  have hr : cm = -ρ * 2 * cp := by
    rw [hcm, hcp]; field_simp
  exact ⟨hcp0, hcm0, hr, skew_ldp_of_ratio hcp0 (by linarith) hr⟩

/-- SDP analogue: the same constants with the roles of `c⁺` and `c⁻` exchanged
(`c⁺ = -c ρ σ_L σ_R / ν`, `c⁻ = c σ_L σ_R / (2ν)`, so `c⁺ = -2ρ c⁻`) give
`(c⁺ - c⁻)/(c⁺ + c⁻) = -(1 + 2ρ)/(1 - 2ρ)`. -/
theorem skew_sdp {c σL σR ν ρ cp cm : ℝ} (hc : 0 < c) (hL : 0 < σL) (hR : 0 < σR) (hν : 0 < ν)
    (hρ : ρ < 0) (hcp : cp = -c * ρ * σL * σR / ν) (hcm : cm = c * σL * σR / (2 * ν)) :
    0 < cp ∧ 0 < cm ∧ cp = -ρ * 2 * cm ∧
      (cp - cm) / (cp + cm) = -((1 + 2 * ρ) / (1 - 2 * ρ)) := by
  obtain ⟨h1, h2, h3, _⟩ := skew_ldp hc hL hR hν hρ hcm hcp
  exact ⟨h2, h1, h3, skew_sdp_of_ratio h1 (by linarith) h3⟩

end BipolarUniversality.Params
