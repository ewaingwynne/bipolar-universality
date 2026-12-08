/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
import DirectedDistances.Tauberian.KaramataTauberian
import DirectedDistances.Tauberian.MonotoneDensity
import DirectedDistances.Tauberian.TailPowerTransfer
import DirectedDistances.Tauberian.TauberianPower
import DirectedDistances.Tauberian.TailAsymptotic
import DirectedDistances.Tauberian.TailGeneratingFunction
import DirectedDistances.Tauberian.LaplaceFromBoundary
import DirectedDistances.Tauberian.GeneratingFunctionLaw

/-!
# Lemma 5.9 (Tauberian theorem below one, Laplace form)

`paper.txt:L3361-3366`, PDF p. 53 (`[Fel71, Example (c), Page 447]`).  For a natural-valued random
variable `N` with `E e^{-yN} = 1 - c y^ν + o(y^ν)` as `y ↓ 0`, `ν ∈ (0,1)`, `c > 0`, we get
`P(N > R) = c / Γ(1 - ν) · R^{-ν} + o(R^{-ν})` as `R → ∞` (`tail_asymp_of_laplace`).

The proof reuses the DLQG1 Karamata machinery: the exact identity
`1 - E e^{-yN} = (1 - e^{-y}) ∑ₖ P(N > k) e^{-yk}` turns the Laplace expansion into a power limit for
the Laplace transform of the tails, Karamata's theorem gives the partial sums of the tails, and the
monotone density theorem gives the tails.
-/

public section

namespace BipolarUniversality.Sec5

open MeasureTheory Filter Asymptotics
open scoped Topology

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℕ}

/-- The real generating function of a natural-valued variable is its fibre series. -/
theorem integral_rpow_natCast_eq_tsum (hN : Measurable N) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∫ ω, r ^ N ω ∂μ) = ∑' k : ℕ, (μ (N ⁻¹' {k})).toReal * r ^ k := by
  have h := DirectedDistances.Tauberian.integral_pow_eq_tsum_probability_fiber (μ := μ) hN
    (z := (r : ℂ)) (by simpa [Complex.norm_real, abs_of_nonneg h0] using h1)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  rw [← h]
  exact (integral_complex_ofReal (f := fun ω => r ^ N ω)).symm.trans (by simp)

/-- The Laplace transform equals the fibre series at the exponentials. -/
theorem integral_exp_neg_natCast_eq_tsum (hN : Measurable N) {y : ℝ} (hy : 0 < y) :
    (∫ ω, Real.exp (-y * N ω) ∂μ) =
      ∑' k : ℕ, (μ (N ⁻¹' {k})).toReal * Real.exp (-y) ^ k := by
  have h0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have h1 : Real.exp (-y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  rw [← integral_rpow_natCast_eq_tsum hN h0 h1]
  congr 1
  funext ω
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **Lemma 5.9** (Tauberian theorem, Laplace form, natural-valued case). -/
theorem tail_asymp_of_laplace (hN : Measurable N) {ν c : ℝ} (_hν0 : 0 < ν) (hν1 : ν < 1)
    (hc : 0 < c)
    (hlap : (fun y : ℝ => (∫ ω, Real.exp (-y * N ω) ∂μ) - (1 - c * y ^ ν))
      =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ ν) :
    (fun R : ℝ => μ.real {ω | R < (N ω : ℝ)} - (c / Real.Gamma (1 - ν)) * R ^ (-ν))
      =o[atTop] fun R : ℝ => R ^ (-ν) := by
  set f : ℕ → ℝ := fun k => (μ (N ⁻¹' {k})).toReal with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => ENNReal.toReal_nonneg
  have hs : HasSum f 1 := DirectedDistances.Tauberian.hasSum_probability_fiber hN
  set a : ℕ → ℝ := fun k => ∑' j : ℕ, f (j + (k + 1)) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => DirectedDistances.Tauberian.real_tail_nonneg f hf0 (k + 1)
  have htail := DirectedDistances.Tauberian.real_tail_antitone f hs.summable hf0
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    have hh := htail (Nat.zero_le (k + 1))
    simpa only [Nat.add_zero, hs.tsum_eq] using hh
  have haanti : Antitone a := fun k m hkm => htail (Nat.add_le_add_right hkm 1)
  -- exact identity `1 - E e^{-yN} = (1 - e^{-y}) ∑ a_k e^{-yk}`
  have hid : ∀ y : ℝ, 0 < y → 1 - (∫ ω, Real.exp (-y * N ω) ∂μ) =
      (1 - Real.exp (-y)) * ∑' k : ℕ, a k * Real.exp (-y * (k : ℝ)) := by
    intro y hy
    have he : 0 < Real.exp (-y) := Real.exp_pos _
    have he1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
    rw [integral_exp_neg_natCast_eq_tsum hN hy]
    have hh := DirectedDistances.Tauberian.one_sub_tsum_weighted_pow_eq_tail hf0 hs he.le he1
    rw [show (∑' k : ℕ, a k * Real.exp (-y * (k : ℝ))) =
        ∑' k : ℕ, (∑' j : ℕ, f (j + (k + 1))) * Real.exp (-y) ^ k from ?_]
    · exact hh
    · apply tsum_congr
      intro k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
  -- the Laplace transform of the tails
  have hlim : Filter.Tendsto (fun s : ℝ => s ^ (1 - ν) *
      (∑' n : ℕ, a n * Real.exp (-s * (n : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h1 : Filter.Tendsto (fun y : ℝ => ((∫ ω, Real.exp (-y * N ω) ∂μ) - (1 - c * y ^ ν)) /
        y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := hlap.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun y : ℝ => c - ((∫ ω, Real.exp (-y * N ω) ∂μ) - (1 - c * y ^ ν)) /
        y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub h1
    have h3 : Filter.Tendsto (fun y : ℝ => y / (1 - Real.exp (-y))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := DirectedDistances.Tauberian.tendsto_one_sub_exp_neg_div.inv₀ (one_ne_zero)
      simpa [inv_div] using this
    have h4 := h2.mul h3
    simp only [mul_one] at h4
    apply h4.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    have hyν : 0 < y ^ ν := Real.rpow_pos_of_pos hy' ν
    have hr : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy'))
    have hI := hid y hy'
    have hrpow : y ^ (1 - ν) = y / y ^ ν := by
      rw [Real.rpow_sub hy', Real.rpow_one]
    rw [hrpow]
    set E := ∫ ω, Real.exp (-y * N ω) ∂μ
    set T := ∑' k : ℕ, a k * Real.exp (-y * (k : ℝ))
    have hT : T = (1 - E) / (1 - Real.exp (-y)) := by
      rw [hI]; field_simp
    rw [hT]
    field_simp
    ring
  have hτ : 0 < 1 - ν := sub_pos.mpr hν1
  have hpartial := DirectedDistances.Tauberian.tendsto_partial_sum_range_of_laplace_power_limit
    a ha0 ha1 hτ hc hlim
  have hdensity := DirectedDistances.Tauberian.tendsto_density_of_antitone_partial_sum_power
    haanti hpartial
  have hexp : 1 - ν - 1 = -ν := by ring
  rw [hexp] at hdensity
  have hΓ : Real.Gamma (1 - ν) ≠ 0 := (Real.Gamma_pos_of_pos hτ).ne'
  have hconst : (1 - ν) * (c / Real.Gamma (1 - ν + 1)) = c / Real.Gamma (1 - ν) := by
    rw [Real.Gamma_add_one hτ.ne']
    field_simp
  rw [hconst] at hdensity
  have hfib := DirectedDistances.Tauberian.tendsto_power_limit_of_succ
    (u := fun M : ℕ => ∑' j : ℕ, f (j + M)) (ρ := -ν) (C := c / Real.Gamma (1 - ν)) hdensity
  exact DirectedDistances.Tauberian.probability_real_tail_isLittleO_of_fiber_tail hN hfib

end

end BipolarUniversality.Sec5
