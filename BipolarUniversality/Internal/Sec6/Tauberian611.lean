module

public import Mathlib
public import DirectedDistances.Tauberian.TauberianPower
public import DirectedDistances.Tauberian.IntegratedTailTransfer
public import DirectedDistances.Tauberian.NormalizedBoundary
public import DirectedDistances.Tauberian.TailPowerTransfer
public import DirectedDistances.Tauberian.LaplaceFromBoundary
public import DirectedDistances.Tauberian.GeneratingFunctionLaw

/-!
# Lemma 6.11 (Tauberian above one), `ℕ`-valued Laplace form

Source: `paper.txt:L4200-L4215` (Lemma 6.11, [BGT87, Theorem 8.1.6]); AUTO-5 (applied to the `ℕ`-valued
variable `X(1) - X(0) + 1`), AUTO-17 (compiled DLQG1 Tauberian modules).

For a probability mass function `f` on `ℕ` with `∑ f n e^{-yn} = 1 - μ y + C y^{1+ν} + o(y^{1+ν})`
(`y ↓ 0`, `ν ∈ (0,1)`, `μ, C > 0`) we show `P(X > R) = C ν / Γ(1 - ν) R^{-ν-1} + o(R^{-ν-1})`
(`tail_isLittleO_of_laplace`).  Route: the identity `1 - Φ(y) = (1 - e^{-y}) T(y)` for the tail Laplace
transform `T` gives `T(y) → μ`, hence finite mean `μ`; the normalised tail law `g = tailSeq / μ` has real-axis
PGF defect `(C/μ) y^ν`, so its tail Laplace transform is `(C/μ) y^{ν-1}`; then DLQG1's Karamata theorem
(`tendsto_partial_sum_range_of_laplace_power_limit`), monotone density and integrated-tail transfer
(all compiled `DirectedDistances.Tauberian` modules) finish the proof.
-/

@[expose] public section

namespace BipolarUniversality.Sec6
open Filter Asymptotics
open scoped Topology
open DirectedDistances.Tauberian

variable {f : ℕ → ℝ}

/-- tail sequence -/
noncomputable def tailSeq (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑' j : ℕ, f (j + (k + 1))

/-- tail Laplace transform -/
noncomputable def tailLap (f : ℕ → ℝ) (y : ℝ) : ℝ := ∑' k : ℕ, tailSeq f k * Real.exp (-y) ^ k

theorem one_sub_pgf_eq (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {y : ℝ} (hy : 0 < y) :
    1 - ∑' n : ℕ, f n * Real.exp (-y) ^ n = (1 - Real.exp (-y)) * tailLap f y :=
  one_sub_tsum_weighted_pow_eq_tail hf hs (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))

theorem tendsto_tailLap (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {ν μ C : ℝ} (hν₀ : 0 < ν)
    (hb : (fun y : ℝ => (∑' n : ℕ, f n * Real.exp (-y) ^ n) - (1 - μ * y + C * y ^ (1 + ν)))
      =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (1 + ν)) :
    Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
  set Φ : ℝ → ℝ := fun y => ∑' n : ℕ, f n * Real.exp (-y) ^ n with hΦ
  have hq : Tendsto (fun y : ℝ => (Φ y - 1 + μ * y) / y ^ (1 + ν)) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have h := hb.tendsto_div_nhds_zero
    have h2 := h.add_const C
    simp only [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have : y ^ (1 + ν) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    field_simp
    ring
  have hpow : Tendsto (fun y : ℝ => y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 ν (Or.inr hν₀.le)).tendsto
    simp only [Real.zero_rpow hν₀.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun y : ℝ => (1 - Φ y) / y) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
    have h := (hpow.mul hq)
    have h3 := (tendsto_const_nhds (x := μ)).sub h
    simp only [zero_mul, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : (0:ℝ) < y := hy
    have e1 : y ^ (1 + ν) = y * y ^ ν := by rw [Real.rpow_add hy', Real.rpow_one]
    have : y ^ (1 + ν) ≠ 0 := (Real.rpow_pos_of_pos hy' _).ne'
    rw [e1] at this ⊢
    have hyn : y ^ ν ≠ 0 := (Real.rpow_pos_of_pos hy' _).ne'
    field_simp
    ring
  have h2 := h1.mul (tendsto_one_sub_exp_neg_div.inv₀ one_ne_zero)
  simp only [inv_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  have hy' : (0:ℝ) < y := hy
  have hr : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy'))
  have := one_sub_pgf_eq hf hs hy'
  simp only [hΦ]
  rw [this]
  field_simp


theorem tailSeq_nonneg (hf : ∀ n, 0 ≤ f n) (k : ℕ) : 0 ≤ tailSeq f k :=
  tsum_nonneg fun _ => hf _

theorem sum_range_tailSeq_le (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ}
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) (N : ℕ) :
    ∑ k ∈ Finset.range N, tailSeq f k ≤ μ := by
  have hlim : Tendsto (fun y : ℝ => ∑ k ∈ Finset.range N, tailSeq f k * Real.exp (-y) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ k ∈ Finset.range N, tailSeq f k)) := by
    have : Tendsto (fun y : ℝ => ∑ k ∈ Finset.range N, tailSeq f k * Real.exp (-y) ^ k)
        (𝓝 (0 : ℝ)) (𝓝 (∑ k ∈ Finset.range N, tailSeq f k * Real.exp (-0) ^ k)) := by
      apply Continuous.tendsto
      fun_prop
    simp only [neg_zero, Real.exp_zero, one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hT ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  have hy' : (0:ℝ) < y := hy
  have hsum := summable_tail_weighted_pow hf hs.summable (Real.exp_pos (-y)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy'))
  exact hsum.sum_le_tsum _ (fun k _ => mul_nonneg (tailSeq_nonneg hf k) (pow_nonneg (Real.exp_pos _).le _))


theorem summable_tailSeq (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ}
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) : Summable (tailSeq f) :=
  summable_of_sum_range_le (tailSeq_nonneg hf) (sum_range_tailSeq_le hf hs hT)

theorem tsum_tailSeq (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ}
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) : ∑' k, tailSeq f k = μ := by
  have hsum := summable_tailSeq hf hs hT
  have hlim : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 (∑' k, tailSeq f k)) := by
    unfold tailLap
    refine tendsto_tsum_of_dominated_convergence (bound := tailSeq f) hsum ?_ ?_
    · intro k
      have : Tendsto (fun y : ℝ => tailSeq f k * Real.exp (-y) ^ k) (𝓝 (0 : ℝ))
          (𝓝 (tailSeq f k * Real.exp (-0) ^ k)) := by
        apply Continuous.tendsto
        fun_prop
      simp only [neg_zero, Real.exp_zero, one_pow, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with y hy k
      have hy' : (0:ℝ) < y := hy
      have h1 : Real.exp (-y) ^ k ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tailSeq_nonneg hf k) (pow_nonneg (Real.exp_pos _).le _))]
      exact mul_le_of_le_one_right (tailSeq_nonneg hf k) h1
  exact tendsto_nhds_unique hlim hT

theorem summable_mul_of_tail (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ}
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) :
    Summable (fun n : ℕ => (n : ℝ) * f n) := by
  refine summable_of_sum_range_le (c := μ) (fun n => mul_nonneg (Nat.cast_nonneg n) (hf n)) ?_
  intro M
  have h1 : ∑ n ∈ Finset.range M, (n : ℝ) * f n = ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range n, f n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  have h2 : ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range n, f n =
      ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (k + 1) M, f n := by
    refine Finset.sum_comm' ?_
    intro n k
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have h3 : ∀ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (k + 1) M, f n ≤ tailSeq f k := by
    intro k _
    rw [Finset.sum_Ico_eq_sum_range]
    have hsum : Summable (fun j : ℕ => f (j + (k + 1))) :=
      (summable_nat_add_iff (k + 1)).2 hs.summable
    have := hsum.sum_le_tsum (Finset.range (M - (k + 1))) (fun j _ => hf _)
    simpa [tailSeq, add_comm] using this
  calc ∑ n ∈ Finset.range M, (n : ℝ) * f n ≤ ∑ k ∈ Finset.range M, tailSeq f k := by
        rw [h1, h2]; exact Finset.sum_le_sum h3
    _ ≤ μ := sum_range_tailSeq_le hf hs hT M

theorem tsum_mul_eq (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ}
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) :
    ∑' n : ℕ, (n : ℝ) * f n = μ := by
  have := hasSum_tails_eq_first_moment hf (summable_mul_of_tail hf hs hT)
  rw [← tsum_tailSeq hf hs hT]
  exact (this.tsum_eq).symm


theorem tailSeq_div_hasSum (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {μ : ℝ} (hμ : 0 < μ)
    (hT : Tendsto (tailLap f) (𝓝[>] (0 : ℝ)) (𝓝 μ)) :
    (∀ k, 0 ≤ tailSeq f k / μ) ∧ HasSum (fun k => tailSeq f k / μ) 1 := by
  have hm := summable_mul_of_tail hf hs hT
  have hmean := tsum_mul_eq hf hs hT
  have := normalized_tail_coefficients hf hm (by rw [hmean]; exact hμ)
  rw [hmean] at this
  exact this

theorem alg_identity (s x A P μ : ℝ) (hs : s ≠ 0) (hx : x ≠ 0) (hA : A ≠ 0) (hμ : μ ≠ 0) :
    s / x * ((1 - (1 - P) / A / μ) / A) =
      ((A - s) / (s * x) + ((P - 1 + μ * s) / (s * x)) / μ) * (s / A) ^ 2 := by
  field_simp
  ring

/-- Laplace transform of the tail sequence of the normalised tail law. -/
theorem tendsto_tail_laplace_normalized (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {ν μ C : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hμ : 0 < μ)
    (hb : (fun y : ℝ => (∑' n : ℕ, f n * Real.exp (-y) ^ n) - (1 - μ * y + C * y ^ (1 + ν)))
      =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (1 + ν)) :
    Tendsto (fun s : ℝ => s ^ (1 - ν) *
        (∑' k : ℕ, (∑' j : ℕ, (tailSeq f (j + (k + 1)) / μ)) * Real.exp (-s * (k : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (C / μ)) := by
  have hT := tendsto_tailLap hf hs hν₀ hb
  obtain ⟨hg0, hgs⟩ := tailSeq_div_hasSum hf hs hμ hT
  set Φ : ℝ → ℝ := fun y => ∑' n : ℕ, f n * Real.exp (-y) ^ n with hΦ
  have hq : Tendsto (fun y : ℝ => (Φ y - 1 + μ * y) / y ^ (1 + ν)) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have h := hb.tendsto_div_nhds_zero
    have h2 := h.add_const C
    simp only [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have : y ^ (1 + ν) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    field_simp
    ring
  have hm : Tendsto (fun s : ℝ => (1 - Real.exp (-s) - s) / s ^ (1 + ν)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ => y ^ (1 - ν)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 - ν) (Or.inr (by linarith))).tendsto
      simp only [Real.zero_rpow (by linarith : (1 - ν) ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlt : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < 1 := by
      have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      exact this
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_mem_nhdsWithin, hlt] with s hs0 hs1
    have hs0' : (0 : ℝ) < s := hs0
    have hb2 := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg, abs_of_pos hs0']; exact hs1.le)
    have hp : 0 < s ^ (1 + ν) := Real.rpow_pos_of_pos hs0' _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have e1 : s ^ (1 + ν) * s ^ (1 - ν) = s ^ (2 : ℝ) := by
      rw [← Real.rpow_add hs0']; ring_nf
    rw [mul_comm, e1]
    have : |1 - Real.exp (-s) - s| = |Real.exp (-s) - 1 - -s| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    calc _ ≤ (-s) ^ 2 := hb2
      _ = s ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  have hr : Tendsto (fun s : ℝ => s / (1 - Real.exp (-s))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have := tendsto_one_sub_exp_neg_div.inv₀ one_ne_zero
    simpa using this
  have hall := ((hm.add (hq.div_const μ)).mul (hr.pow 2))
  simp only [one_pow, mul_one, zero_add] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs0
  have hs0' : (0 : ℝ) < s := hs0
  have hA : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs0'))
  -- identities
  have hfid := one_sub_pgf_eq hf hs hs0'
  have hgid := one_sub_pgf_eq (f := fun k => tailSeq f k / μ) hg0 hgs hs0'
  have hG : ∑' n : ℕ, (tailSeq f n / μ) * Real.exp (-s) ^ n = tailLap f s / μ := by
    unfold tailLap
    rw [← tsum_div_const]
    congr 1; ext n; ring
  have hexp : ∀ k : ℕ, Real.exp (-s * (k : ℝ)) = Real.exp (-s) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; ring_nf
  have hLg : (∑' k : ℕ, (∑' j : ℕ, (tailSeq f (j + (k + 1)) / μ)) * Real.exp (-s * (k : ℝ))) =
      tailLap (fun k => tailSeq f k / μ) s := by
    unfold tailLap tailSeq
    congr 1; ext k; rw [hexp k]
  have hx : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs0' _).ne'
  have e1 : s ^ (1 + ν) = s * s ^ ν := by rw [Real.rpow_add hs0', Real.rpow_one]
  have e2 : s ^ (1 - ν) = s / s ^ ν := by
    rw [Real.rpow_sub hs0', Real.rpow_one]
  have hTl : tailLap f s = (1 - Φ s) / (1 - Real.exp (-s)) := by
    rw [hΦ]; simp only []; rw [hfid]; field_simp
  have hTg : tailLap (fun k => tailSeq f k / μ) s =
      (1 - tailLap f s / μ) / (1 - Real.exp (-s)) := by
    rw [← hG]; rw [hgid]; field_simp
  rw [hLg, hTg, hTl, e2, e1]
  exact (alg_identity s (s ^ ν) (1 - Real.exp (-s)) (Φ s) μ hs0'.ne' hx hA.ne' hμ.ne').symm


/-- **Lemma 6.11, `ℕ`-valued form (series version).** -/
theorem tendsto_tail_power_of_laplace (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {ν μ C : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hb : (fun y : ℝ => (∑' n : ℕ, f n * Real.exp (-y) ^ n) - (1 - μ * y + C * y ^ (1 + ν)))
      =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (1 + ν)) :
    Tendsto (fun N : ℕ => (∑' j : ℕ, f (j + N)) / (N : ℝ) ^ (-ν - 1)) atTop
      (𝓝 (ν * C / Real.Gamma (1 - ν))) := by
  have hT := tendsto_tailLap hf hs hν₀ hb
  obtain ⟨hg0, hgs⟩ := tailSeq_div_hasSum hf hs hμ hT
  have hm := summable_mul_of_tail hf hs hT
  have hmean := tsum_mul_eq hf hs hT
  have hlim := tendsto_tail_laplace_normalized hf hs hν₀ hν₁ hμ hb
  set g : ℕ → ℝ := fun k => tailSeq f k / μ with hg
  have hη : 0 < C / μ := div_pos hC hμ
  -- Karamata for the tails of `g`
  let a : ℕ → ℝ := fun N => ∑' j : ℕ, g (j + (N + 1))
  have ha₀ : ∀ N, 0 ≤ a N := fun N => real_tail_nonneg g hg0 (N + 1)
  have htail := real_tail_antitone g hgs.summable hg0
  have ha₁ : ∀ N, a N ≤ 1 := by
    intro N
    have hh := htail (Nat.zero_le (N + 1))
    simpa only [Nat.add_zero, hgs.tsum_eq] using hh
  have ha : Antitone a := fun N M hNM => htail (Nat.add_le_add_right hNM 1)
  have hτ : 0 < 1 - ν := sub_pos.mpr hν₁
  have hpartial := tendsto_partial_sum_range_of_laplace_power_limit a ha₀ ha₁ hτ hη hlim
  have hdensity := tendsto_density_of_antitone_partial_sum_power ha hpartial
  have hexp : 1 - ν - 1 = -ν := by ring
  rw [hexp] at hdensity
  have hconst : (1 - ν) * (C / μ / Real.Gamma (1 - ν + 1)) = C / μ / Real.Gamma (1 - ν) := by
    rw [Real.Gamma_add_one hτ.ne']
    have : Real.Gamma (1 - ν) ≠ 0 := (Real.Gamma_pos_of_pos hτ).ne'
    field_simp
  rw [hconst] at hdensity
  have hgT := tendsto_power_limit_of_succ (u := fun N => ∑' j : ℕ, g (j + N)) hdensity
  have hres := tendsto_tail_power_of_normalized_integrated_tail hf hs hm hmean hμ hν₀ hgT
  have hc : ν * μ * (C / μ / Real.Gamma (1 - ν)) = ν * C / Real.Gamma (1 - ν) := by
    field_simp
  rw [hc] at hres
  exact hres


/-- **Lemma 6.11** for a `ℕ`-valued random variable: Laplace expansion implies the real-cutoff tail. -/
theorem tail_isLittleO_of_laplace {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {ν μ C : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hb : (fun y : ℝ => (∑' n : ℕ, P.real (X ⁻¹' {n}) * Real.exp (-y) ^ n) -
        (1 - μ * y + C * y ^ (1 + ν))) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (1 + ν)) :
    (fun R : ℝ => P.real {ω | R < (X ω : ℝ)} - (ν * C / Real.Gamma (1 - ν)) * R ^ (-ν - 1))
      =o[atTop] fun R : ℝ => R ^ (-ν - 1) := by
  have hs : HasSum (fun n : ℕ => P.real (X ⁻¹' {n})) 1 := hasSum_probability_fiber hX
  have h := tendsto_tail_power_of_laplace (fun n => MeasureTheory.measureReal_nonneg) hs hν₀ hν₁ hμ hC hb
  exact probability_real_tail_isLittleO_of_fiber_tail hX h

end BipolarUniversality.Sec6
