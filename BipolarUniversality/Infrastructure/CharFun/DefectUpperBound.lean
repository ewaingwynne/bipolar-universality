module

public import BipolarUniversality.Infrastructure.CharFun.DefectFactorization

/-!
# The upper bound `‖ε(z)‖ ≤ C ‖z‖` of Lemma A.8 (equation (A.21))

For a law `q` on `ℤ` with `E e^{ξ₀ X⁻} < ∞` and `E X = 0`, `‖ε(z)‖ ≤ C ‖z‖` for `Im z > 0`,
`‖z‖ ≤ 1` and `Im z ≤ ξ₀/2`.  The proof is the paper's: `|1 - u^n| ≤ n |1 - u|` for `|u| ≤ 1`,
`|1 - u^{-m}| ≤ m R^m |1 - u⁻¹|`, and `|1 - e^{±iz}| ≤ 2 |z|`.
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- `‖1 - v^m‖ ≤ ‖1 - v‖ m ρ^m` for `‖v‖ ≤ ρ`, `ρ ≥ 1`. -/
theorem norm_one_sub_pow_le (v : ℂ) (m : ℕ) (ρ : ℝ) (hρ : 1 ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖1 - v ^ m‖ ≤ ‖1 - v‖ * (m * ρ ^ m) := by
  have h : 1 - v ^ m = (1 - v) * ∑ j ∈ Finset.range m, v ^ j := by
    rw [mul_comm]; exact (geom_sum_mul_neg v m).symm
  rw [h, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range m, ‖v ^ j‖ ≤ ∑ j ∈ Finset.range m, ρ ^ m := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_pow]
        calc ‖v‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hv j
          _ ≤ ρ ^ m := pow_le_pow_right₀ hρ (Finset.mem_range.1 hj).le
    _ = m * ρ ^ m := by simp

/-- `‖e^{iz} - 1‖ ≤ 2‖z‖` for `‖z‖ ≤ 1`. -/
theorem norm_exp_I_mul_sub_one_le (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖cexp (I * z) - 1‖ ≤ 2 * ‖z‖ := by
  have := Complex.norm_exp_sub_one_le (x := I * z) (by simpa using hz)
  simpa using this

/-- `‖e^{-iz} - 1‖ ≤ 2‖z‖` for `‖z‖ ≤ 1`. -/
theorem norm_exp_neg_I_mul_sub_one_le (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(cexp (I * z))⁻¹ - 1‖ ≤ 2 * ‖z‖ := by
  have := Complex.norm_exp_sub_one_le (x := -(I * z)) (by simpa using hz)
  rw [Complex.exp_neg] at this
  simpa using this

/-- Equation (A.21). -/
theorem norm_lawDefect_le (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1 → z.im ≤ ξ₀ / 2 → ‖lawDefect q z‖ ≤ C * ‖z‖ := by
  set S : ℝ := ∑' m : ℕ, q (-(m : ℤ)) * Real.exp (ξ₀ * m) with hS
  set μ : ℝ := ∑' n : ℕ, (n : ℝ) * q n with hμ
  refine ⟨2 * μ + 2 * (8 / ξ₀ ^ 2 * S) + 1, ?_, ?_⟩
  · have h1 : 0 ≤ μ := tsum_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (hq0 _))
    have h2 : 0 ≤ S := tsum_nonneg (fun m => mul_nonneg (hq0 _) (Real.exp_pos _).le)
    positivity
  intro z hz hz1 hzR
  set u : ℂ := cexp (I * z) with hu
  have hunorm : ‖u‖ = Real.exp (-z.im) := by
    rw [hu, Complex.norm_exp]; simp
  have hu1 : ‖u‖ ≤ 1 := by rw [hunorm]; exact Real.exp_le_one_iff.2 (by linarith)
  have huinv : ‖u⁻¹‖ ≤ growthRadius ξ₀ := by
    rw [norm_inv, hunorm, ← Real.exp_neg, neg_neg]
    unfold growthRadius
    exact Real.exp_le_exp.2 hzR
  have hfsum := hasSum_lawDefect_zpow q hq0 hq1 ξ₀ hexp z hz.le (by linarith)
  set f : ℤ → ℂ := fun k => (q k : ℂ) * (1 - u ^ k) with hf
  have hsplit := tsum_int_split_complex f hfsum.summable
  rw [hfsum.tsum_eq] at hsplit
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0, sub_zero] at hsplit
  have hR1 := one_le_growthRadius hξ
  have e1 : ‖1 - u‖ ≤ 2 * ‖z‖ := by
    rw [norm_sub_rev]; exact norm_exp_I_mul_sub_one_le z hz1
  have e2 : ‖1 - u⁻¹‖ ≤ 2 * ‖z‖ := by
    rw [norm_sub_rev]; exact norm_exp_neg_I_mul_sub_one_le z hz1
  -- positive part
  have hpos_s : HasSum (fun n : ℕ => 2 * ‖z‖ * ((n : ℝ) * q n)) (2 * ‖z‖ * μ) :=
    (summable_nat_pos q hmean).hasSum.mul_left _
  have hpos : ‖∑' n : ℕ, f (n : ℤ)‖ ≤ 2 * ‖z‖ * μ := by
    refine tsum_of_norm_bounded hpos_s (fun n => ?_)
    simp only [hf, zpow_natCast]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 _)]
    have := norm_one_sub_pow_le u n 1 le_rfl hu1
    simp only [one_pow, mul_one] at this
    calc q n * ‖1 - u ^ n‖ ≤ q n * (‖1 - u‖ * n) := mul_le_mul_of_nonneg_left this (hq0 _)
      _ ≤ q n * ((2 * ‖z‖) * n) := mul_le_mul_of_nonneg_left (by gcongr) (hq0 _)
      _ = _ := by ring
  have hneg_s : HasSum (fun m : ℕ => 2 * ‖z‖ * (8 / ξ₀ ^ 2 * (q (-(m : ℤ)) * Real.exp (ξ₀ * m))))
      (2 * ‖z‖ * (8 / ξ₀ ^ 2 * S)) :=
    ((summable_exp_neg q ξ₀ hexp).hasSum.mul_left (8 / ξ₀ ^ 2)).mul_left _
  have hneg : ‖∑' m : ℕ, f (-(m : ℤ))‖ ≤ 2 * ‖z‖ * (8 / ξ₀ ^ 2 * S) := by
    refine tsum_of_norm_bounded hneg_s (fun m => ?_)
    simp only [hf, zpow_neg, zpow_natCast, ← inv_pow]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 _)]
    have h1 := norm_one_sub_pow_le u⁻¹ m (growthRadius ξ₀) hR1 huinv
    have h2 := sq_growth_le ξ₀ hξ m
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hp
        nlinarith
    have hq := hq0 (-(m : ℤ))
    have hRm : 0 ≤ growthRadius ξ₀ ^ m := by positivity
    calc q (-(m : ℤ)) * ‖1 - u⁻¹ ^ m‖
        ≤ q (-(m : ℤ)) * (‖1 - u⁻¹‖ * (m * growthRadius ξ₀ ^ m)) := mul_le_mul_of_nonneg_left h1 hq
      _ ≤ q (-(m : ℤ)) * ((2 * ‖z‖) * ((m : ℝ) ^ 2 * growthRadius ξ₀ ^ m)) :=
          mul_le_mul_of_nonneg_left (by gcongr) hq
      _ ≤ q (-(m : ℤ)) * ((2 * ‖z‖) * (8 / ξ₀ ^ 2 * Real.exp (ξ₀ * m))) :=
          mul_le_mul_of_nonneg_left (by gcongr) hq
      _ = _ := by ring
  rw [hsplit]
  calc ‖∑' n : ℕ, f (n : ℤ) + ∑' m : ℕ, f (-(m : ℤ))‖
      ≤ ‖∑' n : ℕ, f (n : ℤ)‖ + ‖∑' m : ℕ, f (-(m : ℤ))‖ := norm_add_le _ _
    _ ≤ 2 * ‖z‖ * μ + 2 * ‖z‖ * (8 / ξ₀ ^ 2 * S) := add_le_add hpos hneg
    _ ≤ _ := by nlinarith [norm_nonneg z]


end BipolarUniversality.CharFun
