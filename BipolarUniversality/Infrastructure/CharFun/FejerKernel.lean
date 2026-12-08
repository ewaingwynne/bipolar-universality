module

public import Mathlib

/-!
# The kernels `K_n` of the proof of Lemma A.8

`fejerK n u = n/2 + ∑_{j=1}^{n-1} (n - j) u^j` (the paper's `K_n`).  We prove

* `fejerK_identity` : `-((1 - u)^2 / u) K_n(u) = 1 - u^n + (n/2)(u - u⁻¹)` (and the `u⁻¹` version
  `fejerK_identity_inv`), the two "direct computations" of the paper;
* `fejerK_re_nonneg` : `Re K_n(u) ≥ 0` for `‖u‖ ≤ 1` (equation (A.13)).  On the unit circle the
  identity gives `‖1 - u‖² Re K_n(u) = 1 - Re u^n ≥ 0` (equivalent to the paper's
  `2 Re K_n = |∑ u^r|²`), and the interior follows from the maximum modulus principle applied to
  `exp (-K_n)`, as suggested by the survey (no harmonic minimum principle needed);
* growth bounds `norm_fejerK_le_of_lt_one`, `norm_fejerK_le_of_ge_one` and `fejerK_one`
  (`K_n(1) = n²/2`).
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- `W_n(u) = ∑_{j<n} (n - j) u^j`. -/
noncomputable def fejerW (n : ℕ) (u : ℂ) : ℂ := ∑ j ∈ Finset.range n, ((n : ℂ) - j) * u ^ j

/-- `K_n(u) = n/2 + ∑_{j=1}^{n-1} (n - j) u^j`. -/
noncomputable def fejerK (n : ℕ) (u : ℂ) : ℂ := fejerW n u - n / 2

/-- Recursion `W_{n+1} = W_n + ∑_{j ≤ n} u^j`. -/
theorem fejerW_succ (n : ℕ) (u : ℂ) :
    fejerW (n + 1) u = fejerW n u + ∑ j ∈ Finset.range (n + 1), u ^ j := by
  unfold fejerW
  have h : ∀ j ∈ Finset.range n, (((n + 1 : ℕ) : ℂ) - j) * u ^ j = ((n : ℂ) - j) * u ^ j + u ^ j := by
    intro j _; push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j => u ^ j)]
  push_cast
  ring

/-- Closed form `(1 - u)² W_n(u) = n (1 - u) - u + u^{n+1}`. -/
theorem fejerW_closed (n : ℕ) (u : ℂ) :
    (1 - u) ^ 2 * fejerW n u = n * (1 - u) - u + u ^ (n + 1) := by
  induction n with
  | zero => simp [fejerW]
  | succ n ih =>
    rw [fejerW_succ, mul_add, ih]
    have hg : (1 - u) * ∑ j ∈ Finset.range (n + 1), u ^ j = 1 - u ^ (n + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg u (n + 1)
    have : (1 - u) ^ 2 * ∑ j ∈ Finset.range (n + 1), u ^ j = (1 - u) * (1 - u ^ (n + 1)) := by
      rw [sq, mul_assoc, hg]
    rw [this]
    push_cast
    ring

/-- `-((1 - u)²/u) K_n(u) = 1 - u^n + (n/2) (u - u⁻¹)`. -/
theorem fejerK_identity (n : ℕ) (u : ℂ) (hu : u ≠ 0) :
    -((1 - u) ^ 2 / u) * fejerK n u = 1 - u ^ n + (n / 2) * (u - u⁻¹) := by
  have h := fejerW_closed n u
  unfold fejerK
  field_simp
  linear_combination (-2 : ℂ) * h


/-- `-((1 - u)²/u) K_n(u⁻¹) = 1 - u^{-n} - (n/2) (u - u⁻¹)`. -/
theorem fejerK_identity_inv (n : ℕ) (u : ℂ) (hu : u ≠ 0) :
    -((1 - u) ^ 2 / u) * fejerK n u⁻¹ = 1 - (u⁻¹) ^ n - (n / 2) * (u - u⁻¹) := by
  have h := fejerK_identity n u⁻¹ (inv_ne_zero hu)
  have e : (1 - u⁻¹) ^ 2 / u⁻¹ = (1 - u) ^ 2 / u := by
    field_simp
    ring
  rw [e, inv_inv] at h
  rw [h]
  ring

/-- `W_n(1) = n (n + 1) / 2`. -/
theorem fejerW_one (n : ℕ) : fejerW n 1 = (n : ℂ) * (n + 1) / 2 := by
  induction n with
  | zero => simp [fejerW]
  | succ n ih =>
    rw [fejerW_succ, ih]
    simp
    ring

/-- `Re K_n ≥ 0` on the unit circle. -/
theorem fejerK_re_nonneg_circle (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) : 0 ≤ (fejerK n u).re := by
  by_cases h1 : u = 1
  · subst h1
    unfold fejerK
    rw [fejerW_one]
    have : ((n : ℂ) * (n + 1) / 2 - n / 2) = ((n ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    positivity
  · have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
    have hc : (starRingEnd ℂ) u = u⁻¹ := by
      rw [Complex.inv_def]
      have : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
      rw [this]; simp
    have hP : -((1 - u) ^ 2 / u) = (((‖1 - u‖ ^ 2 : ℝ)) : ℂ) := by
      have h2 : ((‖1 - u‖ ^ 2 : ℝ) : ℂ) = (1 - u) * (starRingEnd ℂ) (1 - u) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h2, map_sub, map_one, hc]
      field_simp
      ring
    have hne : ‖1 - u‖ ^ 2 ≠ 0 := by
      have : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      positivity
    have hid := fejerK_identity n u hu0
    rw [hP] at hid
    have hre := congrArg Complex.re hid
    rw [Complex.re_ofReal_mul] at hre
    have hr2 : (1 - u ^ n + (n / 2) * (u - u⁻¹)).re = 1 - (u ^ n).re := by
      rw [← hc]
      simp
    rw [hr2] at hre
    have hpos : 0 < ‖1 - u‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have : (u ^ n).re ≤ 1 := by
      calc (u ^ n).re ≤ ‖u ^ n‖ := Complex.re_le_norm _
        _ = 1 := by rw [norm_pow, hu]; simp
    by_contra hneg
    push Not at hneg
    nlinarith


/-- `K_n` is a polynomial. -/
theorem differentiable_fejerK (n : ℕ) : Differentiable ℂ (fejerK n) := by
  unfold fejerK fejerW
  fun_prop

/-- Equation (A.13): `Re K_n(u) ≥ 0` for `‖u‖ ≤ 1`. -/
theorem fejerK_re_nonneg (n : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1) : 0 ≤ (fejerK n u).re := by
  set f : ℂ → ℂ := fun u => cexp (-fejerK n u) with hf
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1) :=
    (Differentiable.diffContOnCl (by simpa [hf] using (differentiable_fejerK n).neg.cexp))
  have hb : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f z‖ ≤ 1 := by
    intro z hz
    rw [frontier_ball _ one_ne_zero] at hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have := fejerK_re_nonneg_circle n z hz1
    simp only [hf, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hmem : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simpa using hu
  have := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hb hmem
  simp only [hf, Complex.norm_exp, Complex.neg_re] at this
  have := Real.exp_le_one_iff.1 this
  linarith

/-- `K_n(1) = n²/2`. -/
theorem fejerK_one (n : ℕ) : fejerK n 1 = ((n ^ 2 / 2 : ℝ) : ℂ) := by
  unfold fejerK
  rw [fejerW_one]
  push_cast; ring

/-- Crude bound for `W_n`. -/
theorem norm_fejerW_le (n : ℕ) (u : ℂ) (ρ : ℝ) (hρ : ‖u‖ ≤ ρ) :
    ‖fejerW n u‖ ≤ n * ∑ j ∈ Finset.range n, ρ ^ j := by
  unfold fejerW
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [norm_mul, norm_pow]
  have hj' : j < n := Finset.mem_range.1 hj
  have h1 : ‖((n : ℂ) - j)‖ ≤ n := by
    have : ((n : ℂ) - j) = (((n : ℝ) - j : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      have : (j : ℝ) ≤ n := by exact_mod_cast hj'.le
      linarith)]
    linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hρ j) (by positivity) (by positivity)

/-- Bound on `K_n` inside the unit disc: only the first moment is needed. -/
theorem norm_fejerK_le_of_lt_one (n : ℕ) (u : ℂ) (ρ : ℝ) (hρ : ‖u‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖fejerK n u‖ ≤ n * (1 / 2 + 1 / (1 - ρ)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hρ
  have hgeom : ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 / (1 - ρ) := by
    have h := geom_sum_mul_neg ρ n
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ ρ ^ n := by positivity
    nlinarith
  have hW := norm_fejerW_le n u ρ hρ
  unfold fejerK
  calc ‖fejerW n u - n / 2‖ ≤ ‖fejerW n u‖ + ‖(n : ℂ) / 2‖ := norm_sub_le _ _
    _ ≤ n * (1 / (1 - ρ)) + n / 2 := by
        gcongr
        · exact hW.trans (by gcongr)
        · simp
    _ = _ := by ring

/-- Bound on `K_n` on a disc of radius `ρ ≥ 1`. -/
theorem norm_fejerK_le_of_ge_one (n : ℕ) (u : ℂ) (ρ : ℝ) (hρ : ‖u‖ ≤ ρ) (hρ1 : 1 ≤ ρ) :
    ‖fejerK n u‖ ≤ 2 * n ^ 2 * ρ ^ n := by
  have hW := norm_fejerW_le n u ρ hρ
  have hgeom : ∑ j ∈ Finset.range n, ρ ^ j ≤ n * ρ ^ n := by
    calc ∑ j ∈ Finset.range n, ρ ^ j ≤ ∑ j ∈ Finset.range n, ρ ^ n :=
          Finset.sum_le_sum (fun j hj => pow_le_pow_right₀ hρ1 (Finset.mem_range.1 hj).le)
      _ = n * ρ ^ n := by simp
  unfold fejerK
  have hn : (n : ℝ) / 2 ≤ n ^ 2 * ρ ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have h2 : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ1
      nlinarith
  calc ‖fejerW n u - n / 2‖ ≤ ‖fejerW n u‖ + ‖(n : ℂ) / 2‖ := norm_sub_le _ _
    _ ≤ n * (n * ρ ^ n) + n / 2 := by
        gcongr
        · exact hW.trans (by gcongr)
        · simp
    _ ≤ _ := by nlinarith


end BipolarUniversality.CharFun
