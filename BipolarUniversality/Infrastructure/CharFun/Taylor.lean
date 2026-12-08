module

public import Mathlib

/-!
# Abstract second-order Taylor expansion behind Lemmas 5.1 and 6.1

Let `ν` be a probability law on pairs `(L, R) ∈ ℤ × ℤ` supported on
`{(-i, j) : i, j ∈ ℤ≥0} ∪ {(1, -1)}` (the step set `ℐ` of the source paper, with `(L, R) ∼ ν`), with
finite `(2 + η)`-moments and `E L = E R = 0`.  Let `u, v` be complex-valued functions tending to
`0` along a filter `l`, with `‖1 - u‖ ≤ 1`, `‖1 - v‖ ≤ 1` (this is `|1 - ε̄| = |Ḡ| ≤ 1`, resp.
`|1 - δ| = |H| ≤ 1`, for characteristic functions), and such that
`E[(1 - u)^R (1 - v)^(-L)] = 1`  (equation (5.4), resp. (6.3)).  Then
`(E R² / 2) u² - E[L R] u v + (E L² / 2) v² = o((|u| + |v|)^(2+η))`  (equation (5.5), resp. (6.4)),
for every `η ∈ (0, 1)`.

The proof follows the paper: the Taylor expansion (5.6) with `(m, n) = (R, -L)`, the remainder
bounds for the atoms in `A = {(L, R) ≠ (1, -1)}` (here via the exact induction
`e_{m+1} = (1 - u) e_m - C(m,2) u³`, which uses only the contraction `‖1 - u‖ ≤ 1`), the
separate treatment of the atom `(1, -1)` (remainder of `(1 - u)⁻¹ (1 - v)⁻¹`), and dominated
convergence for the discrete measure `ν`.  The statement is abstract in `u, v`, so the LDP instance
(`u = ε̄`, `v = δ`) and the SDP instance (`u = ε`, `v = δ̄`) both follow by substitution.
-/

@[expose] public section

open Complex Filter Topology Asymptotics

namespace BipolarUniversality.CharFun


/-- The second-order Taylor polynomial of `(1 - u)^m (1 - v)^n` at `(0, 0)` (equation (5.6)). -/
noncomputable def taylor2 (m n : ℤ) (u v : ℂ) : ℂ :=
  1 - m * u - n * v + (m * (m - 1) / 2) * u ^ 2 + (m * n) * (u * v) + (n * (n - 1) / 2) * v ^ 2

/-- The remainder `r_{m,n}(u, v)` of (5.6). -/
noncomputable def taylorRem (m n : ℤ) (u v : ℂ) : ℂ := (1 - u) ^ m * (1 - v) ^ n - taylor2 m n u v

/-- one-variable second-order Taylor polynomial -/
noncomputable def tay1 (m : ℕ) (u : ℂ) : ℂ := 1 - m * u + (m * (m - 1) / 2) * u ^ 2

/-- One-variable remainder bound `|(1-u)^m - T₂| ≤ C(m,3) |u|³` for `‖1 - u‖ ≤ 1` (induction `e_{m+1} = (1-u) e_m - C(m,2) u³`). -/
theorem one_var_rem (m : ℕ) (u : ℂ) (hu : ‖1 - u‖ ≤ 1) :
    ‖(1 - u) ^ m - tay1 m u‖ ≤ ((m : ℝ) * (m - 1) * (m - 2) / 6) * ‖u‖ ^ 3 := by
  induction m with
  | zero => simp [tay1]
  | succ m ih =>
    have h : (1 - u) ^ (m + 1) - tay1 (m + 1) u
        = (1 - u) * ((1 - u) ^ m - tay1 m u) - ((m : ℂ) * (m - 1) / 2) * u ^ 3 := by
      simp only [tay1, pow_succ]; push_cast; ring
    rw [h]
    have hm : (0:ℝ) ≤ (m : ℝ) * (m - 1) / 2 := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp
      · have : (1:ℝ) ≤ m := by exact_mod_cast hp
        nlinarith
    calc ‖(1 - u) * ((1 - u) ^ m - tay1 m u) - ((m : ℂ) * (m - 1) / 2) * u ^ 3‖
        ≤ ‖(1 - u) * ((1 - u) ^ m - tay1 m u)‖ + ‖((m : ℂ) * (m - 1) / 2) * u ^ 3‖ := norm_sub_le _ _
      _ ≤ ‖(1 - u) ^ m - tay1 m u‖ + ((m : ℝ) * (m - 1) / 2) * ‖u‖ ^ 3 := by
          gcongr
          · rw [norm_mul]
            calc ‖1 - u‖ * ‖(1 - u) ^ m - tay1 m u‖ ≤ 1 * ‖(1 - u) ^ m - tay1 m u‖ := by gcongr
              _ = _ := one_mul _
          · rw [norm_mul, norm_pow]
            have : ‖((m : ℂ) * (m - 1) / 2)‖ = (m : ℝ) * (m - 1) / 2 := by
              have : ((m : ℂ) * (m - 1) / 2) = (((m : ℝ) * (m - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
              rw [this, Complex.norm_real, Real.norm_of_nonneg hm]
            rw [this]
      _ ≤ _ := by
          have := ih
          push_cast
          nlinarith [pow_nonneg (norm_nonneg u) 3]


/-- `‖m(m-1)/2‖ ≤ m²/2`. -/
theorem coeff_norm_le (m : ℕ) : ‖((m : ℂ) * (m - 1) / 2)‖ ≤ (m : ℝ) ^ 2 / 2 := by
  have hm : (0:ℝ) ≤ (m : ℝ) * (m - 1) / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp
    · have : (1:ℝ) ≤ m := by exact_mod_cast hp
      nlinarith
  have : ((m : ℂ) * (m - 1) / 2) = (((m : ℝ) * (m - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg hm]
  nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- Bound on the one-variable Taylor polynomial. -/
theorem tay1_norm_le (m : ℕ) (u : ℂ) :
    ‖tay1 m u‖ ≤ 1 + m * ‖u‖ + (m * ‖u‖) ^ 2 / 2 := by
  unfold tay1
  calc ‖1 - (m : ℂ) * u + ((m : ℂ) * (m - 1) / 2) * u ^ 2‖
      ≤ ‖1 - (m : ℂ) * u‖ + ‖((m : ℂ) * (m - 1) / 2) * u ^ 2‖ := norm_add_le _ _
    _ ≤ (1 + ‖(m : ℂ) * u‖) + (m:ℝ)^2/2 * ‖u‖ ^ 2 := by
        gcongr
        · calc ‖1 - (m : ℂ) * u‖ ≤ ‖(1:ℂ)‖ + ‖(m : ℂ) * u‖ := norm_sub_le _ _
            _ = _ := by simp
        · rw [norm_mul, norm_pow]; gcongr; exact coeff_norm_le m
    _ = _ := by rw [norm_mul]; simp; ring

/-- `m(m-1)(m-2) ≤ m³`. -/
theorem e_le (m : ℕ) : (m : ℝ) * (m - 1) * (m - 2) / 6 ≤ (m : ℝ) ^ 3 / 6 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m <;> norm_num
  · have : (2:ℝ) ≤ m := by exact_mod_cast h
    nlinarith [sq_nonneg (m:ℝ)]

/-- decomposition identity -/
theorem rem_decomp (m n : ℕ) (u v : ℂ) :
    taylorRem m n u v =
      (-(m : ℂ) * u) * ((n * (n - 1) / 2) * v ^ 2) + ((m * (m - 1) / 2) * u ^ 2) * (-(n : ℂ) * v)
      + ((m * (m - 1) / 2) * u ^ 2) * ((n * (n - 1) / 2) * v ^ 2)
      + tay1 m u * ((1 - v) ^ n - tay1 n v) + ((1 - u) ^ m - tay1 m u) * (1 - v) ^ n := by
  simp only [taylorRem, taylor2, tay1]
  push_cast
  rw [zpow_natCast, zpow_natCast]
  ring

/-- Cubic remainder bound for `(m, n) ∈ ℕ²` when `(m + n)(|u| + |v|) ≤ 1`. -/
theorem nat_rem_le_cube (m n : ℕ) (u v : ℂ) (hu : ‖1 - u‖ ≤ 1) (hv : ‖1 - v‖ ≤ 1)
    (hx : ((m : ℝ) + n) * (‖u‖ + ‖v‖) ≤ 1) :
    ‖taylorRem m n u v‖ ≤ (((m : ℝ) + n) * (‖u‖ + ‖v‖)) ^ 3 := by
  set X : ℝ := m * ‖u‖ with hX
  set Y : ℝ := n * ‖v‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hxXY : X + Y ≤ ((m : ℝ) + n) * (‖u‖ + ‖v‖) := by
    rw [hX, hY]; nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (norm_nonneg v),
      mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (norm_nonneg u)]
  have hXY1 : X + Y ≤ 1 := hxXY.trans hx
  have hY1 : Y ≤ 1 := by linarith
  have hX1 : X ≤ 1 := by linarith
  have he := one_var_rem m u hu
  have hf := one_var_rem n v hv
  have he' : ‖(1 - u) ^ m - tay1 m u‖ ≤ X ^ 3 / 6 := by
    refine he.trans ?_
    calc ((m : ℝ) * (m - 1) * (m - 2) / 6) * ‖u‖ ^ 3 ≤ ((m:ℝ) ^ 3 / 6) * ‖u‖ ^ 3 := by
          exact mul_le_mul_of_nonneg_right (e_le m) (by positivity)
      _ = X ^ 3 / 6 := by rw [hX]; ring
  have hf' : ‖(1 - v) ^ n - tay1 n v‖ ≤ Y ^ 3 / 6 := by
    refine hf.trans ?_
    calc ((n : ℝ) * (n - 1) * (n - 2) / 6) * ‖v‖ ^ 3 ≤ ((n:ℝ) ^ 3 / 6) * ‖v‖ ^ 3 := by
          exact mul_le_mul_of_nonneg_right (e_le n) (by positivity)
      _ = Y ^ 3 / 6 := by rw [hY]; ring
  have hT := tay1_norm_le m u
  have hPn : ‖(1 - v) ^ n‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
  have ha1 : ‖-(m : ℂ) * u‖ = X := by rw [norm_mul, norm_neg]; simp [hX]
  have ha2 : ‖((m : ℂ) * (m - 1) / 2) * u ^ 2‖ ≤ X ^ 2 / 2 := by
    rw [norm_mul, norm_pow]
    calc ‖((m : ℂ) * (m - 1) / 2)‖ * ‖u‖ ^ 2 ≤ ((m:ℝ)^2/2) * ‖u‖ ^ 2 := by
          gcongr; exact coeff_norm_le m
      _ = X ^ 2 / 2 := by rw [hX]; ring
  have hb1 : ‖-(n : ℂ) * v‖ = Y := by rw [norm_mul, norm_neg]; simp [hY]
  have hb2 : ‖((n : ℂ) * (n - 1) / 2) * v ^ 2‖ ≤ Y ^ 2 / 2 := by
    rw [norm_mul, norm_pow]
    calc ‖((n : ℂ) * (n - 1) / 2)‖ * ‖v‖ ^ 2 ≤ ((n:ℝ)^2/2) * ‖v‖ ^ 2 := by
          gcongr; exact coeff_norm_le n
      _ = Y ^ 2 / 2 := by rw [hY]; ring
  rw [rem_decomp]
  have h1 : ‖(-(m : ℂ) * u) * ((n * (n - 1) / 2) * v ^ 2)‖ ≤ X * (Y ^ 2 / 2) := by
    rw [norm_mul, ha1]; gcongr
  have h2 : ‖((m * (m - 1) / 2) * u ^ 2) * (-(n : ℂ) * v)‖ ≤ (X ^ 2 / 2) * Y := by
    rw [norm_mul, hb1]; gcongr
  have h3 : ‖((m * (m - 1) / 2) * u ^ 2) * ((n * (n - 1) / 2) * v ^ 2)‖ ≤ (X ^ 2 / 2) * (Y ^ 2 / 2) := by
    rw [norm_mul]; gcongr
  have h4 : ‖tay1 m u * ((1 - v) ^ n - tay1 n v)‖ ≤ (1 + X + X ^ 2 / 2) * (Y ^ 3 / 6) := by
    rw [norm_mul]
    gcongr
  have h5 : ‖((1 - u) ^ m - tay1 m u) * (1 - v) ^ n‖ ≤ X ^ 3 / 6 := by
    rw [norm_mul]
    calc _ ≤ X ^ 3 / 6 * 1 := by gcongr
      _ = _ := mul_one _
  have hsum := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h1 h2) h3) h4) h5
  refine hsum.trans ?_
  have : (X + Y) ^ 3 ≤ (((m : ℝ) + n) * (‖u‖ + ‖v‖)) ^ 3 := by gcongr
  refine le_trans ?_ this
  nlinarith [mul_nonneg hX0 hY0, mul_nonneg (mul_nonneg hX0 hY0) hY0, mul_nonneg (mul_nonneg hX0 hY0) hX0,
    pow_nonneg hX0 3, pow_nonneg hY0 3, mul_nonneg hX0 (sub_nonneg.2 hY1), mul_nonneg hY0 (sub_nonneg.2 hY1),
    mul_nonneg (mul_nonneg hX0 hX0) (sub_nonneg.2 hY1), mul_nonneg (mul_nonneg hY0 hY0) (sub_nonneg.2 hX1)]


/-- Bound on the second-order Taylor polynomial. -/
theorem taylor2_norm_le (m n : ℕ) (u v : ℂ) :
    ‖taylor2 m n u v‖ ≤ 3 + (m * ‖u‖ + n * ‖v‖) + (m * ‖u‖ + n * ‖v‖) ^ 2 := by
  have h : taylor2 m n u v = tay1 m u + tay1 n v - 1 + ((m : ℂ) * n) * (u * v) := by
    simp only [taylor2, tay1]; push_cast; ring
  rw [h]
  have h1 := tay1_norm_le m u
  have h2 := tay1_norm_le n v
  have h3 : ‖((m : ℂ) * n) * (u * v)‖ = (m * ‖u‖) * (n * ‖v‖) := by
    rw [norm_mul, norm_mul]; simp; ring
  calc ‖tay1 m u + tay1 n v - 1 + ((m : ℂ) * n) * (u * v)‖
      ≤ ‖tay1 m u‖ + ‖tay1 n v‖ + ‖(1:ℂ)‖ + ‖((m : ℂ) * n) * (u * v)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _ |>.trans le_rfl)
    _ ≤ _ := by
        rw [h3, norm_one]
        have hX : 0 ≤ (m:ℝ) * ‖u‖ := by positivity
        have hY : 0 ≤ (n:ℝ) * ‖v‖ := by positivity
        nlinarith

/-- `|r_{m,n}(u, v)| ≤ 6 ((m + n)(|u| + |v|))^{2+η}` for `(m, n) ∈ ℕ²`, `η ∈ [0,1]` and `‖1 - u‖, ‖1 - v‖ ≤ 1` (the bound `C (R-L)^{2+η} a^{2+η}` of the paper, with absolute `C`). -/
theorem nat_rem_le (m n : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (u v : ℂ) (hu : ‖1 - u‖ ≤ 1)
    (hv : ‖1 - v‖ ≤ 1) :
    ‖taylorRem m n u v‖ ≤ 6 * (((m : ℝ) + n) * (‖u‖ + ‖v‖)) ^ (2 + η) := by
  set x : ℝ := ((m : ℝ) + n) * (‖u‖ + ‖v‖) with hxdef
  have hx0 : 0 ≤ x := by positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · have h3 := nat_rem_le_cube m n u v hu hv hx1
    rw [← hxdef] at h3
    rcases hx0.eq_or_lt with h0 | hpos
    · have : (0:ℝ) ^ (2 + η) = 0 := Real.zero_rpow (by positivity)
      rw [← h0] at h3 ⊢
      rw [this]; simpa using h3
    · have : x ^ 3 ≤ x ^ (2 + η) := by
        have := Real.rpow_le_rpow_of_exponent_ge hpos hx1 (show 2 + η ≤ (3:ℝ) by linarith)
        simpa using this
      have := Real.rpow_nonneg hx0 (2 + η)
      nlinarith
  · have hP : ‖(1 - u) ^ m * (1 - v) ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc _ ≤ (1:ℝ) * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hu) (pow_le_one₀ (norm_nonneg _) hv)
            (by positivity) zero_le_one
        _ = 1 := one_mul _
    have hT := taylor2_norm_le m n u v
    have hXY : (m:ℝ) * ‖u‖ + n * ‖v‖ ≤ x := by
      rw [hxdef]; nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (norm_nonneg v),
        mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (norm_nonneg u)]
    have hXY0 : 0 ≤ (m:ℝ) * ‖u‖ + n * ‖v‖ := by positivity
    have hr : ‖taylorRem m n u v‖ ≤ 1 + (3 + x + x ^ 2) := by
      have : taylorRem m n u v = (1 - u) ^ m * (1 - v) ^ n - taylor2 m n u v := by
        simp only [taylorRem]; rw [zpow_natCast, zpow_natCast]
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have : (m * ‖u‖ + n * ‖v‖ + 0) ^ 2 ≤ x ^ 2 := by gcongr; simpa using hXY
      nlinarith
    have : x ^ 2 ≤ x ^ (2 + η) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1.le (show (2:ℝ) ≤ 2 + η by linarith)
      simpa using this
    nlinarith


/-- `‖(1 - u)⁻¹‖ ≤ 4/3` for `‖u‖ ≤ 1/4`. -/
theorem inv_one_sub_norm_le (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) : ‖(1 - u)⁻¹‖ ≤ 4 / 3 := by
  have h : 3 / 4 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    simp at this; linarith
  rw [norm_inv]
  calc (‖1 - u‖)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 4 / 3 := by norm_num

/-- Remainder bound for the atom `(m, n) = (-1, -1)`: `|r| ≤ 8 (|u| + |v|)³` for `|u|, |v| ≤ 1/4`. -/
theorem minus_one_rem_le (u v : ℂ) (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖taylorRem (-1) (-1) u v‖ ≤ 8 * (‖u‖ + ‖v‖) ^ 3 := by
  have hu1 : (1 - u) ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; simp at hu; linarith
  have hv1 : (1 - v) ≠ 0 := by
    intro h
    have : v = 1 := by linear_combination -h
    rw [this] at hv; simp at hv; linarith
  have h : taylorRem (-1) (-1) u v = u ^ 2 * v + u * v ^ 2 + u ^ 2 * v ^ 2
      + (1 + u + u ^ 2) * v ^ 3 * (1 - v)⁻¹ + u ^ 3 * (1 - u)⁻¹ * (1 - v)⁻¹ := by
    simp only [taylorRem, taylor2, zpow_neg, zpow_one]
    push_cast
    field_simp
    ring
  rw [h]
  have hwu := inv_one_sub_norm_le u hu
  have hwv := inv_one_sub_norm_le v hv
  have hS : ‖1 + u + u ^ 2‖ ≤ 3 / 2 := by
    calc ‖1 + u + u ^ 2‖ ≤ ‖(1:ℂ)‖ + ‖u‖ + ‖u ^ 2‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ 3 / 2 := by
          rw [norm_pow]; simp
          nlinarith [norm_nonneg u]
  set a := ‖u‖ with ha
  set b := ‖v‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have t1 : ‖u ^ 2 * v‖ = a ^ 2 * b := by rw [norm_mul, norm_pow]
  have t2 : ‖u * v ^ 2‖ = a * b ^ 2 := by rw [norm_mul, norm_pow]
  have t3 : ‖u ^ 2 * v ^ 2‖ = a ^ 2 * b ^ 2 := by rw [norm_mul, norm_pow, norm_pow]
  have t4 : ‖(1 + u + u ^ 2) * v ^ 3 * (1 - v)⁻¹‖ ≤ (3 / 2) * b ^ 3 * (4 / 3) := by
    rw [norm_mul, norm_mul, norm_pow]
    gcongr
  have t5 : ‖u ^ 3 * (1 - u)⁻¹ * (1 - v)⁻¹‖ ≤ a ^ 3 * (4 / 3) * (4 / 3) := by
    rw [norm_mul, norm_mul, norm_pow]
    gcongr
  have := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (le_of_eq t1) (le_of_eq t2) : ‖u ^ 2 * v + u * v ^ 2‖ ≤ _ + _) (le_of_eq t3)) t4) t5
  refine this.trans ?_
  have hb4 : b ≤ 1 / 4 := hv
  have ha4 : a ≤ 1 / 4 := hu
  nlinarith [mul_nonneg ha0 hb0, mul_nonneg (mul_nonneg ha0 hb0) ha0, mul_nonneg (mul_nonneg ha0 hb0) hb0,
    pow_nonneg ha0 3, pow_nonneg hb0 3, mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.2 hb4),
    mul_nonneg (mul_nonneg hb0 hb0) (sub_nonneg.2 ha4)]


/-- `(s + t)^p ≤ 8 (s^p + t^p)` for `p ∈ [2, 3]`. -/
theorem add_rpow_le_eight (s t p : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    (s + t) ^ p ≤ 8 * (s ^ p + t ^ p) := by
  have h2 : (2:ℝ) ^ p ≤ 8 := by
    calc (2:ℝ) ^ p ≤ (2:ℝ) ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3
      _ = 8 := by norm_num
  have hsp := Real.rpow_nonneg hs p
  have htp := Real.rpow_nonneg ht p
  rcases le_total s t with h | h
  · calc (s + t) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht
      _ ≤ 8 * (s ^ p + t ^ p) := by nlinarith
  · calc (s + t) ^ p ≤ (2 * s) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 2 ^ p * s ^ p := Real.mul_rpow (by norm_num) hs
      _ ≤ 8 * (s ^ p + t ^ p) := by nlinarith

/-- Uniform remainder bound for every atom of the step set, with the constant `48 (|L|^{2+η} + |R|^{2+η}) + 8`. -/
theorem atom_bound_global (pt : ℤ × ℤ) (hpt : (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1)) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (u v : ℂ) (hu : ‖1 - u‖ ≤ 1) (hv : ‖1 - v‖ ≤ 1)
    (hu4 : ‖u‖ ≤ 1 / 4) (hv4 : ‖v‖ ≤ 1 / 4) :
    ‖taylorRem pt.2 (-pt.1) u v‖ ≤
      (48 * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) + 8) * (‖u‖ + ‖v‖) ^ (2 + η) := by
  have ha0 : 0 ≤ ‖u‖ + ‖v‖ := by positivity
  have hap := Real.rpow_nonneg ha0 (2 + η)
  rcases hpt with ⟨h2, h1⟩ | rfl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -pt.1 by omega)
    have hb := nat_rem_le m n η hη0 hη1 u v hu hv
    have h1' : |(pt.1 : ℝ)| = n := by
      have : pt.1 = -(n:ℤ) := by omega
      rw [this]; simp
    have h2' : |(pt.2 : ℝ)| = m := by rw [hm]; simp
    rw [h1', h2', hm, hn]
    have hmn := add_rpow_le_eight (m:ℝ) (n:ℝ) (2 + η) (by positivity) (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow (by positivity) ha0] at hb
    have : (6:ℝ) * (((m:ℝ) + n) ^ (2 + η) * (‖u‖ + ‖v‖) ^ (2 + η)) ≤
        (48 * ((n:ℝ) ^ (2 + η) + (m:ℝ) ^ (2 + η)) + 8) * (‖u‖ + ‖v‖) ^ (2 + η) := by
      have h3 : (6:ℝ) * ((m:ℝ) + n) ^ (2 + η) ≤ 48 * ((n:ℝ) ^ (2 + η) + (m:ℝ) ^ (2 + η)) + 8 := by
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (2 + η),
          Real.rpow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (2 + η)]
      calc (6:ℝ) * (((m:ℝ) + n) ^ (2 + η) * (‖u‖ + ‖v‖) ^ (2 + η))
          = (6 * ((m:ℝ) + n) ^ (2 + η)) * (‖u‖ + ‖v‖) ^ (2 + η) := by ring
        _ ≤ _ := by gcongr
    exact hb.trans this
  · have hb := minus_one_rem_le u v hu4 hv4
    have ha1 : ‖u‖ + ‖v‖ ≤ 1 := by linarith
    have h3 : (‖u‖ + ‖v‖) ^ 3 ≤ (‖u‖ + ‖v‖) ^ (2 + η) := by
      rcases ha0.eq_or_lt with h0 | hpos
      · rw [← h0]; simp [Real.zero_rpow (show (2 + η) ≠ 0 by positivity)]
      · have := Real.rpow_le_rpow_of_exponent_ge hpos ha1 (show 2 + η ≤ (3:ℝ) by linarith)
        simpa using this
    have : (8:ℝ) ≤ 48 * (|((1:ℤ) : ℝ)| ^ (2 + η) + |((-1:ℤ) : ℝ)| ^ (2 + η)) + 8 := by
      have := Real.rpow_nonneg (abs_nonneg (((1:ℤ) : ℝ))) (2 + η)
      have := Real.rpow_nonneg (abs_nonneg (((-1:ℤ) : ℝ))) (2 + η)
      linarith
    simp only at hb ⊢
    nlinarith

/-- Cubic remainder bound for a fixed atom, for small `|u| + |v|`. -/
theorem atom_bound_cubic (pt : ℤ × ℤ) (hpt : (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1)) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ u v : ℂ, ‖1 - u‖ ≤ 1 → ‖1 - v‖ ≤ 1 → ‖u‖ + ‖v‖ ≤ δ →
      ‖taylorRem pt.2 (-pt.1) u v‖ ≤ K * (‖u‖ + ‖v‖) ^ 3 := by
  rcases hpt with ⟨h2, h1⟩ | rfl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -pt.1 by omega)
    refine ⟨((m:ℝ) + n) ^ 3, 1 / ((m:ℝ) + n + 1), by positivity, by positivity, ?_⟩
    intro u v hu hv hd
    rw [hm, hn]
    have hx : ((m : ℝ) + n) * (‖u‖ + ‖v‖) ≤ 1 := by
      have hpos : (0:ℝ) < (m:ℝ) + n + 1 := by positivity
      have := (le_div_iff₀ hpos).1 hd
      nlinarith
    have := nat_rem_le_cube m n u v hu hv hx
    rw [mul_pow] at this
    exact this
  · refine ⟨8, 1 / 8, by norm_num, by norm_num, ?_⟩
    intro u v _ _ hd
    exact minus_one_rem_le u v (by linarith [norm_nonneg v]) (by linarith [norm_nonneg u])


/-- `y² ≤ 1 + |y|^{2+η}`. -/
theorem sq_le_one_add_rpow (y η : ℝ) (hη : 0 ≤ η) : y ^ 2 ≤ 1 + |y| ^ (2 + η) := by
  have h0 := Real.rpow_nonneg (abs_nonneg y) (2 + η)
  rcases le_or_gt |y| 1 with h | h
  · have : y ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith
  · have : |y| ^ (2:ℝ) ≤ |y| ^ (2 + η) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
    have h2 : |y| ^ (2:ℝ) = y ^ 2 := by rw [Real.rpow_two, sq_abs]
    linarith

/-- `|y| ≤ 1 + |y|^{2+η}`. -/
theorem abs_le_one_add_rpow (y η : ℝ) (hη : 0 ≤ η) : |y| ≤ 1 + |y| ^ (2 + η) := by
  have h0 := Real.rpow_nonneg (abs_nonneg y) (2 + η)
  rcases le_or_gt |y| 1 with h | h
  · linarith
  · have : |y| ^ (1:ℝ) ≤ |y| ^ (2 + η) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
    rw [Real.rpow_one] at this
    linarith

/-- The `(2+η)`-moment hypothesis implies summability of the first and second moments. -/
theorem summable_moments (ν : ℤ × ℤ → ℝ) (hν0 : ∀ pt, 0 ≤ ν pt) (hν : Summable ν) (η : ℝ)
    (hη : 0 ≤ η)
    (hmom : Summable fun pt : ℤ × ℤ => ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η))) :
    Summable (fun pt : ℤ × ℤ => ν pt * (pt.1 : ℝ) ^ 2) ∧ Summable (fun pt : ℤ × ℤ => ν pt * (pt.2 : ℝ) ^ 2) ∧
    Summable (fun pt : ℤ × ℤ => ν pt * ((pt.1 : ℝ) * pt.2)) ∧ Summable (fun pt : ℤ × ℤ => ν pt * (pt.1 : ℝ)) ∧
    Summable (fun pt : ℤ × ℤ => ν pt * (pt.2 : ℝ)) := by
  have hbd : Summable fun pt : ℤ × ℤ => ν pt * 1 + ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) :=
    (hν.mul_right 1).add hmom
  have key : ∀ y : ℝ, y ^ 2 ≤ 1 + |y| ^ (2 + η) := fun y => sq_le_one_add_rpow y η hη
  have hp : ∀ y : ℝ, 0 ≤ |y| ^ (2 + η) := fun y => Real.rpow_nonneg (abs_nonneg y) _
  have bdsq : ∀ pt : ℤ × ℤ, ν pt * ((pt.1 : ℝ)) ^ 2 ≤ ν pt * 1 + ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) := by
    intro pt
    have := key (pt.1 : ℝ); have := hp (pt.2 : ℝ)
    nlinarith [hν0 pt]
  have bdsq2 : ∀ pt : ℤ × ℤ, ν pt * ((pt.2 : ℝ)) ^ 2 ≤ ν pt * 1 + ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) := by
    intro pt
    have := key (pt.2 : ℝ); have := hp (pt.1 : ℝ)
    nlinarith [hν0 pt]
  have nn : ∀ pt : ℤ × ℤ, 0 ≤ ν pt := hν0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun pt => mul_nonneg (nn pt) (sq_nonneg _)) bdsq hbd
  · refine Summable.of_nonneg_of_le (fun pt => mul_nonneg (nn pt) (sq_nonneg _)) bdsq2 hbd
  · refine Summable.of_norm_bounded hbd (fun pt => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nn pt)]
    have h1 := bdsq pt; have h2 := bdsq2 pt
    have : |(pt.1 : ℝ) * pt.2| ≤ ((pt.1 : ℝ) ^ 2 + (pt.2 : ℝ) ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((pt.1 : ℝ) + pt.2), sq_nonneg ((pt.1 : ℝ) - pt.2)]
    have h3 := key (pt.1 : ℝ); have h4 := key (pt.2 : ℝ); have := hp (pt.1 : ℝ); have := hp (pt.2 : ℝ)
    nlinarith [nn pt, mul_le_mul_of_nonneg_left this (nn pt)]
  · refine Summable.of_norm_bounded hbd (fun pt => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nn pt)]
    have h3 := abs_le_one_add_rpow (pt.1 : ℝ) η hη; have := hp (pt.1 : ℝ); have := hp (pt.2 : ℝ)
    have : |(pt.1 : ℝ)| ≤ 1 + (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) := by linarith
    nlinarith [nn pt, mul_le_mul_of_nonneg_left this (nn pt)]
  · refine Summable.of_norm_bounded hbd (fun pt => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nn pt)]
    have h3 := abs_le_one_add_rpow (pt.2 : ℝ) η hη; have := hp (pt.1 : ℝ); have := hp (pt.2 : ℝ)
    have : |(pt.2 : ℝ)| ≤ 1 + (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)) := by linarith
    nlinarith [nn pt, mul_le_mul_of_nonneg_left this (nn pt)]


/-- Abstract form of Lemmas 5.1 and 6.1 (equations (5.5), (6.4)).  Let `ν` be a probability mass
function on `ℤ × ℤ` (the law of `(L, R)`) supported on `{(L, R) : R ≥ 0, L ≤ 0} ∪ {(1, -1)}`, with finite
`(2+η)`-moments (`0 < η < 1`) and `E L = E R = 0`.  If `u, v` tend to `0` along `l`,
`‖1 - u‖, ‖1 - v‖ ≤ 1` eventually, and `E[(1 - u)^R (1 - v)^{-L}] = 1` eventually, then
`(E R² / 2) u² - E[L R] u v + (E L² / 2) v² = o((|u| + |v|)^{2+η})`. -/
theorem taylor_expansion_abstract {α : Type*} {l : Filter α} (ν : ℤ × ℤ → ℝ)
    (hν0 : ∀ pt, 0 ≤ ν pt) (hν1 : HasSum ν 1)
    (hsupp : ∀ pt, ν pt ≠ 0 → (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1))
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hmom : Summable fun pt : ℤ × ℤ => ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)))
    (hL : ∑' pt, ν pt * (pt.1 : ℝ) = 0) (hR : ∑' pt, ν pt * (pt.2 : ℝ) = 0)
    (u v : α → ℂ) (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (hcu : ∀ᶠ x in l, ‖1 - u x‖ ≤ 1) (hcv : ∀ᶠ x in l, ‖1 - v x‖ ≤ 1)
    (heq : ∀ᶠ x in l, ∑' pt : ℤ × ℤ, (ν pt : ℂ) * ((1 - u x) ^ pt.2 * (1 - v x) ^ (-pt.1)) = 1) :
    (fun x => (((∑' pt, ν pt * (pt.2 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * u x ^ 2
        - ((∑' pt, ν pt * ((pt.1 : ℝ) * pt.2) : ℝ) : ℂ) * (u x * v x)
        + (((∑' pt, ν pt * (pt.1 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * v x ^ 2)
      =o[l] fun x => (‖u x‖ + ‖v x‖) ^ (2 + η) := by
  have hν : Summable ν := hν1.summable
  obtain ⟨sLL, sRR, sLR, sL, sR⟩ := summable_moments ν hν0 hν η hη0.le hmom
  set p : ℝ := 2 + η with hp
  have hp2 : 2 ≤ p := by linarith
  have hp3 : p ≤ 3 := by linarith
  set a : α → ℝ := fun x => ‖u x‖ + ‖v x‖ with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => by positivity
  have ha_t : Tendsto a l (𝓝 0) := by
    have := hu.norm.add hv.norm; simpa using this
  set Bc : ℤ × ℤ → ℝ := fun pt => 48 * (|(pt.1 : ℝ)| ^ p + |(pt.2 : ℝ)| ^ p) + 8 with hBc
  have hBc0 : ∀ pt, 0 ≤ Bc pt := fun pt => by
    have := Real.rpow_nonneg (abs_nonneg (pt.1 : ℝ)) p
    have := Real.rpow_nonneg (abs_nonneg (pt.2 : ℝ)) p
    simp only [hBc]; positivity
  set B : ℤ × ℤ → ℝ := fun pt => ν pt * Bc pt with hB
  have hBsum : Summable B := by
    have : Summable fun pt : ℤ × ℤ => 48 * (ν pt * (|(pt.1 : ℝ)| ^ p + |(pt.2 : ℝ)| ^ p)) + 8 * ν pt :=
      (hmom.mul_left 48).add (hν.mul_left 8)
    refine this.congr (fun pt => ?_)
    simp only [hB, hBc]; ring
  set rem : α → ℤ × ℤ → ℂ := fun x pt => taylorRem pt.2 (-pt.1) (u x) (v x) with hrem
  have hsmall : ∀ᶠ x in l, ‖u x‖ ≤ 1 / 4 ∧ ‖v x‖ ≤ 1 / 4 := by
    have h1 : ∀ᶠ x in l, ‖u x‖ < 1 / 4 := by
      have := hu.norm; simp at this
      exact (this.eventually (gt_mem_nhds (by norm_num)))
    have h2 : ∀ᶠ x in l, ‖v x‖ < 1 / 4 := by
      have := hv.norm; simp at this
      exact (this.eventually (gt_mem_nhds (by norm_num)))
    filter_upwards [h1, h2] with x h1 h2 using ⟨h1.le, h2.le⟩
  have hdom : ∀ᶠ x in l, ∀ pt, ‖(ν pt : ℂ) * rem x pt‖ ≤ B pt * (a x) ^ p := by
    filter_upwards [hcu, hcv, hsmall] with x hcu hcv ⟨h4u, h4v⟩ pt
    by_cases h0 : ν pt = 0
    · simp [h0, hB]
    · have := atom_bound_global pt (hsupp pt h0) η hη0.le hη1.le (u x) (v x) hcu hcv h4u h4v
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν0 pt)]
      have : ‖rem x pt‖ ≤ Bc pt * (a x) ^ p := this
      calc ν pt * ‖rem x pt‖ ≤ ν pt * (Bc pt * (a x) ^ p) := mul_le_mul_of_nonneg_left this (hν0 pt)
        _ = B pt * (a x) ^ p := by simp only [hB]; ring
  set f : α → ℤ × ℤ → ℂ := fun x pt => (ν pt : ℂ) * rem x pt / (((a x) ^ p : ℝ) : ℂ) with hf
  have hbound : ∀ᶠ x in l, ∀ pt, ‖f x pt‖ ≤ B pt := by
    filter_upwards [hdom] with x hx pt
    have hxp := hx pt
    have hB0 : 0 ≤ B pt := mul_nonneg (hν0 pt) (hBc0 pt)
    rcases (Real.rpow_nonneg (ha0 x) p).eq_or_lt with h0 | hpos
    · simp only [hf]; rw [← h0]; simpa using hB0
    · simp only [hf]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
      exact hxp
  have hlim : ∀ pt, Tendsto (fun x => f x pt) l (𝓝 0) := by
    intro pt
    by_cases h0 : ν pt = 0
    · have : (fun x => f x pt) = fun _ => 0 := by funext x; simp [hf, h0]
      rw [this]; exact tendsto_const_nhds
    · obtain ⟨K, δ, hK0, hδ, hK⟩ := atom_bound_cubic pt (hsupp pt h0)
      have hev : ∀ᶠ x in l, ‖f x pt‖ ≤ ν pt * K * (a x) ^ (1 - η) := by
        have hδe : ∀ᶠ x in l, a x ≤ δ := by
          have := ha_t.eventually (ge_mem_nhds hδ)
          exact this
        filter_upwards [hcu, hcv, hδe] with x hcu hcv hd
        have hrb := hK (u x) (v x) hcu hcv hd
        have hrb' : ‖rem x pt‖ ≤ K * (a x) ^ 3 := hrb
        simp only [hf]
        rcases (ha0 x).eq_or_lt with h0' | hpos
        · rw [← h0']
          have z1 : (0:ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
          have z2 : (0:ℝ) ^ (1 - η) = 0 := Real.zero_rpow (by linarith)
          simp [z1, z2]
        · have hap : 0 < (a x) ^ p := Real.rpow_pos_of_pos hpos p
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hν0 pt),
            Real.norm_of_nonneg hap.le, div_le_iff₀ hap]
          have : (a x) ^ (1 - η) * (a x) ^ p = (a x) ^ 3 := by
            rw [← Real.rpow_add hpos]
            have : (1 - η) + p = (3:ℝ) := by rw [hp]; ring
            rw [this]; norm_num
          calc ν pt * ‖rem x pt‖ ≤ ν pt * (K * (a x) ^ 3) := mul_le_mul_of_nonneg_left hrb' (hν0 pt)
            _ = ν pt * K * (a x) ^ (1 - η) * (a x) ^ p := by rw [← this]; ring
      refine squeeze_zero_norm' hev ?_
      have : Tendsto (fun x => (a x) ^ (1 - η)) l (𝓝 0) := by
        have h : Tendsto (fun x => (a x) ^ (1 - η)) l (𝓝 ((0:ℝ) ^ (1 - η))) :=
          ((Real.continuous_rpow_const (show 0 ≤ 1 - η by linarith)).tendsto 0).comp ha_t
        rwa [Real.zero_rpow (show (1 - η) ≠ 0 by linarith)] at h
      simpa using this.const_mul (ν pt * K)
  have hDC := tendsto_tsum_of_dominated_convergence hBsum hlim hbound
  simp only [tsum_zero] at hDC
  -- algebraic identity from the equation
  have hid : ∀ᶠ x in l, (((∑' pt, ν pt * (pt.2 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * u x ^ 2
        - ((∑' pt, ν pt * ((pt.1 : ℝ) * pt.2) : ℝ) : ℂ) * (u x * v x)
        + (((∑' pt, ν pt * (pt.1 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * v x ^ 2 = -∑' pt, (ν pt : ℂ) * rem x pt := by
    filter_upwards [heq, hdom] with x hx hd
    have hsumrem : Summable fun pt => (ν pt : ℂ) * rem x pt :=
      Summable.of_norm_bounded (hBsum.mul_right ((a x) ^ p)) hd
    have hH1 : HasSum (fun pt : ℤ × ℤ => (ν pt : ℂ)) 1 := by
      simpa using Complex.hasSum_ofReal.2 hν1
    have c : ∀ g : ℤ × ℤ → ℝ, Summable g → ∀ c : ℂ,
        HasSum (fun pt => ((g pt : ℝ) : ℂ) * c) (((∑' pt, g pt : ℝ) : ℂ) * c) := fun g hg c =>
      (Complex.hasSum_ofReal.2 hg.hasSum).mul_right c
    have hRu := c _ sR (u x)
    have hLv := c _ sL (v x)
    have hRR := c (fun pt => ν pt * (pt.2 : ℝ) ^ 2 / 2) (by simpa [div_eq_mul_inv] using sRR.mul_right (2:ℝ)⁻¹) (u x ^ 2)
    have hRh := c (fun pt => ν pt * (pt.2 : ℝ) / 2) (by simpa [div_eq_mul_inv] using sR.mul_right (2:ℝ)⁻¹) (u x ^ 2)
    have hLR := c _ sLR (u x * v x)
    have hLL := c (fun pt => ν pt * (pt.1 : ℝ) ^ 2 / 2) (by simpa [div_eq_mul_inv] using sLL.mul_right (2:ℝ)⁻¹) (v x ^ 2)
    have hLh := c (fun pt => ν pt * (pt.1 : ℝ) / 2) (by simpa [div_eq_mul_inv] using sL.mul_right (2:ℝ)⁻¹) (v x ^ 2)
    have hsum := (((((hH1.sub hRu).add hLv).add hRR).sub hRh).sub hLR).add hLL |>.add hLh
    have hT : HasSum (fun pt : ℤ × ℤ => (ν pt : ℂ) * taylor2 pt.2 (-pt.1) (u x) (v x))
        (1 + (((∑' pt, ν pt * (pt.2 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * u x ^ 2
          - ((∑' pt, ν pt * ((pt.1 : ℝ) * pt.2) : ℝ) : ℂ) * (u x * v x)
          + (((∑' pt, ν pt * (pt.1 : ℝ) ^ 2) / 2 : ℝ) : ℂ) * v x ^ 2) := by
      convert hsum using 1
      · funext pt
        simp only [taylor2]
        push_cast
        ring
      · simp only [hR, hL, tsum_div_const]
        push_cast
        ring
    have hall := hT.add hsumrem.hasSum
    have h2 : ∑' pt : ℤ × ℤ, ((ν pt : ℂ) * taylor2 pt.2 (-pt.1) (u x) (v x) + (ν pt : ℂ) * rem x pt)
        = ∑' pt : ℤ × ℤ, (ν pt : ℂ) * ((1 - u x) ^ pt.2 * (1 - v x) ^ (-pt.1)) :=
      tsum_congr (fun pt => by simp only [hrem, taylorRem]; ring)
    have h1 := hall.tsum_eq
    rw [h2, hx] at h1
    linear_combination -h1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm := (Metric.tendsto_nhds.1 hDC) c hc
  filter_upwards [hid, hnorm, hdom] with x hx hn hd
  rw [hx, norm_neg]
  have hsplit : ∑' pt, f x pt = (∑' pt, (ν pt : ℂ) * rem x pt) / (((a x) ^ p : ℝ) : ℂ) := by
    simp only [hf]; rw [tsum_div_const]
  have hnr : ‖(‖u x‖ + ‖v x‖) ^ (2 + η)‖ = (a x) ^ p := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha0 x) p)]
  rw [hnr]
  rcases (Real.rpow_nonneg (ha0 x) p).eq_or_lt with h0 | hpos
  · have hz : ∀ pt, (ν pt : ℂ) * rem x pt = 0 := by
      intro pt
      have := hd pt
      rw [← h0, mul_zero] at this
      exact norm_le_zero_iff.1 this
    simp only [hz, tsum_zero, norm_zero]
    rw [← h0]; simp
  · rw [hsplit, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_lt_iff₀ hpos] at hn
    exact hn.le.trans (by rw [mul_comm])


end BipolarUniversality.CharFun
