module

public import BipolarUniversality.Infrastructure.CharFun.LawChar

/-!
# Lemmas A.6 and A.7 of the source paper

* `lawDefect_re_im_nonneg` (Lemma A.6): if `E X = 0` and `P(X ≥ -1) = 1` then `Re ε(t) ≥ 0` and
  `Im ε(t) ≥ 0` for `t ∈ (0, π)`.  Here `E X = 0` is the hypothesis
  `HasSum (fun k => k * q k) 0`, which includes `E|X| < ∞` (audit finding P10).  The Chebyshev-type
  bound `sin (k t) ≤ k sin t` is `abs_sin_nat_mul_le`.
* `lawDefect_norm_ge` (Lemma A.7): if `P(X ≥ 0) = 1` and `q 0 < 1` then `‖ε(z)‖ ≥ c ‖z‖²` on the
  punctured closed half-disc of small radius.  The paper's hypothesis "the support of `q` is not a
  singleton" is not needed (audit finding P9) and is dropped; the statement is therefore slightly
  more general than the paper's.  The companion upper bound `‖ε(z)‖ ≤ 2` is
  `norm_lawDefect_le_two` in `LawChar`.
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- `|sin (k t)| ≤ k sin t` on `[0, π]`. -/
theorem abs_sin_nat_mul_le (k : ℕ) (t : ℝ) (h0 : 0 ≤ t) (hπ : t ≤ Real.pi) :
    |Real.sin (k * t)| ≤ k * Real.sin t := by
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  induction k with
  | zero => simp
  | succ k ih =>
    have : Real.sin (((k + 1 : ℕ) : ℝ) * t) = Real.sin (k * t) * Real.cos t + Real.cos (k * t) * Real.sin t := by
      rw [← Real.sin_add]; push_cast; ring_nf
    rw [this]
    calc |Real.sin (k * t) * Real.cos t + Real.cos (k * t) * Real.sin t|
        ≤ |Real.sin (k * t) * Real.cos t| + |Real.cos (k * t) * Real.sin t| := abs_add_le _ _
      _ = |Real.sin (k * t)| * |Real.cos t| + |Real.cos (k * t)| * Real.sin t := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs]
      _ ≤ (k * Real.sin t) * 1 + 1 * Real.sin t := by
          gcongr
          · exact Real.abs_cos_le_one t
          · exact Real.abs_cos_le_one _
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin t := by push_cast; ring

/-- A sum over `ℤ` of a function supported on `ℤ≥-1`. -/
theorem tsum_int_split (f : ℤ → ℝ) (hf : Summable f) (hsupp : ∀ k < -1, f k = 0) :
    ∑' k : ℤ, f k = ∑' n : ℕ, f (n : ℤ) + f (-1) := by
  have h1 : Summable fun n : ℕ => f (n : ℤ) := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => f (-((n : ℤ) + 1)) := by
    refine hf.comp_injective (i := fun n : ℕ => (-((n : ℤ) + 1))) ?_
    intro a c h; simpa using h
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  congr 1
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    exact hsupp _ (by
      have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      omega)

/-- `Im ε(t) = -∑ q(k) sin (k t)`. -/
theorem lawDefect_im_real (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    (lawDefect q t).im = -∑' k : ℤ, q k * Real.sin (k * t) := by
  unfold lawDefect lawChar
  rw [Complex.sub_im, Complex.one_im, Complex.im_tsum (summable_lawChar_term_real q hq0 hq1 t)]
  simp only [lawChar_term_im]
  ring

/-- Lemma A.6.  Assume `E X = 0` (with `E|X| < ∞`) and `P(X ≥ -1) = 1`.  Then `Re ε(t) ≥ 0` and
`Im ε(t) ≥ 0` for all `t ∈ (0, π)`. -/
theorem lawDefect_re_im_nonneg (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < -1, q k = 0) (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (t : ℝ)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    0 ≤ (lawDefect q t).re ∧ 0 ≤ (lawDefect q t).im := by
  refine ⟨lawDefect_re_nonneg q hq0 hq1 t, ?_⟩
  rw [lawDefect_im_real q hq0 hq1 t]
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htπ.le
  -- summability facts
  have hsin : Summable fun k : ℤ => q k * Real.sin (k * t) :=
    Summable.of_norm_bounded hq1.summable (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 k)]
      nlinarith [hq0 k, Real.abs_sin_le_one (k * t)])
  have hsplit := tsum_int_split _ hsin (fun k hk => by simp [hsupp k hk])
  have hmsum := tsum_int_split _ hmean.summable (fun k hk => by simp [hsupp k hk])
  rw [hmean.tsum_eq] at hmsum
  have hnat_s : Summable fun n : ℕ => q (n : ℤ) * Real.sin (n * t) := hsin.comp_injective Nat.cast_injective
  have hnat_m : Summable fun n : ℕ => (n : ℝ) * q (n : ℤ) := by
    have := hmean.summable.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
    simpa [Function.comp_def] using this
  have hq1' : q (-1) = ∑' n : ℕ, (n : ℝ) * q (n : ℤ) := by
    simp at hmsum; linarith
  have key : 0 ≤ ∑' n : ℕ, q (n : ℤ) * ((n : ℝ) * Real.sin t - Real.sin (n * t)) := by
    refine tsum_nonneg (fun n => mul_nonneg (hq0 _) ?_)
    have := abs_sin_nat_mul_le n t ht0.le htπ.le
    have := le_abs_self (Real.sin (n * t))
    linarith
  have h2 : ∑' n : ℕ, q (n : ℤ) * ((n : ℝ) * Real.sin t - Real.sin (n * t))
      = Real.sin t * ∑' n : ℕ, (n : ℝ) * q (n : ℤ) - ∑' n : ℕ, q (n : ℤ) * Real.sin (n * t) := by
    rw [← tsum_mul_left, ← Summable.tsum_sub (hnat_m.mul_left _) hnat_s]
    exact tsum_congr (fun n => by ring)
  rw [hsplit]
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.sin_neg, mul_neg, Int.cast_natCast]
  rw [← hq1'] at h2
  linarith


/-- Real part of a term of the series for `Q(z)`. -/
theorem lawChar_term_re_complex (q : ℤ → ℝ) (z : ℂ) (k : ℤ) :
    ((q k : ℂ) * cexp (I * z * k)).re = q k * (Real.exp (-(z.im * k)) * Real.cos (z.re * k)) := by
  have : I * z * k = ((-(z.im * k) : ℝ) : ℂ) + ((z.re * k : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- `1 - e^{-yk} cos (xk) ≥ 0` for `y, k ≥ 0`. -/
theorem one_sub_exp_cos_nonneg (y x : ℝ) (k : ℝ) (hy : 0 ≤ y) (hk : 0 ≤ k) :
    0 ≤ 1 - Real.exp (-(y * k)) * Real.cos (x * k) := by
  have h1 : Real.exp (-(y * k)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 := Real.exp_pos (-(y * k))
  have h3 := Real.cos_le_one (x * k)
  have h4 := Real.neg_one_le_cos (x * k)
  nlinarith

/-- `Re ε(z) = ∑ q(k) (1 - e^{-yk} cos (xk))` for laws on `ℤ≥0`. -/
theorem lawDefect_re_eq_tsum (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < 0, q k = 0) (z : ℂ) (hz : 0 ≤ z.im) :
    (lawDefect q z).re = ∑' k : ℤ, q k * (1 - Real.exp (-(z.im * k)) * Real.cos (z.re * k)) := by
  have hs : Summable fun k : ℤ => (q k : ℂ) * cexp (I * z * k) :=
    Summable.of_norm_bounded hq1.summable (lawChar_term_norm_le_of_nonneg_support q hq0 hsupp z hz)
  have hs2 : Summable fun k : ℤ => q k * (Real.exp (-(z.im * k)) * Real.cos (z.re * k)) := by
    have := (Complex.hasSum_re hs.hasSum).summable
    simpa only [lawChar_term_re_complex] using this
  unfold lawDefect lawChar
  rw [Complex.sub_re, Complex.one_re, Complex.re_tsum hs]
  simp only [lawChar_term_re_complex]
  have h3 := hq1.summable.tsum_sub hs2
  rw [hq1.tsum_eq] at h3
  rw [← h3]
  exact (tsum_congr (fun k => by ring))

/-- Lemma A.7.  Assume `P(X ≥ 0) = 1` and `q 0 < 1`.  Then there are `r, c > 0` with
`‖ε(z)‖ ≥ c ‖z‖²` for all `z` in the closed upper half-plane with `0 < ‖z‖ < r`. -/
theorem lawDefect_norm_ge (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < 0, q k = 0) (h0 : q 0 < 1) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im → 0 < ‖z‖ → ‖z‖ < r →
      c * ‖z‖ ^ 2 ≤ ‖lawDefect q z‖ := by
  -- a positive integer `m` in the support
  have hex : ∃ k : ℤ, 0 < q k ∧ k ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ k, 0 < q k → k = 0 := fun k hk => by
      by_contra hk0; exact hcon ⟨k, hk, hk0⟩
    have : ∀ k, k ≠ 0 → q k = 0 := fun k hk => by
      by_contra h; exact hk (hcon' k (lt_of_le_of_ne (hq0 k) (Ne.symm h)))
    have h1 := hq1.tsum_eq
    rw [tsum_eq_single 0 this] at h1
    linarith
  obtain ⟨m, hm, hm0⟩ := hex
  have hmpos : 0 < m := by
    rcases lt_or_gt_of_ne hm0 with h | h
    · linarith [hsupp m h]
    · exact h
  set M : ℝ := (m : ℝ) with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact_mod_cast hmpos
  set c0 : ℝ := 2 / Real.pi ^ 2 * Real.exp (-1) with hc0
  have hc0pos : 0 < c0 := by positivity
  refine ⟨min 1 (1 / M), q m * min (M / 2) (c0 * M ^ 2), lt_min one_pos (by positivity), by positivity, ?_⟩
  intro z hz hz0 hzr
  have hz1 : ‖z‖ < 1 := hzr.trans_le (min_le_left _ _)
  have hzM : M * ‖z‖ < 1 := by
    have := hzr.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hy : z.im ≤ ‖z‖ := (Complex.abs_im_le_norm z).trans' (le_abs_self _) |>.trans le_rfl
  have hx : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hy0 := hz
  -- lower bound on real part
  have hre := lawDefect_re_eq_tsum q hq0 hq1 hsupp z hz
  have hterm_nn : ∀ k : ℤ, 0 ≤ q k * (1 - Real.exp (-(z.im * k)) * Real.cos (z.re * k)) := by
    intro k
    rcases lt_or_ge k 0 with h | h
    · rw [hsupp k h]; simp
    · exact mul_nonneg (hq0 k) (one_sub_exp_cos_nonneg z.im z.re k hz (by exact_mod_cast h))
  have hterm_le : ∀ k : ℤ, q k * (1 - Real.exp (-(z.im * k)) * Real.cos (z.re * k)) ≤ 2 * q k := by
    intro k
    rcases lt_or_ge k 0 with h | h
    · rw [hsupp k h]; simp
    · have h1 : Real.exp (-(z.im * k)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (0:ℝ) ≤ k := by exact_mod_cast h
        nlinarith)
      have h2 := Real.exp_pos (-(z.im * k))
      have h3 := Real.neg_one_le_cos (z.re * k)
      have h4 := Real.cos_le_one (z.re * k)
      have h5 : 0 ≤ Real.exp (-(z.im * k)) * (Real.cos (z.re * k) + 1) :=
        mul_nonneg h2.le (by linarith)
      have h6 : 1 - Real.exp (-(z.im * k)) * Real.cos (z.re * k) ≤ 2 := by nlinarith
      nlinarith [hq0 k]
  have hsm : Summable fun k : ℤ => q k * (1 - Real.exp (-(z.im * k)) * Real.cos (z.re * k)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le (hq1.summable.mul_left 2)
  have hmle : q m * (1 - Real.exp (-(z.im * m)) * Real.cos (z.re * m)) ≤ (lawDefect q z).re := by
    rw [hre]
    exact hsm.le_tsum m (fun j _ => hterm_nn j)
  set y : ℝ := z.im with hydef
  set x : ℝ := z.re with hxdef
  have hs0 : 0 ≤ y * M := by positivity
  have hs1 : y * M ≤ 1 := by nlinarith
  have hw1 : |x * M| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < M)]; nlinarith [abs_nonneg x]
  -- elementary inequality
  have hE : 1 - Real.exp (-(y * M)) * Real.cos (x * M) ≥ (M * y) / 2 + c0 * (M ^ 2 * x ^ 2) := by
    set E := Real.exp (-(y * M)) with hE
    have hEpos : 0 < E := Real.exp_pos _
    have hE1 : E * (1 + y * M) ≤ 1 := by
      have h := Real.add_one_le_exp (y * M)
      have : E * Real.exp (y * M) = 1 := by
        rw [hE, ← Real.exp_add]; simp
      nlinarith
    have hEe : Real.exp (-1) ≤ E := Real.exp_le_exp.2 (by linarith)
    have hcos : Real.cos (x * M) ≤ 1 - 2 / Real.pi ^ 2 * (x * M) ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq (hw1.trans (by linarith [Real.pi_gt_three]))
    have hcos1 : 0 ≤ 1 - Real.cos (x * M) := by linarith [Real.cos_le_one (x * M)]
    have hsq : 0 ≤ 2 / Real.pi ^ 2 * (x * M) ^ 2 := by positivity
    have hA : (y * M) / 2 ≤ 1 - E := by
      nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]
    have hB : Real.exp (-1) * (2 / Real.pi ^ 2 * (x * M) ^ 2) ≤ E * (1 - Real.cos (x * M)) := by
      calc Real.exp (-1) * (2 / Real.pi ^ 2 * (x * M) ^ 2) ≤ E * (2 / Real.pi ^ 2 * (x * M) ^ 2) :=
            mul_le_mul_of_nonneg_right hEe hsq
        _ ≤ E * (1 - Real.cos (x * M)) := mul_le_mul_of_nonneg_left (by linarith) hEpos.le
    have : c0 * (M ^ 2 * x ^ 2) = Real.exp (-1) * (2 / Real.pi ^ 2 * (x * M) ^ 2) := by
      rw [hc0]; ring
    nlinarith
  have hnorm2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hmin1 : min (M / 2) (c0 * M ^ 2) ≤ M / 2 := min_le_left _ _
  have hmin2 : min (M / 2) (c0 * M ^ 2) ≤ c0 * M ^ 2 := min_le_right _ _
  have hminpos : 0 ≤ min (M / 2) (c0 * M ^ 2) := le_min (by positivity) (by positivity)
  have hcast : ((m : ℤ) : ℝ) = M := rfl
  rw [hcast] at hmle
  have hq : 0 < q m := hm
  calc q m * min (M / 2) (c0 * M ^ 2) * ‖z‖ ^ 2
      ≤ q m * ((M * y) / 2 + c0 * (M ^ 2 * x ^ 2)) := by
        rw [hnorm2, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hq.le
        nlinarith [mul_le_mul_of_nonneg_right hmin1 hy0, mul_le_mul_of_nonneg_right hmin2 (sq_nonneg x),
          sq_nonneg y]
    _ ≤ q m * (1 - Real.exp (-(y * M)) * Real.cos (x * M)) :=
        mul_le_mul_of_nonneg_left hE hq.le
    _ ≤ (lawDefect q z).re := hmle
    _ ≤ ‖lawDefect q z‖ := Complex.re_le_norm _


end BipolarUniversality.CharFun
