module

public import BipolarUniversality.Infrastructure.CharFun.LawChar
public import BipolarUniversality.Infrastructure.CharFun.RealAxisBounds

/-!
# Properties of `ε = 1 - Q` for a law on `ℤ≥1` (Appendix A, specialised for §5)

For a probability mass function `q` on `ℤ` supported on `{k ≥ 1}` (this is `k ↦ g(-k)` resp. `k ↦ h(-k)` in §5),
the defect `ε(z) = lawDefect q z` is continuous on the strip `0 ≤ Im z ≤ 1`, holomorphic inside, has
`Re ε > 0` for `Im z > 0` (Lemma A.5), `Re ε(t) ≥ 0` on the real axis (Lemma A.4), no real zeros in a
punctured neighbourhood of `0` (Lemma A.3), the lower bound `|ε(z)| ≥ c |z|²` (Lemma A.7), the upper bound
`|ε| ≤ 2`, the conjugation symmetry `ε(-t) = conj ε(t)` and is real on the imaginary axis.
-/

public section

open Complex Filter Topology
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec5

variable {q : ℤ → ℝ}

theorem summable_exp_of_supp (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) :
    Summable fun k : ℤ => q k * Real.exp (1 * max (-(k : ℝ)) 0) := by
  refine hq1.summable.congr fun k => ?_
  by_cases hk : k < 1
  · rw [hs k hk]; simp
  · push Not at hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [max_eq_right (by linarith)]; simp

theorem eps_continuousOn (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) :
    ContinuousOn (lawDefect q) (closedStrip 1) := by
  have := (lawChar_strip q hq0 1 (summable_exp_of_supp hq1 hs) 1 le_rfl).2.2.2
  unfold lawDefect
  exact continuousOn_const.sub this

theorem eps_differentiableOn (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) :
    DifferentiableOn ℂ (lawDefect q) (openStrip 1) := by
  have := (lawChar_strip q hq0 1 (summable_exp_of_supp hq1 hs) 1 le_rfl).2.2.1
  unfold lawDefect
  exact (differentiableOn_const _).sub this

theorem q_zero_lt_one (hs : ∀ k < 1, q k = 0) : q 0 < 1 := by
  rw [hs 0 (by norm_num)]; norm_num

theorem eps_re_pos (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) {z : ℂ}
    (hz : 0 < z.im) : 0 < (lawDefect q z).re :=
  lawDefect_re_pos q hq0 hq1 (fun k hk => hs k (by omega)) (q_zero_lt_one hs) z hz

theorem eps_re_nonneg_real (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    0 ≤ (lawDefect q t).re :=
  lawDefect_re_nonneg q hq0 hq1 t

theorem eps_norm_le_two (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖lawDefect q z‖ ≤ 2 :=
  norm_lawDefect_le_two q hq0 hq1 (fun k hk => hs k (by omega)) z hz

theorem eps_norm_ge (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im → 0 < ‖z‖ → ‖z‖ < r → c * ‖z‖ ^ 2 ≤ ‖lawDefect q z‖ :=
  lawDefect_norm_ge q hq0 hq1 (fun k hk => hs k (by omega)) (q_zero_lt_one hs)

theorem eps_neg_real (t : ℝ) :
    lawDefect q ((-t : ℝ) : ℂ) = starRingEnd ℂ (lawDefect q t) := by
  unfold lawDefect lawChar
  rw [map_sub, map_one, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul, map_intCast]

theorem eps_I_mul_im (y : ℝ) : (lawDefect q (I * y)).im = 0 := by
  have hterm : ∀ k : ℤ, (q k : ℂ) * cexp (I * (I * (y : ℂ)) * k) = ((q k * Real.exp (-(y * k)) : ℝ) : ℂ) := by
    intro k
    have : I * (I * (y : ℂ)) * k = (((-(y * k) : ℝ)) : ℂ) := by
      push_cast; linear_combination ((y : ℂ) * k) * Complex.I_sq
    rw [this, Complex.ofReal_mul, Complex.ofReal_exp]
  unfold lawDefect lawChar
  simp only [hterm]
  rw [← Complex.ofReal_tsum]
  simp

/-- No real zeros of `ε` in a punctured neighbourhood of `0` (Lemma A.3). -/
theorem eps_ne_zero_real (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hne : ∃ k l : ℤ, 0 < q k ∧ 0 < q l ∧ k ≠ l) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < |t| → |t| < r → lawDefect q t ≠ 0 := by
  obtain ⟨hd, hz⟩ := lawDefect_eq_zero_mem_lattice q hq0 hq1 hne
  have hdpos : (0 : ℝ) < latticeSpan q := by exact_mod_cast hd
  refine ⟨2 * Real.pi / latticeSpan q, by positivity, fun t ht0 htr h0 => ?_⟩
  obtain ⟨n, hn⟩ := hz t h0
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    rw [hn] at ht0; simp at ht0
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / latticeSpan q)] at htr
  nlinarith [show (0 : ℝ) < 2 * Real.pi / latticeSpan q by positivity]

end BipolarUniversality.Sec5
