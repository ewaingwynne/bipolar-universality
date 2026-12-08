module

public import BipolarUniversality.Infrastructure.CharFun.Lemma51
public import BipolarUniversality.Infrastructure.CharFun.TailBound
public import BipolarUniversality.Infrastructure.CharFun.RealAxisBounds

/-!
# Elementary facts for laws on `ℤ≥-1` with mean zero (SDP case, §6)

For a probability mass function `q` on `ℤ` supported on `ℤ≥-1` with `∑ k q(k) = 0`:

* the first absolute moment is finite and `|ε(t)| ≤ (∑ |k| q(k)) |t|` for real `t` (Lemma 6.7);
* `ε(iy) = 1 - ∑ q(k) e^{-yk}` is real and `≤ 0` for `y > 0` (Jensen, proof of Proposition 2.3);
* the reflection `refl q k = q (-k)` has `lawChar (refl q) t = conj (lawChar q t)` for real `t`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec6Aux

variable {q : ℤ → ℝ}

/-- The reflected mass function `k ↦ q (-k)`. -/
def refl (q : ℤ → ℝ) (k : ℤ) : ℝ := q (-k)

theorem refl_nonneg (hq0 : ∀ k, 0 ≤ q k) (k : ℤ) : 0 ≤ refl q k := hq0 _

theorem hasSum_refl (hq1 : HasSum q 1) : HasSum (refl q) 1 :=
  (Equiv.neg ℤ).hasSum_iff.2 hq1

theorem refl_two_pos (h : ∃ k l : ℤ, 0 < q k ∧ 0 < q l ∧ k ≠ l) :
    ∃ k l : ℤ, 0 < refl q k ∧ 0 < refl q l ∧ k ≠ l := by
  obtain ⟨k, l, hk, hl, hkl⟩ := h
  exact ⟨-k, -l, by simpa [refl] using hk, by simpa [refl] using hl, fun h => hkl (neg_inj.1 h)⟩

theorem lawChar_refl_real (t : ℝ) :
    lawChar (refl q) (t : ℂ) = starRingEnd ℂ (lawChar q (t : ℂ)) := by
  unfold lawChar
  rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, refl, neg_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_intCast]

theorem lawDefect_refl_real (t : ℝ) :
    lawDefect (refl q) (t : ℂ) = starRingEnd ℂ (lawDefect q (t : ℂ)) := by
  unfold lawDefect
  rw [map_sub, map_one, lawChar_refl_real]

/-- The first absolute moment is summable. -/
theorem summable_abs_moment (hq0 : ∀ k, 0 ≤ q k)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) : Summable fun k : ℤ => |(k : ℝ)| * q k := by
  refine hmean.summable.abs.congr fun k => ?_
  rw [abs_mul, abs_of_nonneg (hq0 k)]

/-- `|ε(t)| ≤ m₁ |t|` with `m₁ = ∑ |k| q(k)`. -/
theorem norm_lawDefect_real_le (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (t : ℝ) :
    ‖lawDefect q (t : ℂ)‖ ≤ (∑' k : ℤ, |(k : ℝ)| * q k) * |t| := by
  have hs := summable_abs_moment hq0 hmean
  have h1 : ‖lawDefect q (t : ℂ)‖ = ‖∑' k : ℤ, (q k : ℂ) * (cexp (I * (t : ℂ) * k) - 1)‖ := by
    rw [← lawChar_sub_one_eq q hq0 hq1 t]
    unfold lawDefect
    rw [norm_sub_rev]
  rw [h1]
  have hg : HasSum (fun k : ℤ => |(k : ℝ)| * q k * |t|) ((∑' k : ℤ, |(k : ℝ)| * q k) * |t|) :=
    hs.hasSum.mul_right _
  refine tsum_of_norm_bounded hg fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k)]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (k : ℝ) * t)
  have e : I * (t : ℂ) * (k : ℂ) = I * (((k : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  calc q k * ‖cexp (I * (((k : ℝ) * t : ℝ) : ℂ)) - 1‖ ≤ q k * ‖(k : ℝ) * t‖ :=
        mul_le_mul_of_nonneg_left this (hq0 k)
    _ = |(k : ℝ)| * q k * |t| := by rw [Real.norm_eq_abs, abs_mul]; ring

/-- `ε(iy) = 1 - ∑ q(k) e^{-yk}` as a real number. -/
theorem lawDefect_I_mul_eq_ofReal (q : ℤ → ℝ) (y : ℝ) :
    lawDefect q (I * y) = ((1 - ∑' k : ℤ, q k * Real.exp (-(y * k)) : ℝ) : ℂ) := by
  have hterm : ∀ k : ℤ, (q k : ℂ) * cexp (I * (I * (y : ℂ)) * k) = ((q k * Real.exp (-(y * k)) : ℝ) : ℂ) := by
    intro k
    have : I * (I * (y : ℂ)) * k = (((-(y * k) : ℝ)) : ℂ) := by
      push_cast; linear_combination ((y : ℂ) * k) * Complex.I_sq
    rw [this, Complex.ofReal_mul, Complex.ofReal_exp]
  unfold lawDefect lawChar
  simp only [hterm]
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_tsum]

/-- Support on `ℤ≥-1` gives summability of the exponential moments. -/
theorem summable_exp_moment (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hsupp : ∀ k < -1, q k = 0)
    {y : ℝ} (hy : 0 ≤ y) : Summable fun k : ℤ => q k * Real.exp (-(y * k)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hq0 k) (Real.exp_nonneg _))
    (fun k => ?_) (hq1.summable.mul_right (Real.exp y))
  by_cases hk : k < -1
  · rw [hsupp k hk]; simp
  · push Not at hk
    have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
    gcongr
    · exact hq0 k
    · nlinarith

/-- Jensen (elementary form): with mean zero, `∑ q(k) e^{-yk} ≥ 1`. -/
theorem one_le_tsum_exp (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hsupp : ∀ k < -1, q k = 0)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ ∑' k : ℤ, q k * Real.exp (-(y * k)) := by
  have hs := summable_exp_moment hq0 hq1 hsupp hy
  have h1 : HasSum (fun k : ℤ => q k * (1 - y * k)) 1 := by
    have := hq1.sub (hmean.mul_left y)
    simp only [mul_zero, sub_zero] at this
    convert this using 1
    funext k; ring
  have h2 : ∑' k : ℤ, q k * (1 - y * k) ≤ ∑' k : ℤ, q k * Real.exp (-(y * k)) := by
    refine h1.summable.tsum_le_tsum (fun k => ?_) hs
    have := Real.add_one_le_exp (-(y * k))
    exact mul_le_mul_of_nonneg_left (by linarith) (hq0 k)
  rw [h1.tsum_eq] at h2
  exact h2

theorem lawDefect_I_mul_re_le (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hsupp : ∀ k < -1, q k = 0)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) {y : ℝ} (hy : 0 ≤ y) :
    (lawDefect q (I * y)).re ≤ 0 := by
  rw [lawDefect_I_mul_eq_ofReal, Complex.ofReal_re]
  linarith [one_le_tsum_exp hq0 hq1 hsupp hmean hy]

theorem lawDefect_I_mul_im (q : ℤ → ℝ) (y : ℝ) : (lawDefect q (I * y)).im = 0 := by
  rw [lawDefect_I_mul_eq_ofReal, Complex.ofReal_im]

end BipolarUniversality.Sec6Aux
