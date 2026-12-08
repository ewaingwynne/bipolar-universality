module

public import Mathlib

/-!
# Elementary lemmas on `arg` and `log` for Lemma 5.4

* `abs_arg_sub_arg_le`: `arg` is Lipschitz near a point off the real axis (used for `(5.11)`).
* `arg_add_arg_eq`: for `a, b` in the closed right half-plane, `arg a - arg b = arg (a / b)` as soon as `a / b`
  is not a negative real.
* `abs_arg_add_arg_add_le`: combination of the two, the heart of the proof of `(5.21)`, first bound.
* `abs_log_div_sub_log_le`: logarithm estimate for the second bound of `(5.21)`.
-/

public section

open Complex Filter Topology

namespace BipolarUniversality.Sec5

theorem arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < z.arg := by
  rcases (Complex.arg_nonneg_iff.2 h.le).eq_or_lt with h0 | h0
  · exfalso
    have := Complex.arg_eq_zero_iff.1 h0.symm
    linarith [this.2]
  · exact h0

theorem arg_lt_pi_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z.arg < Real.pi :=
  Complex.arg_lt_pi_iff.2 (Or.inr h)

/-- `‖ζ/‖ζ‖ - λ/‖λ‖‖ ≤ 2 ‖ζ - λ‖ / ‖λ‖`. -/
theorem norm_div_norm_sub_le {ζ l : ℂ} (hl : l ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ) - l / (‖l‖ : ℂ)‖ ≤ 2 * ‖ζ - l‖ / ‖l‖ := by
  have hln : 0 < ‖l‖ := norm_pos_iff.2 hl
  by_cases hz : ζ = 0
  · subst hz
    simp only [norm_zero, Complex.ofReal_zero, div_zero, zero_sub, norm_neg, zero_sub, norm_neg]
    rw [norm_div, Complex.norm_real, norm_norm, div_self hln.ne']
    rw [le_div_iff₀ hln]; nlinarith
  · have hzn : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    have e : ζ / (‖ζ‖ : ℂ) - l / (‖l‖ : ℂ) =
        ζ * ((‖l‖ : ℂ) - (‖ζ‖ : ℂ)) / ((‖ζ‖ : ℂ) * (‖l‖ : ℂ)) + (ζ - l) / (‖l‖ : ℂ) := by
      have h1 : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
      have h2 : (‖l‖ : ℂ) ≠ 0 := by exact_mod_cast hln.ne'
      field_simp
      ring
    rw [e]
    calc _ ≤ ‖ζ * ((‖l‖ : ℂ) - (‖ζ‖ : ℂ)) / ((‖ζ‖ : ℂ) * (‖l‖ : ℂ))‖ + ‖(ζ - l) / (‖l‖ : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ‖ζ - l‖ / ‖l‖ + ‖ζ - l‖ / ‖l‖ := by
          gcongr
          · rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm]
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [div_le_div_iff₀ (by positivity) hln]
            have : |‖l‖ - ‖ζ‖| ≤ ‖ζ - l‖ := by
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _ |>.trans_eq (by rw [norm_sub_rev]) |>.trans_eq rfl
            have h6 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ‖ζ‖ * ‖l‖)
            nlinarith [norm_nonneg ζ, norm_nonneg l]
          · rw [norm_div, Complex.norm_real, norm_norm]
      _ = 2 * ‖ζ - l‖ / ‖l‖ := by ring

/-- `arg` is Lipschitz in the upper half-plane: if `0 < Im λ` and `‖ζ - λ‖ ≤ Im λ / 2` then
`|arg ζ - arg λ| ≤ π ‖ζ - λ‖ / ‖λ‖`. -/
theorem abs_arg_sub_arg_le_upper {ζ l : ℂ} (hl : 0 < l.im) (h : ‖ζ - l‖ ≤ l.im / 2) :
    |ζ.arg - l.arg| ≤ Real.pi * ‖ζ - l‖ / ‖l‖ := by
  have hl0 : l ≠ 0 := fun h0 => by rw [h0] at hl; simp at hl
  have hln : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have him : l.im / 2 ≤ ζ.im := by
    have := Complex.abs_im_le_norm (ζ - l)
    rw [Complex.sub_im] at this
    have := (abs_le.1 this).1
    linarith
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0] at him; simp at him; linarith
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  set φ₁ := ζ.arg
  set φ₂ := l.arg
  have h1 : 0 < φ₁ := arg_pos_of_im_pos (by linarith)
  have h2 : 0 < φ₂ := arg_pos_of_im_pos hl
  have h1' : φ₁ ≤ Real.pi := Complex.arg_le_pi _
  have h2' : φ₂ ≤ Real.pi := Complex.arg_le_pi _
  have h1'' : φ₁ < Real.pi := arg_lt_pi_of_im_ne (by linarith)
  have h2'' : φ₂ < Real.pi := arg_lt_pi_of_im_ne hl.ne'
  have ez : ζ / (‖ζ‖ : ℂ) = Complex.exp (φ₁ * I) := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    have h : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζn.ne'
    field_simp
    exact this.symm
  have el : l / (‖l‖ : ℂ) = Complex.exp (φ₂ * I) := by
    have := Complex.norm_mul_exp_arg_mul_I l
    have h : (‖l‖ : ℂ) ≠ 0 := by exact_mod_cast hln.ne'
    field_simp
    exact this.symm
  have hdiff : ‖ζ / (‖ζ‖ : ℂ) - l / (‖l‖ : ℂ)‖ = ‖2 * Real.sin ((φ₁ - φ₂) / 2)‖ := by
    rw [ez, el]
    have : Complex.exp (φ₁ * I) - Complex.exp (φ₂ * I) =
        Complex.exp (φ₂ * I) * (Complex.exp (I * ((φ₁ - φ₂ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : (2 / Real.pi) * (|φ₁ - φ₂| / 2) ≤ |Real.sin ((φ₁ - φ₂) / 2)| := by
    have hd : |φ₁ - φ₂| / 2 ≤ Real.pi / 2 := by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]
      rw [abs_le]; constructor <;> linarith
    have := Real.mul_le_sin (abs_nonneg (φ₁ - φ₂) |> fun h => by positivity : 0 ≤ |φ₁ - φ₂| / 2) hd
    have e : |Real.sin ((φ₁ - φ₂) / 2)| = Real.sin (|φ₁ - φ₂| / 2) := by
      rcases le_total 0 (φ₁ - φ₂) with hc | hc
      · rw [abs_of_nonneg hc, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · rw [abs_of_nonpos hc, abs_of_nonpos]
        · rw [show -(φ₁ - φ₂) / 2 = -((φ₁ - φ₂) / 2) by ring, Real.sin_neg]
        · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(φ₁ - φ₂) / 2) (by linarith) (by linarith)
          rw [show -(φ₁ - φ₂) / 2 = -((φ₁ - φ₂) / 2) by ring, Real.sin_neg] at this
          linarith
    rw [e]; exact this
  have hmain := norm_div_norm_sub_le (ζ := ζ) hl0
  rw [hdiff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two] at hmain
  have hpi := Real.pi_pos
  have h3 : 2 * (2 / Real.pi * (|φ₁ - φ₂| / 2)) ≤ 2 * ‖ζ - l‖ / ‖l‖ := by
    calc _ ≤ 2 * |Real.sin ((φ₁ - φ₂) / 2)| := by gcongr
      _ ≤ _ := hmain
  have h4 : 2 / Real.pi * |φ₁ - φ₂| ≤ 2 * ‖ζ - l‖ / ‖l‖ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h4
  have e1 : Real.pi * ‖ζ - l‖ / ‖l‖ = ‖ζ - l‖ / ‖l‖ * Real.pi := by ring
  have e2 : 2 * ‖ζ - l‖ / ‖l‖ * Real.pi = 2 * (‖ζ - l‖ / ‖l‖ * Real.pi) := by ring
  rw [e1]; rw [e2] at h4; linarith

theorem arg_conj_eq_neg {z : ℂ} (h : z.im ≠ 0 ∨ 0 ≤ z.re) : (starRingEnd ℂ z).arg = -z.arg := by
  rw [Complex.arg_conj]
  have : z.arg ≠ Real.pi := by
    intro hp
    rw [Complex.arg_eq_pi_iff] at hp
    rcases h with h | h
    · exact h hp.2
    · linarith [hp.1]
  simp [this]

/-- `arg` is Lipschitz near a point off the real axis. -/
theorem abs_arg_sub_arg_le {ζ l : ℂ} (hl : l.im ≠ 0) (h : ‖ζ - l‖ ≤ |l.im| / 2) :
    |ζ.arg - l.arg| ≤ Real.pi * ‖ζ - l‖ / ‖l‖ := by
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have h' : ‖starRingEnd ℂ ζ - starRingEnd ℂ l‖ ≤ (starRingEnd ℂ l).im / 2 := by
      rw [← map_sub, Complex.norm_conj, Complex.conj_im, abs_of_neg hneg] at *
      linarith
    have := abs_arg_sub_arg_le_upper (by rw [Complex.conj_im]; linarith) h'
    rw [← map_sub, Complex.norm_conj, Complex.norm_conj] at this
    have hz : ζ.im ≠ 0 := by
      intro h0
      have := Complex.abs_im_le_norm (ζ - l)
      rw [Complex.sub_im, h0, zero_sub, abs_neg, abs_of_neg hneg] at this
      rw [abs_of_neg hneg] at h
      linarith
    rw [arg_conj_eq_neg (Or.inl hz), arg_conj_eq_neg (Or.inl hl)] at this
    rwa [show -ζ.arg - -l.arg = -(ζ.arg - l.arg) by ring, abs_neg] at this
  · rw [abs_of_pos hpos] at h
    exact abs_arg_sub_arg_le_upper hpos h

theorem arg_div_eq_sub {a b : ℂ} (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (him : (a / b).im ≠ 0) : (a / b).arg = a.arg - b.arg := by
  have hα := Complex.abs_arg_le_pi_div_two_iff.2 ha
  have hβ := Complex.abs_arg_le_pi_div_two_iff.2 hb
  have hpi := Real.pi_pos
  set α := a.arg
  set β := b.arg
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hab : a / b = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * (Complex.cos ((α - β : ℝ) : ℂ) + Complex.sin ((α - β : ℝ) : ℂ) * I) := by
    have e1 : ((‖a‖ : ℝ) : ℂ) * Complex.exp (α * I) = a := Complex.norm_mul_exp_arg_mul_I a
    have e2 : ((‖b‖ : ℝ) : ℂ) * Complex.exp (β * I) = b := Complex.norm_mul_exp_arg_mul_I b
    have e3 : Complex.exp (((α - β : ℝ) : ℂ) * I) = Complex.exp (α * I) / Complex.exp (β * I) := by
      rw [← Complex.exp_sub]; push_cast; ring_nf
    rw [Complex.exp_mul_I] at e3
    rw [e3]
    calc a / b = (((‖a‖ : ℝ) : ℂ) * Complex.exp (α * I)) / (((‖b‖ : ℝ) : ℂ) * Complex.exp (β * I)) := by
          rw [e1, e2]
      _ = _ := by rw [mul_div_mul_comm]; push_cast; rfl
  have hmem : α - β ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hlo : -Real.pi ≤ α - β := by
      have := (abs_le.1 hα).1; have := (abs_le.1 hβ).2; linarith
    have hhi : α - β ≤ Real.pi := by
      have := (abs_le.1 hα).2; have := (abs_le.1 hβ).1; linarith
    refine ⟨lt_of_le_of_ne hlo ?_, hhi⟩
    intro heq
    apply him
    have hsn : Real.sin (α - β) = 0 := by rw [← heq]; simp
    have hs : Complex.sin ((α - β : ℝ) : ℂ) = 0 := by rw [← Complex.ofReal_sin, hsn, Complex.ofReal_zero]
    have hc : Complex.cos ((α - β : ℝ) : ℂ) = ((Real.cos (α - β) : ℝ) : ℂ) := (Complex.ofReal_cos _).symm
    rw [hab, hs, hc, zero_mul, add_zero, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [hab]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) hmem

/-- Key estimate of Lemma 5.4: `arg ε + arg δ = -arg λ + O(|ε̄/δ - λ|)`. -/
theorem abs_arg_add_arg_add_le {e d l : ℂ} (he : 0 ≤ e.re) (hd : 0 ≤ d.re) (he0 : e ≠ 0) (hd0 : d ≠ 0)
    (hl : l.im ≠ 0) (h : ‖starRingEnd ℂ e / d - l‖ ≤ |l.im| / 2) :
    |e.arg + d.arg + l.arg| ≤ Real.pi * ‖starRingEnd ℂ e / d - l‖ / ‖l‖ := by
  have hz : (starRingEnd ℂ e / d).im ≠ 0 := by
    intro h0
    have := Complex.abs_im_le_norm (starRingEnd ℂ e / d - l)
    rw [Complex.sub_im, h0, zero_sub, abs_neg] at this
    have hl' : 0 < |l.im| := abs_pos.2 hl
    linarith
  have h1 := arg_div_eq_sub (a := starRingEnd ℂ e) (b := d) (by simpa using he) hd
    (by simpa using he0) hd0 hz
  rw [arg_conj_eq_neg (Or.inr he)] at h1
  have h2 := abs_arg_sub_arg_le hl h
  rw [h1] at h2
  have e3 : e.arg + d.arg + l.arg = -(-e.arg - d.arg - l.arg) := by ring
  rw [e3, abs_neg]
  convert h2 using 2

/-- `|log x - log y| ≤ 2 |x - y| / y` when `|x - y| ≤ y/2`. -/
theorem abs_log_sub_log_le {x y : ℝ} (hy : 0 < y) (h : |x - y| ≤ y / 2) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| / y := by
  have hx : 0 < x := by have := (abs_le.1 h).1; linarith
  have hw : 0 < x / y := by positivity
  have e : Real.log x - Real.log y = Real.log (x / y) := by rw [Real.log_div hx.ne' hy.ne']
  rw [e]
  have h1 := Real.log_le_sub_one_of_pos hw
  have h2 := Real.one_sub_inv_le_log_of_pos hw
  have hw1 : 1 / 2 ≤ x / y := by
    rw [le_div_iff₀ hy]; have := (abs_le.1 h).1; linarith
  have hwy : |x / y - 1| = |x - y| / y := by
    rw [show x / y - 1 = (x - y) / y by field_simp, abs_div, abs_of_pos hy]
  rw [abs_le]
  have h3 : -(2 * |x - y| / y) ≤ Real.log (x / y) := by
    have : 1 - (x / y)⁻¹ = (x / y - 1) / (x / y) := by field_simp
    rw [this] at h2
    have h4 : -(2 * |x / y - 1|) ≤ (x / y - 1) / (x / y) := by
      rw [le_div_iff₀ hw]
      have := neg_abs_le (x / y - 1)
      nlinarith [abs_nonneg (x / y - 1)]
    have h5 : 2 * |x - y| / y = 2 * |x / y - 1| := by rw [hwy]; ring
    linarith
  have h6 : Real.log (x / y) ≤ 2 * |x - y| / y := by
    have := le_abs_self (x / y - 1)
    have h5 : 2 * |x - y| / y = 2 * |x / y - 1| := by rw [hwy]; ring
    linarith [abs_nonneg (x / y - 1)]
  exact ⟨h3, h6⟩

end BipolarUniversality.Sec5
