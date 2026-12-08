module

public import BipolarUniversality.Infrastructure.Sec6Aux.ExplicitLog

/-!
# The admissible exponents in the proof of Proposition 2.3

Source: `paper.txt:L4170-L4200`, PDF pp. 66-67.

If `ε(iy) = -K y^α (1 + o(1))` with `K > 0` for a law `q` on `ℤ≥-1` with mean zero and two atoms, then
`1 ≤ α ≤ 2`: for `α < 1` the Laplace transform of `X + 1 ≥ 0` would exceed `1`; for `α > 2` Fatou's lemma
(here in the form: each atom satisfies `q(k) k² / 2 ≤ lim -ε(iy)/y² = 0`) would force `X = 0`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec6Aux

variable {q : ℤ → ℝ}

theorem neg_re_lawDefect_I_mul_le (h : SdpLaw q) {y : ℝ} (hy : 0 ≤ y) :
    -(lawDefect q (I * y)).re ≤ Real.exp y - 1 := by
  rw [lawDefect_I_mul_eq_ofReal, Complex.ofReal_re]
  have hs := summable_exp_moment h.nonneg h.sum_one h.supp hy
  have h1 : ∑' k : ℤ, q k * Real.exp (-(y * k)) ≤ ∑' k : ℤ, q k * Real.exp y := by
    refine hs.tsum_le_tsum (fun k => ?_) (h.sum_one.summable.mul_right _)
    by_cases hk : k < -1
    · rw [h.supp k hk]; simp
    · push Not at hk
      have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (h.nonneg k)
  rw [tsum_mul_right, h.sum_one.tsum_eq, one_mul] at h1
  linarith

/-- `α < 1` is impossible. -/
theorem one_le_alpha (h : SdpLaw q) {K α : ℝ} (hK : 0 < K)
    (hlo : (fun y : ℝ => lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ)) =o[𝓝[>] 0] fun y : ℝ => y ^ α) :
    1 ≤ α := by
  by_contra hlt
  push Not at hlt
  have hlo' := hlo.def (half_pos hK)
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, K / 2 * y ^ α ≤ 2 * y := by
    filter_upwards [hlo', self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with y hy hy0 hy1
    have hy0' : 0 < y := hy0
    have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy0' _
    rw [Real.norm_of_nonneg hyα.le] at hy
    have h2 : |(lawDefect q (I * y)).re + K * y ^ α| ≤ ‖lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ)‖ := by
      have := Complex.abs_re_le_norm (lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ))
      simpa using this
    have h3 := (abs_le.1 (h2.trans hy)).2
    have h4 := neg_re_lawDefect_I_mul_le h hy0'.le
    have h6 : Real.exp y - 1 ≤ 2 * y := by
      have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_pos hy0']; exact hy1.2.le)
      have := (abs_le.1 this).2
      nlinarith [hy1.2]
    nlinarith
  have htend : Tendsto (fun y : ℝ => y ^ (α - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (y := α - 1) (by linarith)
  have hbig := htend.eventually_gt_atTop (4 / K + 1)
  obtain ⟨y, hy1, hy2, hy3⟩ := (hbig.and (hb.and self_mem_nhdsWithin)).exists
  have hy0 : 0 < y := hy3
  have hsplit : y ^ α = y ^ (α - 1) * y := by
    rw [← Real.rpow_add_one hy0.ne']; ring_nf
  rw [hsplit] at hy2
  have h1 : K / 2 * y ^ (α - 1) ≤ 2 := by
    have : (K / 2 * y ^ (α - 1)) * y ≤ 2 * y := by linarith
    exact le_of_mul_le_mul_right this hy0
  have h4 : K / 2 * (4 / K + 1) = 2 + K / 2 := by field_simp; ring
  have h5 : K / 2 * (4 / K + 1) < K / 2 * y ^ (α - 1) := by gcongr
  linarith

theorem hasSum_residual (h : SdpLaw q) {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun k : ℤ => q k * (Real.exp (-(y * k)) - 1 + y * k)) (-(lawDefect q (I * y)).re) := by
  have hs := summable_exp_moment h.nonneg h.sum_one h.supp hy
  have h1 : HasSum (fun k : ℤ => q k * (1 - y * k)) 1 := by
    have := h.sum_one.sub (h.mean.mul_left y)
    simp only [mul_zero, sub_zero] at this
    convert this using 1
    funext k; ring
  have := hs.hasSum.sub h1
  have e : -(lawDefect q (I * y)).re = ∑' k : ℤ, q k * Real.exp (-(y * k)) - 1 := by
    rw [lawDefect_I_mul_eq_ofReal, Complex.ofReal_re]; ring
  rw [e]
  convert this using 1
  funext k; ring

theorem exp_neg_lower (x : ℝ) (hx : |x| ≤ 1) : 1 + x + x ^ 2 / 2 - 2 / 9 * |x| ^ 3 ≤ Real.exp x := by
  have := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num [Nat.factorial] at this
  have h2 := (abs_le.1 this).1
  linarith

/-- `α > 2` is impossible. -/
theorem alpha_le_two (h : SdpLaw q) {K α : ℝ}
    (hlo : (fun y : ℝ => lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ)) =o[𝓝[>] 0] fun y : ℝ => y ^ α) :
    α ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hlo' := hlo.def one_pos
  have hub : ∀ᶠ y : ℝ in 𝓝[>] 0, -(lawDefect q (I * y)).re ≤ (K + 1) * y ^ α := by
    filter_upwards [hlo', self_mem_nhdsWithin] with y hy hy0
    have hy0' : 0 < y := hy0
    have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy0' _
    rw [Real.norm_of_nonneg hyα.le, one_mul] at hy
    have h2 : |(lawDefect q (I * y)).re + K * y ^ α| ≤ ‖lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ)‖ := by
      have := Complex.abs_re_le_norm (lawDefect q (I * y) + ((K * y ^ α : ℝ) : ℂ))
      simpa using this
    have h3 := (abs_le.1 (h2.trans hy)).1
    nlinarith
  have hatom : ∀ k : ℤ, q k * (k : ℝ) ^ 2 ≤ 0 := by
    intro k
    have hG : Tendsto (fun y : ℝ => 2 / 9 * q k * |(k : ℝ)| ^ 3 * y + (K + 1) * y ^ (α - 2)) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ (α - 2)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (α - 2) (Or.inr (by linarith))).tendsto
        rwa [Real.zero_rpow (by linarith)] at this
      have h2 : Tendsto (fun y : ℝ => 2 / 9 * q k * |(k : ℝ)| ^ 3 * y) (𝓝 0) (𝓝 0) := by
        have : Continuous fun y : ℝ => 2 / 9 * q k * |(k : ℝ)| ^ 3 * y := by fun_prop
        simpa using this.tendsto 0
      have := (h2.add (h1.const_mul (K + 1)))
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, q k * (k : ℝ) ^ 2 / 2 ≤
        2 / 9 * q k * |(k : ℝ)| ^ 3 * y + (K + 1) * y ^ (α - 2) := by
      have hk1 : ∀ᶠ y : ℝ in 𝓝[>] 0, |y * k| ≤ 1 := by
        have : Tendsto (fun y : ℝ => |y * k|) (𝓝 0) (𝓝 0) := by
          have : Continuous fun y : ℝ => |y * k| := by fun_prop
          simpa using this.tendsto 0
        exact nhdsWithin_le_nhds (((tendsto_order.1 this).2 1 one_pos).mono fun y hy => hy.le)
      filter_upwards [hub, self_mem_nhdsWithin, hk1] with y hy hy0 hyk
      have hy0' : 0 < y := hy0
      have hres := hasSum_residual h hy0'.le
      have hterm : ∀ j : ℤ, j ≠ k → 0 ≤ q j * (Real.exp (-(y * j)) - 1 + y * j) := fun j _ =>
        mul_nonneg (h.nonneg j) (by have := Real.add_one_le_exp (-(y * j)); linarith)
      have hle := hres.summable.le_tsum k hterm
      rw [hres.tsum_eq] at hle
      have hx : |-(y * k)| ≤ 1 := by rwa [abs_neg]
      have hlow := exp_neg_lower _ hx
      have hq := h.nonneg k
      have h1 : q k * ((y * k) ^ 2 / 2 - 2 / 9 * |y * k| ^ 3) ≤ (K + 1) * y ^ α := by
        calc q k * ((y * k) ^ 2 / 2 - 2 / 9 * |y * k| ^ 3)
            ≤ q k * (Real.exp (-(y * k)) - 1 + y * k) := by
              apply mul_le_mul_of_nonneg_left _ hq
              have : |-(y * k)| = |y * k| := abs_neg _
              rw [this] at hlow
              nlinarith
          _ ≤ -(lawDefect q (I * y)).re := hle
          _ ≤ _ := hy
      have hα2 : y ^ α = y ^ (α - 2) * y ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hy0']; norm_num
      have hy2 : 0 < y ^ 2 := by positivity
      have habs : |y * k| ^ 3 = y ^ 3 * |(k : ℝ)| ^ 3 := by
        rw [abs_mul, abs_of_pos hy0', mul_pow]
      have : q k * (k : ℝ) ^ 2 / 2 * y ^ 2 ≤
          (2 / 9 * q k * |(k : ℝ)| ^ 3 * y + (K + 1) * y ^ (α - 2)) * y ^ 2 := by
        rw [hα2] at h1
        rw [habs] at h1
        nlinarith [h1]
      exact le_of_mul_le_mul_right this hy2
    have := ge_of_tendsto hG hev
    linarith
  obtain ⟨a, b, ha, hb, hab⟩ := h.two_pos
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun h0 => hab (ha0.trans h0.symm)
    have := hatom b
    have hbpos : 0 < (b : ℝ) ^ 2 := by positivity
    nlinarith
  · have := hatom a
    have hapos : 0 < (a : ℝ) ^ 2 := by positivity
    nlinarith

end BipolarUniversality.Sec6Aux
