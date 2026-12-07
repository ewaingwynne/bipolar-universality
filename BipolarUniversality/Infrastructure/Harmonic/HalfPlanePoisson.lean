module

public import BipolarUniversality.Infrastructure.Harmonic.Gradient
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Poisson extension to the upper half-plane (Cauchy-transform form)

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

@[expose] noncomputable def poissonExt (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  ∫ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)

theorem integrable_poissonKernel1 : Integrable (fun s : ℝ => Real.pi⁻¹ * (1 + s ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.const_mul _

theorem integral_poissonKernel1 : ∫ s : ℝ, Real.pi⁻¹ * (1 + s ^ 2)⁻¹ = 1 := by
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_pos.ne'

theorem continuous_poissonExt {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ t, |g t| ≤ M) :
    Continuous (poissonExt g) := by
  unfold poissonExt
  refine continuous_of_dominated (bound := fun s => M * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹)) ?_ ?_ ?_ ?_
  · intro z
    exact (by fun_prop (disch := intro x; positivity) : Continuous fun s : ℝ => (Real.pi⁻¹ * (1 + s
        ^ 2)⁻¹) * g (z.re + z.im * s)).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  · exact integrable_poissonKernel1.const_mul _
  · refine Eventually.of_forall fun s => ?_
    fun_prop

theorem poissonExt_ofReal (g : ℝ → ℝ) (x : ℝ) : poissonExt g x = g x := by
  unfold poissonExt
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [integral_mul_const, integral_poissonKernel1, one_mul]

theorem abs_poissonExt_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |g t| ≤ M) (hg : Continuous g) (z : ℂ) :
    |poissonExt g z| ≤ M := by
  unfold poissonExt
  have hint : Integrable (fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)) := by
    refine Integrable.mono' (integrable_poissonKernel1.const_mul M) ?_ ?_
    · exact (by fun_prop (disch := intro x; positivity) : Continuous fun s : ℝ => (Real.pi⁻¹ * (1 +
        s ^ 2)⁻¹) * g (z.re + z.im * s)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  calc |∫ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)|
      ≤ ∫ s : ℝ, |(Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s : ℝ => (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (z.re + z.im * s))
    _ ≤ ∫ s : ℝ, M * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) := by
        refine integral_mono hint.abs (integrable_poissonKernel1.const_mul M) fun s => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * (1 + s ^ 2)⁻¹), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    _ = M := by rw [integral_const_mul, integral_poissonKernel1, mul_one]

theorem poissonExt_eq_kernel (g : ℝ → ℝ) (z : ℂ) (hy : 0 < z.im) :
    poissonExt g z = ∫ t : ℝ, (Real.pi⁻¹ * z.im / ((t - z.re) ^ 2 + z.im ^ 2)) * g t := by
  unfold poissonExt
  set x := z.re
  set y := z.im
  have h1 : ∀ s : ℝ, (Real.pi⁻¹ * (1 + s ^ 2)⁻¹) * g (x + y * s)
      = (fun u : ℝ => (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) * y) (y * s) := by
    intro s
    have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
    simp only [this]
    field_simp
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left (fun u : ℝ => (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) *
      y) y]
  have h2 : ∫ t : ℝ, (Real.pi⁻¹ * y / ((t - x) ^ 2 + y ^ 2)) * g t
      = ∫ u : ℝ, (Real.pi⁻¹ * y / (u ^ 2 + y ^ 2)) * g (x + u) := by
    rw [← integral_add_left_eq_self (μ := volume) (fun t : ℝ => (Real.pi⁻¹ * y / ((t - x) ^ 2 + y ^
        2)) * g t) x]
    simp
  rw [h2, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [abs_of_pos (inv_pos.2 hy)]
  field_simp

/-- Cauchy-type transform -/
@[expose] noncomputable def cauchyTr (g : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ t : ℝ, ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ))

theorem norm_sub_ofReal_ge {w : ℂ} {t : ℝ} : |w.im| ≤ ‖w - (t : ℂ)‖ := by
  simpa using Complex.abs_im_le_norm (w - (t : ℂ))

theorem hasDerivAt_cauchyTr {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cauchyTr g)
      (∫ t : ℝ, -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ)) ^ 2)) z := by
  set d : ℝ := z.im / 2 with hd
  have hdpos : 0 < d := by positivity
  have hball : ∀ w ∈ ball z d, d ≤ |w.im| := by
    intro w hw
    have : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
    rw [mem_ball_iff_norm] at hw
    have h1 : z.im - d ≤ w.im := by
      have := abs_le.1 (this.trans hw.le); linarith [this.1]
    rw [abs_of_pos (by linarith)]
    linarith
  have hlow : ∀ w ∈ ball z d, ∀ t : ℝ, d ≤ ‖w - (t : ℂ)‖ := fun w hw t =>
    (hball w hw).trans norm_sub_ofReal_ge
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ)))
    (F' := fun (w : ℂ) (t : ℝ) => -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t : ℂ)) ^ 2))
    (bound := fun t => Real.pi⁻¹ * |g t| / d ^ 2) (s := ball z d) (ball_mem_nhds z hdpos)
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun w => ?_
    exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (w - (t :
        ℂ))).aestronglyMeasurable
  · -- integrable at z
    refine Integrable.mono' ((hg.norm.const_mul (Real.pi⁻¹)).div_const d) ?_ ?_
    · exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t :
        ℂ))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have h1 := hlow z (mem_ball_self hdpos) t
      have h2 : 0 < ‖z - (t : ℂ)‖ := lt_of_lt_of_le hdpos h1
      rw [norm_div, norm_mul, norm_mul]
      simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [div_le_div_iff₀ h2 hdpos]
      gcongr
  · exact (by fun_prop : Measurable fun t : ℝ => -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t :
      ℂ)) ^ 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun t w hw => ?_
    have h1 := hlow w hw t
    have h2 : 0 < ‖w - (t : ℂ)‖ := lt_of_lt_of_le hdpos h1
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow]
    simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
        abs_of_pos Real.pi_pos]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    gcongr
  · exact (hg.norm.const_mul (Real.pi⁻¹)).div_const _
  · refine Eventually.of_forall fun t w hw => ?_
    have h1 := hlow w hw t
    have h2 : w - (t : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hdpos h1)
    have := (hasDerivAt_const w (((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)))).div ((hasDerivAt_id
        w).sub_const (t : ℂ)) h2
    simp only [Pi.div_def, id] at this
    exact this.congr_deriv (by simp [neg_div])

theorem integrable_cauchy_integrand {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t : ℂ))) := by
  refine Integrable.mono' ((hg.norm.const_mul (Real.pi⁻¹)).div_const z.im) ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => ((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (z - (t :
      ℂ))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    have h1 : z.im ≤ ‖z - (t : ℂ)‖ := by
      have := norm_sub_ofReal_ge (w := z) (t := t)
      rwa [abs_of_pos hz] at this
    rw [norm_div, norm_mul, norm_mul]
    simp only [norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_inv,
      abs_of_pos Real.pi_pos]
    rw [div_le_div_iff₀ (lt_of_lt_of_le hz h1) hz]
    gcongr

theorem re_cauchyTr_eq {g : ℝ → ℝ} (hg : Integrable g) (hgm : Continuous g) {z : ℂ} (hz : 0 < z.im)
    :
    (cauchyTr g z).re = poissonExt g z := by
  rw [poissonExt_eq_kernel g z hz, cauchyTr]
  have := integral_re (𝕜 := ℂ) (integrable_cauchy_integrand hg hgm hz)
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [Complex.div_re]
  have : Complex.normSq (z - (t : ℂ)) = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [this]
  simp [mul_comm]
  ring

theorem harmonicOnNhd_poissonExt {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    HarmonicOnNhd (poissonExt g) {z : ℂ | 0 < z.im} := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hs
  intro z hz
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ (cauchyTr g) {z : ℂ | 0 < z.im} := fun w hw =>
    (hasDerivAt_cauchyTr hgi hg hw).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (cauchyTr g) z := hdiff.analyticAt (hopen.mem_nhds hz)
  have h1 := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact re_cauchyTr_eq hgi hg hw

theorem norm_fderiv_poissonExt_le {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (poissonExt g) (I * y)‖ ≤ Real.pi⁻¹ * ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hs
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz : 0 < (I * (y : ℂ)).im := by simpa using hy
  have heq : poissonExt g =ᶠ[𝓝 (I * (y : ℂ))] fun w => (cauchyTr g w).re := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (re_cauchyTr_eq hgi hg hw).symm
  have hd := hasDerivAt_cauchyTr hgi hg hz
  rw [heq.fderiv_eq, norm_fderiv_re_eq_norm_deriv _ _ hd.differentiableAt, hd.deriv]
  calc ‖∫ t : ℝ, -(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (I * (y : ℂ) - (t : ℂ)) ^ 2)‖
      ≤ ∫ t : ℝ, ‖-(((Real.pi⁻¹ : ℂ) * I * (g t : ℂ)) / (I * (y : ℂ) - (t : ℂ)) ^ 2)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, Real.pi⁻¹ * (|g t| / (t ^ 2 + y ^ 2)) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        have hn : ‖I * (y : ℂ) - (t : ℂ)‖ ^ 2 = t ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, hn]
        simp [abs_of_pos Real.pi_pos, mul_div_assoc]
    _ = Real.pi⁻¹ * ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) := integral_const_mul _ _

@[expose] noncomputable def rpowKernelConst (ξ : ℝ) : ℝ := ∫ s : ℝ, |s| ^ ξ / (1 + s ^ 2)

theorem integrable_rpow_div_one_add_sq {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun s : ℝ => |s| ^ ξ / (1 + s ^ 2)) := by
  have hr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < 2 - ξ := by simp; linarith [hξ.2]
  refine Integrable.mono' ((integrable_one_add_norm (μ := volume) hr).const_mul 2) ?_ ?_
  · exact (((Real.continuous_rpow_const hξ.1.le).comp continuous_abs).div (by fun_prop)
      (fun s => by positivity)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    have h1 : (1 + ‖s‖) ^ (-(2 - ξ)) = (1 + |s|) ^ ξ / (1 + |s|) ^ 2 := by
      rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_sub (by positivity)]
      simp only [Real.rpow_two]
      field_simp
    rw [h1, Real.norm_of_nonneg (by positivity)]
    have h2 : |s| ^ ξ ≤ (1 + |s|) ^ ξ := Real.rpow_le_rpow (abs_nonneg s) (by linarith) hξ.1.le
    have h3 : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by
      nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    rw [div_le_iff₀ (by positivity)]
    calc |s| ^ ξ ≤ (1 + |s|) ^ ξ := h2
      _ = (1 + |s|) ^ ξ / (1 + |s|) ^ 2 * (1 + |s|) ^ 2 := by field_simp
      _ ≤ (1 + |s|) ^ ξ / (1 + |s|) ^ 2 * (2 * (1 + s ^ 2)) := by gcongr
      _ = 2 * ((1 + |s|) ^ ξ / (1 + |s|) ^ 2) * (1 + s ^ 2) := by ring

theorem integral_rpow_div_sq_add {ξ : ℝ} (_hξ : ξ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, |t| ^ ξ / (t ^ 2 + y ^ 2) = y ^ (ξ - 1) * rpowKernelConst ξ := by
  have h := Measure.integral_comp_mul_left (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) y
  have h2 : ∀ s : ℝ, |y * s| ^ ξ / ((y * s) ^ 2 + y ^ 2) = y ^ (ξ - 2) * (|s| ^ ξ / (1 + s ^ 2)) :=
      by
    intro s
    rw [abs_mul, abs_of_pos hy, Real.mul_rpow hy.le (abs_nonneg s), Real.rpow_sub hy]
    have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
    rw [this]
    simp only [Real.rpow_two]
    field_simp
  simp_rw [h2] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hy), smul_eq_mul] at h
  have h3 : ∫ t : ℝ, |t| ^ ξ / (t ^ 2 + y ^ 2) = y * (y ^ (ξ - 2) * rpowKernelConst ξ) := by
    rw [rpowKernelConst]
    have := h
    field_simp at this ⊢
    linarith
  rw [h3, show ξ - 1 = (ξ - 2) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  ring

end BipolarUniversality.Harmonic
