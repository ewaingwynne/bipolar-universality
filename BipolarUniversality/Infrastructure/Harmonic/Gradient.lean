module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Complex gradient of a real function and the Cauchy-Riemann identities.

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

@[expose] noncomputable def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 : ℂ) - I * (fderiv ℝ f z I : ℂ)

theorem re_gradC_mul (f : ℂ → ℝ) (z v : ℂ) : (gradC f z * v).re = fderiv ℝ f z v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by apply Complex.ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [gradC, Complex.mul_re, Complex.mul_im]
  ring

theorem norm_gradC (f : ℂ → ℝ) (z : ℂ) : ‖gradC f z‖ = ‖fderiv ℝ f z‖ := by
  apply le_antisymm
  · by_cases h : gradC f z = 0
    · simp [h]
    have h1 := re_gradC_mul f z (conj (gradC f z))
    have h2 : (gradC f z * conj (gradC f z)).re = ‖gradC f z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have h3 := (fderiv ℝ f z).le_opNorm (conj (gradC f z))
    rw [Complex.norm_conj, ← h1, h2, Real.norm_of_nonneg (by positivity)] at h3
    have hpos : 0 < ‖gradC f z‖ := norm_pos_iff.2 h
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [← re_gradC_mul]
    calc ‖(gradC f z * v).re‖ ≤ ‖gradC f z * v‖ := Complex.abs_re_le_norm _
      _ = ‖gradC f z‖ * ‖v‖ := norm_mul _ _

theorem fderiv_re_comp (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) (v : ℂ) :
    fderiv ℝ (fun w => (T w).re) z v = (deriv T z * v).re := by
  have h : HasFDerivAt (fun w => (T w).re) (Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z))))
          z :=
    Complex.reCLM.hasFDerivAt.comp z (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [mul_comm]

theorem fderiv_im_comp (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) (v : ℂ) :
    fderiv ℝ (fun w => (T w).im) z v = (deriv T z * v).im := by
  have h : HasFDerivAt (fun w => (T w).im) (Complex.imCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z))))
          z :=
    Complex.imCLM.hasFDerivAt.comp z (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp [mul_comm]

theorem gradC_re (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    gradC (fun w => (T w).re) z = deriv T z := by
  apply Complex.ext <;> simp [gradC, fderiv_re_comp T z hT, Complex.mul_re, Complex.mul_im]

theorem gradC_im (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    gradC (fun w => (T w).im) z = -I * deriv T z := by
  apply Complex.ext <;> simp [gradC, fderiv_im_comp T z hT, Complex.mul_re, Complex.mul_im]

theorem norm_fderiv_re_eq_norm_deriv (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖deriv T z‖ := by
  rw [← norm_gradC, gradC_re T z hT]

theorem norm_fderiv_im_eq_norm_deriv (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).im) z‖ = ‖deriv T z‖ := by
  rw [← norm_gradC, gradC_im T z hT]; simp

theorem norm_fderiv_re_eq_norm_fderiv_im (T : ℂ → ℂ) (z : ℂ) (hT : DifferentiableAt ℂ T z) :
    ‖fderiv ℝ (fun w => (T w).re) z‖ = ‖fderiv ℝ (fun w => (T w).im) z‖ := by
  rw [norm_fderiv_re_eq_norm_deriv T z hT, norm_fderiv_im_eq_norm_deriv T z hT]

theorem continuousAt_gradC {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) : ContinuousAt (gradC u) z
    := by
  have h1 : ContinuousAt (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuousAt
  unfold gradC
  have h2 : ContinuousAt (fun w => fderiv ℝ u w 1) z := h1.clm_apply continuousAt_const
  have h3 : ContinuousAt (fun w => fderiv ℝ u w I) z := h1.clm_apply continuousAt_const
  fun_prop

end BipolarUniversality.Harmonic
