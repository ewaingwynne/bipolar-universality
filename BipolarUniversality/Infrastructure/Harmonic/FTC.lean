module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Fundamental-theorem-of-calculus step along the imaginary axis

If `U : ℂ → ℝ` is differentiable on the open segment `{i s | 0 < s < r₀}`, tends to `0` along the
imaginary axis at `0`, and has gradient of size at most `C s ^ (ξ - 1)` at `i s`, then
`|U (i y)| ≤ C y ^ ξ / ξ`. This is the integration step of Lemmas 5.8 and 6.10 of the source paper.
-/

public section

open Complex Set Filter Topology

namespace BipolarUniversality.Harmonic

/-- Derivative of `s ↦ U (I * s)` along the imaginary axis. -/
theorem hasDerivAt_comp_imaginary_axis {U : ℂ → ℝ} {s : ℝ} (hd : DifferentiableAt ℝ U (I * s)) :
    HasDerivAt (fun t : ℝ => U (I * (t : ℂ))) (fderiv ℝ U (I * s) I) s := by
  have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul I)
  exact hd.hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative along the imaginary axis is bounded by the norm of the Fréchet derivative. -/
theorem abs_fderiv_imaginary_axis_le (U : ℂ → ℝ) (z : ℂ) : |fderiv ℝ U z I| ≤ ‖fderiv ℝ U z‖ := by
  have := (fderiv ℝ U z).le_opNorm I
  simpa [Real.norm_eq_abs] using this

/-- FTC step: a gradient bound `‖∇U (i s)‖ ≤ C s ^ (ξ - 1)` on the imaginary segment, together with
`U (i s) → 0` as `s → 0+`, gives `|U (i y)| ≤ C y ^ ξ / ξ`. -/
theorem abs_le_of_norm_fderiv_le_rpow {U : ℂ → ℝ} {r₀ C ξ : ℝ} (hr₀ : 0 < r₀) (hξ : 0 < ξ)
    (hd : ∀ s ∈ Ioo 0 r₀, DifferentiableAt ℝ U (I * s))
    (hg : ∀ s ∈ Ioo 0 r₀, ‖fderiv ℝ U (I * s)‖ ≤ C * s ^ (ξ - 1))
    (h0 : Tendsto (fun s : ℝ => U (I * (s : ℂ))) (𝓝[>] 0) (𝓝 0))
    {y : ℝ} (hy : y ∈ Ioo 0 r₀) : |U (I * y)| ≤ C * y ^ ξ / ξ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hg (r₀ / 2) ⟨by positivity, by linarith⟩)
    have hp : 0 < (r₀ / 2) ^ (ξ - 1) := Real.rpow_pos_of_pos (by positivity) _
    exact nonneg_of_mul_nonneg_left this hp
  have key : ∀ a ∈ Ioo 0 y, |U (I * y)| ≤ |U (I * a)| + C * y ^ ξ / ξ := by
    intro a ha
    have hay : a ≤ y := ha.2.le
    have hsub : Icc a y ⊆ Ioo 0 r₀ := fun s hs => ⟨ha.1.trans_le hs.1, lt_of_le_of_lt hs.2 hy.2⟩
    let f : ℝ → ℝ := fun s => U (I * (s : ℂ)) - U (I * (a : ℂ))
    let B : ℝ → ℝ := fun s => C * (s ^ ξ - a ^ ξ) / ξ
    have hf' : ∀ s ∈ Icc a y, HasDerivAt f (fderiv ℝ U (I * s) I) s := fun s hs =>
      (hasDerivAt_comp_imaginary_axis (hd s (hsub hs))).sub_const _
    have hB' : ∀ s ∈ Icc a y, HasDerivAt B (C * s ^ (ξ - 1)) s := by
      intro s hs
      have hs0 : 0 < s := (hsub hs).1
      have h0' := Real.hasDerivAt_rpow_const (p := ξ) (Or.inl hs0.ne')
      have h := ((h0'.sub_const (a ^ ξ)).const_mul C).div_const ξ
      convert h using 1
      field_simp
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := a) (b := y)
      (f' := fun s => fderiv ℝ U (I * s) I) (B := B) (B' := fun s => C * s ^ (ξ - 1))
      (fun s hs => (hf' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [f, B]) (fun s hs => (hB' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hB' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => by
        have hs' : s ∈ Ioo 0 r₀ := hsub (Ico_subset_Icc_self hs)
        exact (Real.norm_eq_abs _ ▸ abs_fderiv_imaginary_axis_le U _).trans (hg s hs'))
      (x := y) ⟨hay, le_rfl⟩
    have h2 : |U (I * y) - U (I * a)| ≤ C * (y ^ ξ - a ^ ξ) / ξ := by
      simpa [f, B] using hmain
    have h3 : 0 ≤ C * a ^ ξ / ξ := by
      have : 0 ≤ a ^ ξ := Real.rpow_nonneg ha.1.le _
      positivity
    have h4 : C * (y ^ ξ - a ^ ξ) / ξ = C * y ^ ξ / ξ - C * a ^ ξ / ξ := by ring
    have h5 : |U (I * y)| ≤ |U (I * y) - U (I * a)| + |U (I * a)| := by
      simpa using abs_add_le (U (I * y) - U (I * a)) (U (I * a))
    linarith
  have hlim : Tendsto (fun a : ℝ => |U (I * (a : ℂ))| + C * y ^ ξ / ξ) (𝓝[>] 0)
      (𝓝 (|0| + C * y ^ ξ / ξ)) := (h0.abs).add_const _
  refine ge_of_tendsto hlim ?_ |>.trans_eq (by simp)
  filter_upwards [Ioo_mem_nhdsGT hy.1] with a ha using key a ha

end BipolarUniversality.Harmonic
