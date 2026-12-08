module

public import BipolarUniversality.Internal.Sec5.CoreHarm
public import BipolarUniversality.Infrastructure.Sec5Aux.ImagAxisLimit

/-!
# Lemma 5.8 (abstract form) and the logarithmic asymptotics (5.37)-(5.38)

Source: `paper.txt:L3254-L3340`, PDF pp. 52-53 (Lemma 5.8 and the beginning of the proof of Prop. 2.1).

By Cauchy-Riemann `‖∇U₁‖ = ‖∇V₁‖` on `D°`, so the gradient bound of Prop. 5.5 integrates along the imaginary
axis to a finite limit `c₁ = lim_{y↓0} U₁(iy)`.  Since `ε(iy), δ(iy) > 0`, (5.24), (5.25) read
`U₁(iy) = log (ε(iy) δ(iy)) - (2θ/π) log y` and `U₂(iy) = log (ε(iy)/δ(iy)) - log (σ_L/σ_R)`.
-/

public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic InnerProductSpace

namespace BipolarUniversality.Sec5

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem analyticAt_T1 (h : CoreHyp σL σR ρ η qG qH) (θ : ℝ) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im < 1) :
    AnalyticAt ℂ (T1 qG qH θ) z := by
  have a1 := analyticAt_log_eps h.hG0 h.hG1 h.hGs hz hz1
  have a2 := analyticAt_log_eps h.hH0 h.hH1 h.hHs hz hz1
  have a3 : AnalyticAt ℂ (fun w : ℂ => Complex.log (-I * w)) z :=
    AnalyticAt.clog (by fun_prop) (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hz)))
  unfold T1
  exact (a1.add a2).sub (analyticAt_const.mul a3)

/-- Cauchy-Riemann along the imaginary axis: `‖∇ Re T₁ (i s)‖ = ‖∇ V₁ (i s)‖`. -/
theorem norm_fderiv_re_T1 (h : CoreHyp σL σR ρ η qG qH) (θ : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ‖fderiv ℝ (fun w => (T1 qG qH θ w).re) (I * s)‖ = ‖gradient (S1 qG qH θ) (I * s)‖ := by
  have hz : 0 < (I * (s : ℂ)).im := by simpa using hs
  have hz1 : (I * (s : ℂ)).im < 1 := by simpa using hs1
  have hT : DifferentiableAt ℂ (T1 qG qH θ) (I * s) := (analyticAt_T1 h θ hz hz1).differentiableAt
  have hne : ∀ᶠ w in 𝓝 (I * (s : ℂ)), w ≠ 0 :=
    isOpen_ne.mem_nhds (fun h0 => by rw [h0] at hz; simp at hz)
  have hev : (fun w => (T1 qG qH θ w).im) =ᶠ[𝓝 (I * (s : ℂ))] S1 qG qH θ := by
    filter_upwards [hne] with w hw
    simp [S1, hw]
  have h1 : ‖gradient (S1 qG qH θ) (I * (s : ℂ))‖ = ‖fderiv ℝ (S1 qG qH θ) (I * (s : ℂ))‖ := by
    simp [gradient]
  rw [h1, ← hev.fderiv_eq]
  exact norm_fderiv_re_eq_norm_fderiv_im _ _ hT

theorem differentiableAt_re_T1 (h : CoreHyp σL σR ρ η qG qH) (θ : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    DifferentiableAt ℝ (fun w => (T1 qG qH θ w).re) (I * s) := by
  have hz : 0 < (I * (s : ℂ)).im := by simpa using hs
  have hz1 : (I * (s : ℂ)).im < 1 := by simpa using hs1
  have hT : DifferentiableAt ℂ (T1 qG qH θ) (I * s) := (analyticAt_T1 h θ hz hz1).differentiableAt
  exact (Complex.reCLM.differentiableAt).comp (I * (s : ℂ)) (hT.restrictScalars ℝ)

/-- Lemma 5.8, first half: `lim_{y ↓ 0} Re T₁(iy)` exists. -/
theorem exists_tendsto_re_T1 (h : CoreHyp σL σR ρ η qG qH) (θ : ℝ) {r₁ C : ℝ} (hr₁ : 0 < r₁)
    (hr₁' : r₁ ≤ 1 / 2)
    (hg : ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient (S1 qG qH θ) (I * y)‖ ≤ C * y ^ (η / 2 - 1)) :
    ∃ L : ℝ, Tendsto (fun y : ℝ => (T1 qG qH θ (I * y)).re) (𝓝[>] 0) (𝓝 L) := by
  have hξ : 0 < η / 2 := by have := h.hη0; positivity
  refine Sec5Aux.exists_tendsto_of_norm_fderiv_le_rpow (U := fun w => (T1 qG qH θ w).re) (C := C) hr₁ hξ
    (fun s hs => differentiableAt_re_T1 h θ hs.1 (hs.2.trans_le (hr₁'.trans (by norm_num)))) ?_
  intro s hs
  rw [norm_fderiv_re_T1 h θ hs.1 (hs.2.trans_le (hr₁'.trans (by norm_num)))]
  exact hg s hs.1 hs.2

theorem ofReal_mul_I_aux (y : ℝ) : -I * (I * (y : ℂ)) = (y : ℂ) := by
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem T1_re_imag (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    (T1 qG qH θ (I * y)).re = Real.log ‖lawDefect qG (I * y)‖ + Real.log ‖lawDefect qH (I * y)‖ -
      2 * θ / Real.pi * Real.log y := by
  simp only [T1, Complex.sub_re, Complex.add_re, Complex.log_re, Complex.re_ofReal_mul, ofReal_mul_I_aux,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]

theorem lawDefect_I_mul_eq (hq0 : ∀ k, 0 ≤ qG k) (hq1 : HasSum qG 1) (hs : ∀ k < 1, qG k = 0) {y : ℝ}
    (hy : 0 < y) : lawDefect qG (I * y) = ((‖lawDefect qG (I * y)‖ : ℝ) : ℂ) := by
  have him := eps_I_mul_im (q := qG) y
  have hre : 0 < (lawDefect qG (I * y)).re :=
    eps_re_pos hq0 hq1 hs (by simpa using hy)
  have hz : lawDefect qG (I * y) = (((lawDefect qG (I * y)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]

end BipolarUniversality.Sec5
