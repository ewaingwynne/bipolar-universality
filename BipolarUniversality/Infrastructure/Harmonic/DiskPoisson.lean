module

public import BipolarUniversality.Infrastructure.Harmonic.Gradient
public import BipolarUniversality.Infrastructure.Harmonic.MaxPrinciple
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Disc Poisson integral, boundary continuity, harmonicity and interior gradient estimate.

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

@[expose] noncomputable def diskPoisson (c : ℂ) (ρ : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel c w • g) c ρ

theorem continuousOn_poissonKernel_sphere {c w : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) :
    ContinuousOn (fun z => poissonKernel c w z) (sphere c ρ) := by
  simp only [poissonKernel_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz
  have hzw : z ≠ w := by
    rintro rfl; linarith
  have : z - c - (w - c) = z - w := by ring
  rw [this]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw))

theorem poissonKernel_nonneg_sphere {c w z : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) (hz : z ∈ sphere c ρ) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz
  refine div_nonneg ?_ (by positivity)
  rw [hz]
  nlinarith [norm_nonneg (w - c)]

theorem circleAverage_poissonKernel {c w : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) :
    Real.circleAverage (fun z => poissonKernel c w z) c ρ = 1 := by
  have := (harmonicOnNhd_const (E := ℂ) (s := closedBall c ρ) (1 :
      ℝ)).circleAverage_poissonKernel_smul hw
  simpa [Pi.smul_def, Pi.mul_def] using this

theorem poissonKernel_le_sphere {c w z z₀ : ℂ} {ρ δ η : ℝ} (hρ : 0 < ρ) (hw : w ∈ ball c ρ)
    (hz : z ∈ sphere c ρ) (hz₀ : z₀ ∈ sphere c ρ) (hδ : 0 < δ) (hη : η ≤ δ / 2)
    (hwz₀ : dist w z₀ < η) (hzz₀ : δ ≤ dist z z₀) :
    poissonKernel c w z ≤ 8 * ρ * η / δ ^ 2 := by
  rw [poissonKernel_def]
  rw [mem_ball_iff_norm] at hw
  rw [mem_sphere_iff_norm] at hz hz₀
  have hden : δ / 2 ≤ ‖z - c - (w - c)‖ := by
    have h1 : ‖z - c - (w - c)‖ = ‖z - w‖ := by congr 1; ring
    rw [h1]
    have h2 : dist z z₀ ≤ dist z w + dist w z₀ := dist_triangle _ _ _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h2
    rw [dist_eq_norm] at hzz₀ hwz₀
    linarith [norm_sub_rev z w]
  have hnum : ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * ρ * η := by
    rw [hz]
    have h3 : ρ - ‖w - c‖ ≤ ‖w - z₀‖ := by
      have : ‖z₀ - c‖ ≤ ‖z₀ - w‖ + ‖w - c‖ := by
        calc ‖z₀ - c‖ = ‖(z₀ - w) + (w - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ w] at this
      linarith
    rw [dist_eq_norm] at hwz₀
    nlinarith [norm_nonneg (w - c)]
  have hden2 : (δ / 2) ^ 2 ≤ ‖z - c - (w - c)‖ ^ 2 := by gcongr
  have hpos : 0 < (δ / 2) ^ 2 := by positivity
  calc (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖z - c - (w - c)‖ ^ 2
      ≤ (2 * ρ * η) / (δ / 2) ^ 2 := by
        have hη0 : 0 ≤ η := by
          have := dist_nonneg (x := w) (y := z₀); linarith
        apply div_le_div₀ (by positivity) hnum hpos hden2
    _ = 8 * ρ * η / δ ^ 2 := by field_simp; ring

theorem tendsto_diskPoisson {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c ρ)) {z₀ : ℂ} (hz₀ : z₀ ∈ sphere c ρ) :
    Tendsto (diskPoisson c ρ g) (𝓝[ball c ρ] z₀) (𝓝 (g z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ hz₀)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg z₀ hz₀) (ε / 2) (by positivity)
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / (64 * ρ * (M + 1))) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηε : η ≤ ε * δ ^ 2 / (64 * ρ * (M + 1)) := min_le_right _ _
  have hmem : ball c ρ ∩ ball z₀ η ∈ 𝓝[ball c ρ] z₀ := by
    refine inter_mem self_mem_nhdsWithin ?_
    exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hηpos)
  filter_upwards [hmem] with w hw
  obtain ⟨hwb, hwz⟩ := hw
  rw [mem_ball] at hwz
  rw [Real.dist_eq]
  set K : ℂ → ℝ := fun z => poissonKernel c w z with hK
  have hKc : ContinuousOn K (sphere c ρ) := continuousOn_poissonKernel_sphere hwb
  have hKnn : ∀ z ∈ sphere c |ρ|, 0 ≤ K z := by
    rw [abs_of_pos hρ]; exact fun z hz => poissonKernel_nonneg_sphere hwb hz
  have hKavg := circleAverage_poissonKernel hwb
  have hKi : CircleIntegrable K c ρ := hKc.circleIntegrable hρ.le
  have hKg : CircleIntegrable (fun z => K z * g z) c ρ := (hKc.mul hg).circleIntegrable hρ.le
  have hcongr : diskPoisson c ρ g w - g z₀ = Real.circleAverage (fun z => K z * (g z - g z₀)) c ρ
      := by
    have h1 : (fun z => K z * (g z - g z₀)) = (fun z => K z * g z) - (g z₀) • K := by
      funext z; simp [mul_sub, mul_comm]
    rw [h1, Real.circleAverage_sub hKg ((hKc.const_smul (g z₀)).circleIntegrable hρ.le),
        Real.circleAverage_smul]
    simp only [diskPoisson, hK]
    rw [show (fun z => poissonKernel c w z) = poissonKernel c w from rfl, hKavg]
    simp only [smul_eq_mul, mul_one]
    rfl
  set B : ℝ := 16 * M * ρ * η / δ ^ 2 with hB
  have hBnn : 0 ≤ B := by positivity
  have hpt : ∀ z ∈ sphere c |ρ|, |K z * (g z - g z₀)| ≤ ε / 2 * K z + B := by
    intro z hz
    rw [abs_of_pos hρ] at hz
    rw [abs_mul, abs_of_nonneg (hKnn z (by rwa [abs_of_pos hρ]))]
    by_cases hzz : dist z z₀ < δ
    · have := hδg hz hzz
      rw [Real.dist_eq] at this
      nlinarith [hKnn z (by rwa [abs_of_pos hρ])]
    · rw [not_lt] at hzz
      have hk := poissonKernel_le_sphere hρ hwb hz hz₀ hδ hηδ hwz hzz
      have hgd : |g z - g z₀| ≤ 2 * M := by
        have := hM z hz; have := hM z₀ hz₀
        rw [Real.norm_eq_abs] at *
        calc |g z - g z₀| ≤ |g z| + |g z₀| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      have : K z * |g z - g z₀| ≤ 8 * ρ * η / δ ^ 2 * (2 * M) := by
        apply mul_le_mul hk hgd (abs_nonneg _) (by positivity)
      have hBeq : 8 * ρ * η / δ ^ 2 * (2 * M) = B := by rw [hB]; ring
      nlinarith [hKnn z (by rwa [abs_of_pos hρ]), hε]
  have hint1 : CircleIntegrable (fun z => |K z * (g z - g z₀)|) c ρ := by
    refine ContinuousOn.circleIntegrable hρ.le ?_
    exact (hKc.mul (hg.sub continuousOn_const)).abs
  have hint2 : CircleIntegrable (fun z => ε / 2 * K z + B) c ρ :=
    ((hKc.const_smul (ε / 2)).circleIntegrable hρ.le).add (circleIntegrable_const B c ρ)
  have hle : Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ ≤ ε / 2 + B := by
    calc Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ
        ≤ Real.circleAverage (fun z => ε / 2 * K z + B) c ρ :=
          Real.circleAverage_mono hint1 hint2 hpt
      _ = ε / 2 + B := by
          have hadd := Real.circleAverage_add (f₁ := fun z => ε / 2 * K z) (f₂ := fun _ => B)
            ((hKc.const_smul (ε / 2)).circleIntegrable hρ.le) (circleIntegrable_const B c ρ)
          simp only [Pi.add_def] at hadd
          rw [hadd, Real.circleAverage_const]
          have : Real.circleAverage (fun z => ε / 2 * K z) c ρ = ε / 2 := by
            have := Real.circleAverage_smul (f := K) (c := c) (R := ρ) (a := ε / 2)
            simp only [Pi.smul_def, smul_eq_mul] at this
            rw [this, hKavg, mul_one]
          rw [this]
  have hBlt : B < ε / 2 := by
    calc B = 16 * M * ρ / δ ^ 2 * η := by rw [hB]; ring
      _ ≤ 16 * M * ρ / δ ^ 2 * (ε * δ ^ 2 / (64 * ρ * (M + 1))) := by gcongr
      _ = ε / 4 * (M / (M + 1)) := by field_simp; ring
      _ < ε / 2 := by
        have : M / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
  rw [hcongr]
  calc |Real.circleAverage (fun z => K z * (g z - g z₀)) c ρ|
      ≤ Real.circleAverage (fun z => |K z * (g z - g z₀)|) c ρ := by
        have := Real.abs_circleAverage_le_circleAverage_abs (f := fun z => K z * (g z - g z₀)) (c
            := c) (R := ρ)
        simpa [Pi.abs_def] using this
    _ < ε := by linarith

theorem circleAverage_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (c : ℂ) (ρ : ℝ) :
    Real.circleAverage f c ρ = Real.circleAverage (fun ζ => f (c + ζ)) 0 ρ := by
  simp [Real.circleAverage_def, circleMap]

theorem harmonicOnNhd_diskPoisson {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c ρ)) : HarmonicOnNhd (diskPoisson c ρ g) (ball c ρ) := by
  set g0 : ℂ → ℝ := fun ζ => g (c + ζ) with hg0
  have hg0c : ContinuousOn g0 (sphere 0 |ρ|) := by
    refine hg.comp (by fun_prop) ?_
    intro ζ hζ
    rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
    simp [mem_sphere_iff_norm, hζ]
  have hgi : CircleIntegrable g0 0 ρ := hg0c.circleIntegrable'
  set F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g0 ζ : ℂ)) 0
      ρ with hF
  have hFan : AnalyticOnNhd ℂ F (sphere (0 : ℂ) |ρ|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul
      ((Complex.continuous_ofReal.comp_continuousOn hg0c).circleIntegrable')
  intro w hw
  set w' : ℂ := w - c with hw'
  have hw'ball : w' ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hw; exact hw
  have hnot : w' ∈ (sphere (0 : ℂ) |ρ|)ᶜ := by
    rw [mem_ball_zero_iff] at hw'ball
    simp [abs_of_pos hρ, hw'ball.ne]
  have han : AnalyticAt ℂ (fun v => F (v - c)) w := by
    refine (hFan w' hnot).comp (f := fun v : ℂ => v - c) ?_
    exact (analyticAt_id.sub analyticAt_const)
  have hre := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 hre
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  have hv' : v - c ∉ sphere (0 : ℂ) |ρ| := by
    rw [mem_ball, dist_eq_norm] at hv
    simp [abs_of_pos hρ, hv.ne]
  change (F (v - c)).re = diskPoisson c ρ g v
  rw [hF]
  simp only
  rw [re_circleAverage_herglotzRieszKernel_smul hgi hv', diskPoisson,
    poissonKernel_eq_re_herglotzRieszKernel,
    circleAverage_translate (re ∘ herglotzRieszKernel c v • g) c ρ]
  congr 1
  funext ζ
  simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, hg0]
  rw [add_comm c ζ, herglotzRieszKernel_add_const]

theorem norm_fderiv_le_of_harmonic {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (closedBall c ρ)) {M : ℝ} (hM : ∀ z ∈ sphere c ρ, |u z| ≤ M) :
    ‖fderiv ℝ u c‖ ≤ 2 * M / ρ := by
  set g : ℂ → ℝ := fun ζ => u (c + ζ) with hg
  have hgc : ContinuousOn g (sphere 0 |ρ|) := by
    have : ContinuousOn u (closedBall c ρ) := hu.continuousOn
    refine this.comp (by fun_prop) ?_
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm, abs_of_pos hρ] at hζ
    simp [hζ]
  have hgi : CircleIntegrable g 0 ρ := hgc.circleIntegrable'
  set F : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 ρ
      with hF
  have h0 : (0 : ℂ) ∉ sphere 0 |ρ| := by simp [abs_of_pos hρ, hρ.ne]
  have hgiC : CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 ρ :=
    (Complex.continuous_ofReal.comp_continuousOn hgc).circleIntegrable'
  have hderiv := hasDerivAt_circleAverage_herglotzRieszKernel_smul (f := fun ζ => (g ζ : ℂ)) (R :=
      ρ) (w := 0) hgiC h0
  -- real part identity on the ball
  have hre : ∀ w ∈ ball (0 : ℂ) ρ, (F w).re = g w := by
    intro w hw
    have hw' : w ∉ sphere (0 : ℂ) |ρ| := by
      rw [mem_ball_zero_iff] at hw
      simp [abs_of_pos hρ, hw.ne]
    rw [hF]
    simp only
    rw [re_circleAverage_herglotzRieszKernel_smul hgi hw']
    have hP := hu.circleAverage_re_herglotzRieszKernel_smul (c := c) (w := c + w) (R := ρ)
      (by simpa [mem_ball_iff_norm] using hw)
    rw [circleAverage_translate] at hP
    have hfun : (fun ζ => (re ∘ herglotzRieszKernel c (c + w) • u) (c + ζ))
        = (re ∘ herglotzRieszKernel 0 w • g) := by
      funext ζ
      simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, hg]
      rw [add_comm c ζ, herglotzRieszKernel_add_const]
      simp
    rw [hfun] at hP
    rw [hP]
  -- derivative
  have hFd : HasDerivAt F (Real.circleAverage (fun ζ => (2 * ζ / (ζ - 0) ^ 2) • (g ζ : ℂ)) 0 ρ) 0
      := hderiv
  have heq : (fun w => u (c + w)) =ᶠ[𝓝 0] fun w => (F w).re := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw
    exact (hre w hw).symm
  have hd1 : ‖fderiv ℝ (fun w => u (c + w)) 0‖ = ‖deriv F 0‖ := by
    rw [heq.fderiv_eq, norm_fderiv_re_eq_norm_deriv F 0 hFd.differentiableAt]
  have hd2 : fderiv ℝ (fun w => u (c + w)) 0 = fderiv ℝ u c := by
    simpa using fderiv_comp_add_left (f := u) (x := (0:ℂ)) c
  rw [← hd2, hd1, hFd.deriv]
  -- bound on the derivative
  have hbound : ‖Real.circleAverage (fun ζ => (2 * ζ / (ζ - 0) ^ 2) • (g ζ : ℂ)) 0 ρ‖ ≤ 2 * M / ρ
      := by
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · refine ContinuousOn.circleIntegrable' ?_
      have hne : ∀ ζ ∈ sphere (0 : ℂ) |ρ|, ζ - 0 ≠ 0 := by
        intro ζ hζ
        rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
        rw [sub_zero]; intro h; rw [h] at hζ; simp at hζ; linarith
      have h1 : ContinuousOn (fun ζ : ℂ => 2 * ζ / (ζ - 0) ^ 2) (sphere (0 : ℂ) |ρ|) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) (fun ζ hζ => pow_ne_zero 2 (hne ζ hζ))
      exact (h1.smul (Complex.continuous_ofReal.comp_continuousOn hgc)).norm
    · intro ζ hζ
      rw [abs_of_pos hρ, mem_sphere_zero_iff_norm] at hζ
      have hgM : |g ζ| ≤ M := by
        apply hM; simp [mem_sphere_iff_norm, hζ]
      rw [norm_smul, norm_div, norm_mul, norm_pow, sub_zero, hζ]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]
      calc 2 * ρ / ρ ^ 2 * |g ζ| ≤ 2 * ρ / ρ ^ 2 * M := by gcongr
        _ = 2 * M / ρ := by field_simp
  exact hbound

end BipolarUniversality.Harmonic
