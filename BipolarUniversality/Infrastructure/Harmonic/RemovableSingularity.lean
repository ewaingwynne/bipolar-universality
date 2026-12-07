module

public import BipolarUniversality.Infrastructure.Harmonic.DiskPoisson
public import BipolarUniversality.Infrastructure.Harmonic.Gradient
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removable singularity for harmonic functions with a little-o gradient

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

theorem re_circleIntegral_gradC {u : ℂ → ℝ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hu : HarmonicOnNhd u (sphere c s)) :
    (∮ z in C(c, s), gradC u z).re = 0 := by
  have hmem : ∀ θ : ℝ, circleMap c s θ ∈ sphere c s := fun θ => by
    simp [abs_of_pos hs]
  have hdiff : ∀ θ : ℝ, HasDerivAt (fun θ => u (circleMap c s θ))
      ((gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re) θ := by
    intro θ
    have h1 : DifferentiableAt ℝ u (circleMap c s θ) := (hu _ (hmem θ)).1.differentiableAt (by
        norm_num)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap c s θ)
    rw [re_gradC_mul, (hasDerivAt_circleMap c s θ).deriv]
    exact h2
  have hcontC : Continuous fun θ : ℝ => gradC u (circleMap c s θ) * deriv (circleMap c s) θ := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 : ContinuousAt (fun θ => gradC u (circleMap c s θ)) θ :=
      (continuousAt_gradC (hu _ (hmem θ)).1).comp (continuous_circleMap c s).continuousAt
    have h2 : Continuous fun θ : ℝ => deriv (circleMap c s) θ := by
      simp only [deriv_circleMap]; fun_prop
    exact h1.mul h2.continuousAt
  have hcont : Continuous fun θ : ℝ => (gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re :=
    Complex.continuous_re.comp hcontC
  have hint : IntervalIntegrable (fun θ : ℝ => (gradC u (circleMap c s θ) * deriv (circleMap c s)
      θ).re)
      volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hdiff θ) hint
  have hper : u (circleMap c s (2 * Real.pi)) = u (circleMap c s 0) := by
    have := periodic_circleMap c s 0
    rw [zero_add] at this
    rw [this]
  have hre : (∮ z in C(c, s), gradC u z).re = ∫ θ in (0:ℝ)..2 * Real.pi,
      (gradC u (circleMap c s θ) * deriv (circleMap c s) θ).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (hcontC.intervalIntegrable (μ := volume) 0
        (2 * Real.pi))
    simp only [Complex.reCLM_apply] at h
    rw [h]
    unfold circleIntegral
    simp only [smul_eq_mul]
    simp_rw [mul_comm]
  rw [hre, hftc, hper, sub_self]

theorem isLittleO_mul_gradC {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0}))
    (ho : u =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹) :
    (fun z : ℂ => z * gradC u z - 0 * gradC u 0) =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have h1 := (Asymptotics.isLittleO_iff.1 ho) hε8
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 h1
  -- z small
  have hsmall : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < min (2 * δ / 3) (2 * r / 3) := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have : (0:ℂ) ∈ ball (0:ℂ) (min (2 * δ / 3) (2 * r / 3)) := mem_ball_self (lt_min (by
        positivity) (by positivity))
    filter_upwards [isOpen_ball.mem_nhds this] with z hz using by simpa using hz
  filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz0
  have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzδ : ‖z‖ < 2 * δ / 3 := lt_of_lt_of_le hz (min_le_left _ _)
  have hzr : ‖z‖ < 2 * r / 3 := lt_of_lt_of_le hz (min_le_right _ _)
  set ρ : ℝ := ‖z‖ / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hcbsub : closedBall z ρ ⊆ ball 0 r \ {0} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < r := by linarith
    · intro h
      rw [mem_singleton_iff] at h
      rw [h, zero_sub, norm_neg] at hw
      linarith
  have hharm : HarmonicOnNhd u (closedBall z ρ) := hh.mono hcbsub
  have hM : ∀ w ∈ sphere z ρ, |u w| ≤ ε / 8 * (2 / ‖z‖) := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hw1 : ‖z‖ / 2 ≤ ‖w‖ := by
      have : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev] at this; linarith
    have hw2 : ‖w‖ < δ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ := by linarith
    have hwne : w ≠ 0 := by
      intro h; rw [h] at hw1; simp at hw1; linarith
    have := hδball (y := w) (by rw [dist_zero_right]; exact hw2) hwne
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹)] at this
    calc |u w| ≤ ε / 8 * ‖w‖⁻¹ := this
      _ ≤ ε / 8 * (2 / ‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ hε8.le
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hz0']
        linarith
  have hgrad := norm_fderiv_le_of_harmonic hρpos hharm hM
  simp only [zero_mul, sub_zero, norm_mul, norm_inv]
  rw [← norm_gradC] at hgrad
  calc ‖z‖ * ‖gradC u z‖ ≤ ‖z‖ * (2 * (ε / 8 * (2 / ‖z‖)) / ρ) := by gcongr
    _ = ε * ‖z‖⁻¹ := by rw [hρ]; field_simp; ring

theorem fderiv_one_eq_zero_of_real {r : ℝ} {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    {x : ℝ} (hx : x ≠ 0) (hxr : |x| < r) : fderiv ℝ u (x : ℂ) 1 = 0 := by
  have hmem : (x : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, by simpa using hx⟩
    simpa [mem_ball_zero_iff] using hxr
  have h1 : DifferentiableAt ℝ u (x : ℂ) := (hh _ hmem).1.differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h3 := h1.hasFDerivAt.comp_hasDerivAt x h2
  have h4 : (u ∘ fun t : ℝ => (t : ℂ)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {t : ℝ | t ≠ 0 ∧ |t| < r} :=
      (isOpen_ne).inter (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hx, hxr⟩] with t ht using h0 t ht.1 ht.2
  have h5 : HasDerivAt (u ∘ fun t : ℝ => (t : ℂ)) 0 x := (hasDerivAt_const x (0 :
      ℝ)).congr_of_eventuallyEq h4
  have := h3.unique h5
  simpa using this

theorem norm_fderiv_bdd_of_isLittleO {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    (ho : u =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ L : ℝ, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r' → ‖fderiv ℝ u z‖ ≤ L := by
  set f : ℂ → ℂ := fun z => z * gradC u z with hf
  have hdiff : DifferentiableOn ℂ f (ball 0 r \ {0}) := by
    intro z hz
    have := (HarmonicAt.differentiableAt_complex_partial (hh z hz))
    exact (differentiableAt_id.mul this).differentiableWithinAt
  have hlo : (fun z => f z - f 0) =o[𝓝[≠] 0] fun z : ℂ => (z - 0)⁻¹ := by
    simpa [hf] using isLittleO_mul_gradC hr hh ho
  have hupd := differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds (0 : ℂ) hr) hdiff hlo
  set c : ℂ := (𝓝[≠] (0:ℂ)).limUnder f with hc
  set h : ℂ → ℂ := Function.update f 0 c with hh_def
  have hlim : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 c) := by
    refine tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO ?_ hlo
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds (mem_ball_self
        hr)),
      self_mem_nhdsWithin] with z hz hz0
    exact (hdiff z ⟨hz, hz0⟩).differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩)
  -- real part of c vanishes
  have hre0 : c.re = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using (ne_of_gt hx)
    have h1 : Tendsto (fun x : ℝ => (f (x : ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 c.re) :=
      (Complex.continuous_re.tendsto c).comp (hlim.comp hT)
    have h2 : (fun x : ℝ => (f (x : ℂ)).re) =ᶠ[𝓝[>] (0:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hr, self_mem_nhdsWithin] with x hx hx0
      have hxpos : 0 < x := hx0
      have hxr : |x| < r := by rw [abs_of_pos hxpos]; exact hx.2
      have := re_gradC_mul u (x : ℂ) 1
      rw [mul_one] at this
      have hz : fderiv ℝ u (x : ℂ) 1 = 0 := fderiv_one_eq_zero_of_real hh h0 hxpos.ne' hxr
      simp only [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [this, hz, mul_zero]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)
  -- imaginary part of c vanishes (circulation)
  have him0 : c.im = 0 := by
    set s₀ : ℝ := r / 2 with hs₀
    have hs₀pos : 0 < s₀ := by positivity
    have hs₀r : s₀ < r := by linarith
    have hupd' : DifferentiableOn ℂ h (ball 0 r) := hupd
    have hcl : ContinuousOn h (closedBall 0 s₀) :=
      hupd'.continuousOn.mono ((closedBall_subset_ball hs₀r))
    have hcirc := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (R := s₀) (c := 0) (w := 0) (f := h) (s := ∅) countable_empty (mem_ball_self hs₀pos) hcl
      (fun x hx => (hupd'.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball hs₀r.le hx.1))))
    have hsph : EqOn (fun z => (z - 0)⁻¹ • h z) (fun z => gradC u z) (sphere 0 s₀) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro hzz; rw [hzz] at hz; simp at hz; linarith
      simp only [hh_def, Function.update_of_ne hz0, hf, sub_zero, smul_eq_mul]
      field_simp
    have hcirc2 : ∮ z in C(0, s₀), gradC u z = (2 * ↑Real.pi * I) • h 0 := by
      rw [← hcirc]
      exact (circleIntegral.integral_congr hs₀pos.le hsph).symm
    have hharm : HarmonicOnNhd u (sphere 0 s₀) := by
      refine hh.mono ?_
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; linarith
      · intro hzz; rw [mem_singleton_iff] at hzz; rw [hzz] at hz; simp at hz; linarith
    have hre := re_circleIntegral_gradC hs₀pos hharm
    rw [hcirc2] at hre
    simp only [hh_def, Function.update_self, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at hre
    have h2 : Real.pi * c.im = 0 := by
      ring_nf at hre
      linarith [hre]
    exact (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
  have hc0 : c = 0 := Complex.ext hre0 him0
  have hupd' : DifferentiableOn ℂ h (ball 0 r) := hupd
  have hcont : ContinuousAt (dslope h 0) 0 :=
    continuousAt_dslope_same.2 (hupd'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), ‖dslope h 0 z‖ < ‖dslope h 0 0‖ + 1 := by
    have := hcont.norm
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r₂ r, lt_min hr₂ hr, min_le_right _ _, ‖dslope h 0 0‖ + 1, ?_⟩
  intro z hz0 hz
  have hz0' : z ≠ 0 := norm_pos_iff.1 hz0
  have h1 : dslope h 0 z = gradC u z := by
    rw [dslope_of_ne _ hz0', slope_def_module]
    simp only [hh_def, Function.update_of_ne hz0', hf, hc0, Function.update_self, sub_zero,
        smul_eq_mul]
    field_simp
  rw [← norm_gradC, ← h1]
  refine (hball₂ (y := z) ?_).le
  rw [dist_zero_right]
  exact lt_of_lt_of_le hz (min_le_left _ _)

theorem tendsto_zero_of_norm_fderiv_bdd {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ}
    (hh : HarmonicOnNhd u (ball 0 r \ {0})) (h0 : ∀ x : ℝ, x ≠ 0 → |x| < r → u x = 0)
    (L : ℝ) (hL : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → ‖fderiv ℝ u z‖ ≤ L) :
    Tendsto u (𝓝[≠] 0) (𝓝 0) := by
  -- |u z| ≤ 2 |L| ‖z‖
  have key : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → |u z| ≤ 2 * |L| * ‖z‖ := by
    intro z hz0 hzr
    by_cases hneg : z.im = 0 ∧ z.re < 0
    · have hzreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hneg.1]
      have : |z.re| < r := by
        have : ‖z‖ = |z.re| := by rw [hzreal]; simp
        rw [← this]; exact hzr
      have hne : z.re ≠ 0 := hneg.2.ne
      have := h0 z.re hne this
      rw [← hzreal] at this
      rw [this]; simp only [abs_zero, ge_iff_le]; positivity
    · set a : ℂ := ((‖z‖ : ℝ) : ℂ) with ha
      have hanorm : ‖a‖ = ‖z‖ := by simp [ha]
      have hane : a ≠ 0 := by
        intro h; rw [h] at hanorm; simp at hanorm; linarith
      have hSsub : segment ℝ a z ⊆ closedBall 0 ‖z‖ :=
        (convex_closedBall (0 : ℂ) ‖z‖).segment_subset (by simp [hanorm]) (by simp)
      have hSmem : ∀ w ∈ segment ℝ a z, 0 < ‖w‖ ∧ ‖w‖ < r := by
        intro w hw
        refine ⟨norm_pos_iff.2 ?_, ?_⟩
        · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
          intro hw0
          have him' : t * z.im = 0 := by
            have := congrArg Complex.im hw0
            simpa [ha] using this
          have hre' : s * ‖z‖ + t * z.re = 0 := by
            have := congrArg Complex.re hw0
            simpa [ha] using this
          rcases mul_eq_zero.1 him' with ht0 | hzim
          · have hs1 : s = 1 := by linarith
            rw [ht0, hs1] at hre'
            linarith
          · have hzre : 0 ≤ z.re := by
              by_contra hlt
              exact hneg ⟨hzim, not_le.1 hlt⟩
            have hnz : ‖z‖ = z.re := by
              have : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzim]
              conv_lhs => rw [this]
              simp [abs_of_nonneg hzre]
            rw [hnz] at hre' hz0
            have : z.re = 0 := by nlinarith
            linarith
        · exact lt_of_le_of_lt (by simpa using mem_closedBall_zero_iff.1 (hSsub hw)) hzr
      have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u) (C := |L|)
        (s := segment ℝ a z) (x := a) (y := z)
        (fun w hw => (hh w ⟨mem_ball_zero_iff.2 (hSmem w hw).2, by
            intro hh0; rw [mem_singleton_iff] at hh0; have := (hSmem w hw).1; rw [hh0] at this;
                simp at this⟩).1.differentiableAt (by norm_num))
        (fun w hw => (hL w (hSmem w hw).1 (hSmem w hw).2).trans (le_abs_self L))
        (convex_segment a z) (left_mem_segment ℝ a z) (right_mem_segment ℝ a z)
      have hua : u a = 0 := by
        have := h0 ‖z‖ hz0.ne' (by rw [abs_of_pos hz0]; exact hzr)
        simpa [ha] using this
      rw [hua, sub_zero, Real.norm_eq_abs] at hbound
      calc |u z| ≤ |L| * ‖z - a‖ := by simpa using hbound
        _ ≤ |L| * (‖z‖ + ‖a‖) := by gcongr; exact norm_sub_le _ _
        _ = 2 * |L| * ‖z‖ := by rw [hanorm]; ring
  refine squeeze_zero_norm' (a := fun z : ℂ => 2 * |L| * ‖z‖) ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hr) : ball (0:ℂ) r ∈ 𝓝 0), self_mem_nhdsWithin] with z
          hz hz0
    rw [Real.norm_eq_abs]
    exact key z (norm_pos_iff.2 hz0) (by simpa using hz)
  · have : Tendsto (fun z : ℂ => 2 * |L| * ‖z‖) (𝓝 (0:ℂ)) (𝓝 (2 * |L| * ‖(0:ℂ)‖)) := by
      exact (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

end BipolarUniversality.Harmonic
