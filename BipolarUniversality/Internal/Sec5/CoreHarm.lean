module

public import BipolarUniversality.Internal.Sec5.Core
public import BipolarUniversality.Internal.Sec5.EpsAnalytic

/-!
# Propositions 5.5 and 5.6 (abstract form)

Source: `paper.txt:L3027-L3040` and `L3201-L3225`, PDF pp. 48, 51-52.

With `S₁ = V₁ = Im T₁` and `S₂ = U₂ = Re T₂` (value `0` at the origin) the hypotheses (i)-(iv) of
Proposition 5.7 are verified on `D⁺ = {0 ≤ Im z, 0 < |z| < r₀}`, and the providers `prop57_gradient`,
`prop57_extension` give the gradient bound `‖∇V₁(iy)‖ ≤ C y^{η/2-1}` (Prop. 5.5) and
`U₂(iy) → 0` (Prop. 5.6).
-/

public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic InnerProductSpace

namespace BipolarUniversality.Sec5

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem neg_I_mul_mem_slitPlane {r : ℝ} {z : ℂ} (hz : z ∈ halfDiskPunctured r) : -I * z ∈ slitPlane := by
  obtain ⟨him, hn0, -⟩ := hz
  rw [Complex.mem_slitPlane_iff]
  rcases him.eq_or_lt with h0 | hpos
  · right
    have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have : z.re ≠ 0 := by
      intro h; rw [hz', h] at hn0; simp at hn0
    simpa using this
  · left; simpa using hpos

theorem abs_S1_le (qG qH : ℤ → ℝ) (θ : ℝ) (z : ℂ) : |S1 qG qH θ z| ≤ 2 * Real.pi + 2 * |θ| := by
  have hpi := Real.pi_pos
  unfold S1
  split_ifs with h
  · simp; positivity
  · simp only [T1, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.im_ofReal_mul]
    have a1 := Complex.neg_pi_lt_log_im (lawDefect qG z)
    have a2 := Complex.log_im_le_pi (lawDefect qG z)
    have b1 := Complex.neg_pi_lt_log_im (lawDefect qH z)
    have b2 := Complex.log_im_le_pi (lawDefect qH z)
    have c1 := Complex.neg_pi_lt_log_im (-I * z)
    have c2 := Complex.log_im_le_pi (-I * z)
    simp only [Complex.log_im] at a1 a2 b1 b2 c1 c2
    have hθ : |2 * θ / Real.pi * (-I * z).arg| ≤ 2 * |θ| := by
      rw [abs_mul, abs_div, abs_of_pos hpi, abs_mul, abs_two]
      have : |(-I * z).arg| ≤ Real.pi := abs_le.2 ⟨c1.le, c2⟩
      calc 2 * |θ| / Real.pi * |(-I * z).arg| ≤ 2 * |θ| / Real.pi * Real.pi := by gcongr
        _ = 2 * |θ| := by field_simp
    have := abs_le.1 hθ
    rw [abs_le]; constructor <;> linarith

theorem core_analysis (h : CoreHyp σL σR ρ η qG qH) :
    ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
      (∀ t : ℝ, 0 < |t| → |t| < r₀ → lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0) ∧
      (∃ r₁ C : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < C ∧ ∀ y : ℝ, 0 < y → y < r₁ →
        ‖gradient (S1 qG qH lam.arg) (I * y)‖ ≤ C * y ^ (η / 2 - 1)) ∧
      Tendsto (fun y : ℝ => S2 qG qH (Real.log (σL / σR)) (I * y)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r₁, hr₁, lam, hlam, C, hC, hb⟩ := boundary_bounds h
  refine ⟨lam, hlam, min r₁ (1 / 2), lt_min hr₁ (by norm_num), min_le_right _ _, ?_⟩
  set r₀ := min r₁ (1 / 2) with hr₀
  have hr₀pos : 0 < r₀ := lt_min hr₁ (by norm_num)
  have hr₀r₁ : r₀ ≤ r₁ := min_le_left _ _
  have hr₀h : r₀ ≤ 1 / 2 := min_le_right _ _
  have hb' : ∀ t : ℝ, 0 < |t| → |t| < r₀ →
      lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
      |(T1 qG qH lam.arg t).im| ≤ C * |t| ^ (η / 2) ∧
      |(T2 qG qH (Real.log (σL / σR)) t).re| ≤ C * |t| ^ (η / 2) := fun t h0 h1 =>
    hb t h0 (h1.trans_le hr₀r₁)
  have hzG : ∀ t : ℝ, 0 < |t| → |t| < r₀ → lawDefect qG t ≠ 0 := fun t h0 h1 => (hb' t h0 h1).1
  have hzH : ∀ t : ℝ, 0 < |t| → |t| < r₀ → lawDefect qH t ≠ 0 := fun t h0 h1 => (hb' t h0 h1).2.1
  refine ⟨fun t h0 h1 => ⟨hzG t h0 h1, hzH t h0 h1⟩, ?_⟩
  set θ := lam.arg with hθ
  set c := Real.log (σL / σR) with hc
  have hDsub : halfDiskPunctured r₀ ⊆ {0}ᶜ := halfDiskPunctured_subset_ne r₀
  have hξ : η / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by have := h.hη0; positivity, by have := h.hη1; linarith⟩
  have hξ0 : 0 < η / 2 := hξ.1
  have hnorm_mem : ∀ y : ℝ, 0 < y → y < r₀ → (I * (y : ℂ)) ∈ halfDiskPunctured r₀ := by
    intro y hy0 hyr
    refine ⟨by simp [hy0.le], ?_, ?_⟩ <;> simp [abs_of_pos hy0, hy0, hyr]
  -- values on the real line
  have hS1real : ∀ t : ℝ, t ≠ 0 → S1 qG qH θ (t : ℂ) = (T1 qG qH θ t).im := by
    intro t ht; simp [S1, ht]
  have hS2real : ∀ t : ℝ, t ≠ 0 → S2 qG qH c (t : ℂ) = (T2 qG qH c t).re := by
    intro t ht; simp [S2, ht]
  have hS1bound : ∀ t ∈ Ioo (-r₀) r₀, |S1 qG qH θ (t : ℂ)| ≤ C * |t| ^ (η / 2) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [S1, Real.zero_rpow hξ0.ne']
    · rw [hS1real t h0]
      exact (hb' t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩)).2.2.1
  have hS2bound : ∀ t ∈ Ioo (-r₀) r₀, |S2 qG qH c (t : ℂ)| ≤ C * |t| ^ (η / 2) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [S2, Real.zero_rpow hξ0.ne']
    · rw [hS2real t h0]
      exact (hb' t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩)).2.2.2
  -- squeeze at zero
  have hcont0 : ∀ S : ℂ → ℝ, S 0 = 0 → (∀ t ∈ Ioo (-r₀) r₀, |S (t : ℂ)| ≤ C * |t| ^ (η / 2)) →
      ContinuousAt (fun t : ℝ => S (t : ℂ)) 0 := by
    intro S hS0 hSb
    have hrp : Tendsto (fun t : ℝ => C * |t| ^ (η / 2)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (η / 2)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (η / 2) (Or.inr hξ0.le)).tendsto
        rwa [Real.zero_rpow hξ0.ne'] at this
      have h2 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        simpa using this
      simpa using (h1.comp h2).const_mul C
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖S (t : ℂ)‖ ≤ C * |t| ^ (η / 2) := by
      filter_upwards [Ioo_mem_nhds (show -r₀ < 0 by linarith) hr₀pos] with t ht
      rw [Real.norm_eq_abs]; exact hSb t ht
    have := squeeze_zero_norm' hev hrp
    rw [ContinuousAt, Complex.ofReal_zero, hS0]
    exact this
  have hmemD : ∀ t : ℝ, 0 < |t| → |t| < r₀ → (t : ℂ) ∈ halfDiskPunctured r₀ := by
    intro t h0 h1
    exact ⟨by simp, by simpa using h0, by simpa using h1⟩
  have hcontReal : ∀ S : ℂ → ℝ, ContinuousOn S (halfDiskPunctured r₀) → S 0 = 0 →
      (∀ t ∈ Ioo (-r₀) r₀, |S (t : ℂ)| ≤ C * |t| ^ (η / 2)) →
      ContinuousOn (fun t : ℝ => S (t : ℂ)) (Ioo (-r₀) r₀) := by
    intro S hSc hS0 hSb t ht
    by_cases h0 : t = 0
    · subst h0; exact (hcont0 S hS0 hSb).continuousWithinAt
    · have hnhds : {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} ∈ 𝓝 t := by
        have hopen : IsOpen {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} := by
          have : {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} = {t : ℝ | 0 < |t|} ∩ {t : ℝ | |t| < r₀} := by
            ext t; simp [halfDiskPunctured, and_assoc]
          rw [this]
          exact (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
        exact hopen.mem_nhds (hmemD t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩))
      have hcomp : ContinuousOn (fun t : ℝ => S (t : ℂ)) {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} :=
        hSc.comp Complex.continuous_ofReal.continuousOn (fun t ht => ht)
      exact (hcomp.continuousAt hnhds).continuousWithinAt
  have hD0 : ∀ z ∈ halfDiskPunctured r₀, z ≠ 0 := fun z hz => hDsub hz
  have hslitG : ∀ z ∈ halfDiskPunctured r₀, lawDefect qG z ∈ slitPlane := fun z hz =>
    eps_mem_slitPlane h.hG0 h.hG1 h.hGs hzG hz
  have hslitH : ∀ z ∈ halfDiskPunctured r₀, lawDefect qH z ∈ slitPlane := fun z hz =>
    eps_mem_slitPlane h.hH0 h.hH1 h.hHs hzH hz
  have hlogG := continuousOn_log_eps h.hG0 h.hG1 h.hGs hr₀h hzG
  have hlogH := continuousOn_log_eps h.hH0 h.hH1 h.hHs hr₀h hzH
  have hlogI : ContinuousOn (fun z : ℂ => Complex.log (-I * z)) (halfDiskPunctured r₀) :=
    ContinuousOn.clog (by fun_prop) fun z hz => neg_I_mul_mem_slitPlane hz
  have hT1c : ContinuousOn (T1 qG qH θ) (halfDiskPunctured r₀) := by
    unfold T1
    exact (hlogG.add hlogH).sub (continuousOn_const.mul hlogI)
  have hT2c : ContinuousOn (T2 qG qH c) (halfDiskPunctured r₀) := by
    unfold T2
    exact (hlogG.sub hlogH).sub continuousOn_const
  have hS1c : ContinuousOn (S1 qG qH θ) (halfDiskPunctured r₀) := by
    refine (Complex.continuous_im.comp_continuousOn hT1c).congr fun z hz => ?_
    simp [S1, hD0 z hz]
  have hS2c : ContinuousOn (S2 qG qH c) (halfDiskPunctured r₀) := by
    refine (Complex.continuous_re.comp_continuousOn hT2c).congr fun z hz => ?_
    simp [S2, hD0 z hz]
  -- harmonicity
  have hanalyticT1 : ∀ z ∈ halfDiskOpen r₀, AnalyticAt ℂ (T1 qG qH θ) z := by
    intro z hz
    have hz1 : z.im < 1 := norm_lt_one_of_mem_halfDisk hr₀h hz.2.2
    have hzp : z ∈ halfDiskPunctured r₀ := ⟨hz.1.le, hz.2.1, hz.2.2⟩
    have a1 := analyticAt_log_eps h.hG0 h.hG1 h.hGs hz.1 hz1
    have a2 := analyticAt_log_eps h.hH0 h.hH1 h.hHs hz.1 hz1
    have a3 : AnalyticAt ℂ (fun w : ℂ => Complex.log (-I * w)) z :=
      AnalyticAt.clog (by fun_prop) (neg_I_mul_mem_slitPlane hzp)
    unfold T1
    exact (a1.add a2).sub (analyticAt_const.mul a3)
  have hanalyticT2 : ∀ z ∈ halfDiskOpen r₀, AnalyticAt ℂ (T2 qG qH c) z := by
    intro z hz
    have hz1 : z.im < 1 := norm_lt_one_of_mem_halfDisk hr₀h hz.2.2
    have a1 := analyticAt_log_eps h.hG0 h.hG1 h.hGs hz.1 hz1
    have a2 := analyticAt_log_eps h.hH0 h.hH1 h.hHs hz.1 hz1
    unfold T2
    exact (a1.sub a2).sub analyticAt_const
  have hOpenNe : ∀ z ∈ halfDiskOpen r₀, ∀ᶠ w in 𝓝 z, w ≠ 0 := fun z hz =>
    isOpen_ne.mem_nhds (fun h0 => by have := hz.2.1; rw [h0] at this; simp at this)
  have hS1h : HarmonicOnNhd (S1 qG qH θ) (halfDiskOpen r₀) := by
    intro z hz
    have := (hanalyticT1 z hz).harmonicAt_im
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 this
    filter_upwards [hOpenNe z hz] with w hw
    simp [S1, hw]
  have hS2h : HarmonicOnNhd (S2 qG qH c) (halfDiskOpen r₀) := by
    intro z hz
    have := (hanalyticT2 z hz).harmonicAt_re
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 this
    filter_upwards [hOpenNe z hz] with w hw
    simp [S2, hw]
  have hS10 : S1 qG qH θ 0 = 0 := by simp [S1]
  have hS20 : S2 qG qH c 0 = 0 := by simp [S2]
  refine ⟨?_, ?_⟩
  · -- Proposition 5.5
    have hS1cr := hcontReal _ hS1c hS10 hS1bound
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S1 qG qH θ (t : ℂ)| ≤ M :=
      ⟨_, fun t _ => abs_S1_le qG qH θ t⟩
    have h3 : S1 qG qH θ =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ :=
      isLittleO_inv_of_bdd hDsub (fun z => abs_S1_le qG qH θ z)
    obtain ⟨r₁', hr₁', hr₁'r, C', hC', hg⟩ := prop57_gradient r₀ hr₀pos _ hS1h hS1c hS1cr
      ⟨M, hM⟩ h3 (η / 2) hξ ⟨C, hS1bound⟩
    exact ⟨r₁', C', hr₁', hr₁'r, hC', hg⟩
  · -- Proposition 5.6
    have hS2cr := hcontReal _ hS2c hS20 hS2bound
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S2 qG qH c (t : ℂ)| ≤ M := by
      refine ⟨C, fun t ht => (hS2bound t ht).trans ?_⟩
      have : |t| ^ (η / 2) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (by have := abs_lt.2 ⟨ht.1, ht.2⟩; linarith) hξ0.le
      nlinarith
    obtain ⟨rG, AG, hrG, hAG⟩ := abs_log_norm_eps_le h.hG0 h.hG1 h.hGs
    obtain ⟨rH, AH, hrH, hAH⟩ := abs_log_norm_eps_le h.hH0 h.hH1 h.hHs
    have h3 : S2 qG qH c =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ := by
      refine isLittleO_inv_of_log_bound (A := AG + AH + |c|) (B := 4) hDsub ?_
      have hball : ∀ᶠ z in 𝓝[halfDiskPunctured r₀] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (min rG rH) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min hrG hrH))
      filter_upwards [hball, self_mem_nhdsWithin] with z hzb hz
      have hzn : ‖z‖ < min rG rH := by simpa using hzb
      have hz0 : 0 < ‖z‖ := hz.2.1
      have e1 := hAG z hz.1 hz0 (hzn.trans_le (min_le_left _ _))
      have e2 := hAH z hz.1 hz0 (hzn.trans_le (min_le_right _ _))
      have hS2z : S2 qG qH c z = (T2 qG qH c z).re := by simp [S2, hD0 z hz]
      rw [hS2z, T2_re]
      calc _ ≤ |Real.log ‖lawDefect qG z‖| + |Real.log ‖lawDefect qH z‖| + |c| := by
            have := abs_sub (Real.log ‖lawDefect qG z‖ - Real.log ‖lawDefect qH z‖) c
            have := abs_sub (Real.log ‖lawDefect qG z‖) (Real.log ‖lawDefect qH z‖)
            linarith [abs_sub (Real.log ‖lawDefect qG z‖ - Real.log ‖lawDefect qH z‖) c,
              abs_sub (Real.log ‖lawDefect qG z‖) (Real.log ‖lawDefect qH z‖)]
        _ ≤ _ := by linarith
    have hext := prop57_extension r₀ hr₀pos _ hS2h hS2c hS2cr ⟨M, hM⟩ h3
    have hcw := (hext 0 (Or.inl rfl)).tendsto
    rw [hS20] at hcw
    have hT : Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝[>] 0) (𝓝[insert 0 (halfDiskPunctured r₀)] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝 0) (𝓝 (I * ((0 : ℝ) : ℂ))) := by
          exact (by fun_prop : Continuous fun y : ℝ => I * (y : ℂ)).tendsto 0
        simp only [Complex.ofReal_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hr₀pos] with y hy
        exact Or.inr (hnorm_mem y hy.1 hy.2)
    exact hcw.comp hT

end BipolarUniversality.Sec5
