module

public import BipolarUniversality.Internal.Sec5.CoreHarm
public import BipolarUniversality.Infrastructure.Sec5Aux.ImagAxisLimit

/-!
# The harmonic engine of §6.2.2-6.2.3 (Propositions 6.8, 6.9, Lemma 6.10)

Source: `paper.txt:L4040-L4125`, PDF pp. 64-65.

Abstract form: let `T₁, T₂ : ℂ → ℂ` be analytic on the open half-disc `D°`, continuous on the punctured
closed half-disc `D⁺`, with `Im T₁` bounded on `D⁺`, `Re T₂ = O(log (1/|z|))` on `D⁺`, and
`|Im T₁(t)|, |Re T₂(t)| ≤ C |t|^η` for real `t` (`0 < η < 1`).  Then `‖∇ Im T₁(iy)‖ ≤ C' y^{η-1}`,
`Re T₂(iy) → 0` (Propositions 6.8 and 6.9 via Proposition 5.7), and `Re T₁(iy)` has a limit as `y ↓ 0`
(Lemma 6.10, by Cauchy-Riemann and the FTC).
-/

public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.Harmonic InnerProductSpace
open BipolarUniversality.Sec5

namespace BipolarUniversality.Sec6

/-- `Im T` with the value `0` at the origin. -/
noncomputable def imAt (T : ℂ → ℂ) (z : ℂ) : ℝ := if z = 0 then 0 else (T z).im

/-- `Re T` with the value `0` at the origin. -/
noncomputable def reAt (T : ℂ → ℂ) (z : ℂ) : ℝ := if z = 0 then 0 else (T z).re

theorem harmonic_engine {r₀ η C M A B : ℝ} {T1 T2 : ℂ → ℂ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hr₀h : r₀ ≤ 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hA1 : ∀ z ∈ halfDiskOpen r₀, AnalyticAt ℂ T1 z) (hA2 : ∀ z ∈ halfDiskOpen r₀, AnalyticAt ℂ T2 z)
    (hc1 : ContinuousOn T1 (halfDiskPunctured r₀)) (hc2 : ContinuousOn T2 (halfDiskPunctured r₀))
    (hM1 : ∀ z ∈ halfDiskPunctured r₀, |(T1 z).im| ≤ M)
    (hL2 : ∀ z ∈ halfDiskPunctured r₀, |(T2 z).re| ≤ A + B * |Real.log ‖z‖|)
    (hreal : ∀ t : ℝ, 0 < |t| → |t| < r₀ → |(T1 t).im| ≤ C * |t| ^ η ∧ |(T2 t).re| ≤ C * |t| ^ η) :
    (∃ r₁ C' : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < C' ∧ ∀ y : ℝ, 0 < y → y < r₁ →
        ‖gradient (imAt T1) (I * y)‖ ≤ C' * y ^ (η - 1)) ∧
      Tendsto (fun y : ℝ => (T2 (I * y)).re) (𝓝[>] 0) (𝓝 0) := by
  have hDsub : halfDiskPunctured r₀ ⊆ {0}ᶜ := halfDiskPunctured_subset_ne r₀
  have hD0 : ∀ z ∈ halfDiskPunctured r₀, z ≠ 0 := fun z hz => hDsub hz
  have hξ : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, hη1⟩
  have hnorm_mem : ∀ y : ℝ, 0 < y → y < r₀ → (I * (y : ℂ)) ∈ halfDiskPunctured r₀ := by
    intro y hy0 hyr
    refine ⟨by simp [hy0.le], ?_, ?_⟩ <;> simp [abs_of_pos hy0, hy0, hyr]
  have hmemD : ∀ t : ℝ, 0 < |t| → |t| < r₀ → (t : ℂ) ∈ halfDiskPunctured r₀ := by
    intro t h0 h1
    exact ⟨by simp, by simpa using h0, by simpa using h1⟩
  -- values on the real line
  have hS1real : ∀ t : ℝ, t ≠ 0 → imAt T1 (t : ℂ) = (T1 t).im := by
    intro t ht; simp [imAt, ht]
  have hS2real : ∀ t : ℝ, t ≠ 0 → reAt T2 (t : ℂ) = (T2 t).re := by
    intro t ht; simp [reAt, ht]
  have hS1bound : ∀ t ∈ Ioo (-r₀) r₀, |imAt T1 (t : ℂ)| ≤ C * |t| ^ η := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [imAt, Real.zero_rpow hη0.ne']
    · rw [hS1real t h0]
      exact (hreal t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩)).1
  have hS2bound : ∀ t ∈ Ioo (-r₀) r₀, |reAt T2 (t : ℂ)| ≤ C * |t| ^ η := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0; simp [reAt, Real.zero_rpow hη0.ne']
    · rw [hS2real t h0]
      exact (hreal t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩)).2
  have hcont0 : ∀ S : ℂ → ℝ, S 0 = 0 → (∀ t ∈ Ioo (-r₀) r₀, |S (t : ℂ)| ≤ C * |t| ^ η) →
      ContinuousAt (fun t : ℝ => S (t : ℂ)) 0 := by
    intro S hS0 hSb
    have hrp : Tendsto (fun t : ℝ => C * |t| ^ η) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ η) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 η (Or.inr hη0.le)).tendsto
        rwa [Real.zero_rpow hη0.ne'] at this
      have h2 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        simpa using this
      simpa using (h1.comp h2).const_mul C
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖S (t : ℂ)‖ ≤ C * |t| ^ η := by
      filter_upwards [Ioo_mem_nhds (show -r₀ < 0 by linarith) hr₀] with t ht
      rw [Real.norm_eq_abs]; exact hSb t ht
    have := squeeze_zero_norm' hev hrp
    rw [ContinuousAt, Complex.ofReal_zero, hS0]
    exact this
  have hcontReal : ∀ S : ℂ → ℝ, ContinuousOn S (halfDiskPunctured r₀) → S 0 = 0 →
      (∀ t ∈ Ioo (-r₀) r₀, |S (t : ℂ)| ≤ C * |t| ^ η) →
      ContinuousOn (fun t : ℝ => S (t : ℂ)) (Ioo (-r₀) r₀) := by
    intro S hSc hS0 hSb t ht
    by_cases h0 : t = 0
    · subst h0; exact (hcont0 S hS0 hSb).continuousWithinAt
    · have hnhds : {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} ∈ 𝓝 t := by
        have hopen : IsOpen {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} := by
          have : {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} = {t : ℝ | 0 < |t|} ∩ {t : ℝ | |t| < r₀} := by
            ext t; simp [halfDiskPunctured]
          rw [this]
          exact (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
        exact hopen.mem_nhds (hmemD t (abs_pos.2 h0) (abs_lt.2 ⟨ht.1, ht.2⟩))
      have hcomp : ContinuousOn (fun t : ℝ => S (t : ℂ)) {t : ℝ | (t : ℂ) ∈ halfDiskPunctured r₀} :=
        hSc.comp Complex.continuous_ofReal.continuousOn (fun t ht => ht)
      exact (hcomp.continuousAt hnhds).continuousWithinAt
  have hS1c : ContinuousOn (imAt T1) (halfDiskPunctured r₀) := by
    refine (Complex.continuous_im.comp_continuousOn hc1).congr fun z hz => ?_
    simp [imAt, hD0 z hz]
  have hS2c : ContinuousOn (reAt T2) (halfDiskPunctured r₀) := by
    refine (Complex.continuous_re.comp_continuousOn hc2).congr fun z hz => ?_
    simp [reAt, hD0 z hz]
  have hOpenNe : ∀ z ∈ halfDiskOpen r₀, ∀ᶠ w in 𝓝 z, w ≠ 0 := fun z hz =>
    isOpen_ne.mem_nhds (fun h0 => by have := hz.2.1; rw [h0] at this; simp at this)
  have hS1h : HarmonicOnNhd (imAt T1) (halfDiskOpen r₀) := by
    intro z hz
    have := (hA1 z hz).harmonicAt_im
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 this
    filter_upwards [hOpenNe z hz] with w hw
    simp [imAt, hw]
  have hS2h : HarmonicOnNhd (reAt T2) (halfDiskOpen r₀) := by
    intro z hz
    have := (hA2 z hz).harmonicAt_re
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 this
    filter_upwards [hOpenNe z hz] with w hw
    simp [reAt, hw]
  have hS10 : imAt T1 0 = 0 := by simp [imAt]
  have hS20 : reAt T2 0 = 0 := by simp [reAt]
  refine ⟨?_, ?_⟩
  · have hS1cr := hcontReal _ hS1c hS10 hS1bound
    obtain ⟨M', hM'⟩ : ∃ M' : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |imAt T1 (t : ℂ)| ≤ M' := by
      refine ⟨C, fun t ht => (hS1bound t ht).trans ?_⟩
      have : |t| ^ η ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (by have := abs_lt.2 ⟨ht.1, ht.2⟩; linarith) hη0.le
      nlinarith
    have h3 : imAt T1 =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ := by
      refine isLittleO_inv_of_log_bound (A := M) (B := 0) hDsub ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [imAt, hD0 z hz, ite_false, zero_mul, add_zero]
      exact hM1 z hz
    obtain ⟨r₁', hr₁', hr₁'r, C', hC', hg⟩ := prop57_gradient r₀ hr₀ _ hS1h hS1c hS1cr
      ⟨M', hM'⟩ h3 η hξ ⟨C, hS1bound⟩
    exact ⟨r₁', C', hr₁', hr₁'r, hC', hg⟩
  · have hS2cr := hcontReal _ hS2c hS20 hS2bound
    obtain ⟨M', hM'⟩ : ∃ M' : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |reAt T2 (t : ℂ)| ≤ M' := by
      refine ⟨C, fun t ht => (hS2bound t ht).trans ?_⟩
      have : |t| ^ η ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (by have := abs_lt.2 ⟨ht.1, ht.2⟩; linarith) hη0.le
      nlinarith
    have h3 : reAt T2 =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ := by
      refine isLittleO_inv_of_log_bound (A := A) (B := B) hDsub ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [reAt, hD0 z hz, ite_false]
      exact hL2 z hz
    have hext := prop57_extension r₀ hr₀ _ hS2h hS2c hS2cr ⟨M', hM'⟩ h3
    have hcw := (hext 0 (Or.inl rfl)).tendsto
    rw [hS20] at hcw
    have hT : Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝[>] 0) (𝓝[insert 0 (halfDiskPunctured r₀)] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝 0) (𝓝 (I * ((0 : ℝ) : ℂ))) := by
          exact (by fun_prop : Continuous fun y : ℝ => I * (y : ℂ)).tendsto 0
        simp only [Complex.ofReal_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hr₀] with y hy
        exact Or.inr (hnorm_mem y hy.1 hy.2)
    have := hcw.comp hT
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hne : (I * (y : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy0.ne')
    simp [reAt, hne]

theorem exists_tendsto_re_of_grad {r₀ r₁ η C' : ℝ} {T1 : ℂ → ℂ} (hr₁ : 0 < r₁) (hr₁r : r₁ ≤ r₀)
    (hη0 : 0 < η) (hA1 : ∀ z ∈ halfDiskOpen r₀, AnalyticAt ℂ T1 z)
    (hg : ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient (imAt T1) (I * y)‖ ≤ C' * y ^ (η - 1)) :
    ∃ L : ℝ, Tendsto (fun y : ℝ => (T1 (I * y)).re) (𝓝[>] 0) (𝓝 L) := by
  have hmem : ∀ s : ℝ, 0 < s → s < r₁ → (I * (s : ℂ)) ∈ halfDiskOpen r₀ := by
    intro s hs0 hs1
    refine ⟨by simpa using hs0, by simp [abs_of_pos hs0, hs0], ?_⟩
    simp [abs_of_pos hs0]; linarith
  have hdiff : ∀ s : ℝ, 0 < s → s < r₁ → DifferentiableAt ℂ T1 (I * s) := fun s hs0 hs1 =>
    (hA1 _ (hmem s hs0 hs1)).differentiableAt
  refine Sec5Aux.exists_tendsto_of_norm_fderiv_le_rpow (U := fun w => (T1 w).re) (C := C') hr₁ hη0
    (fun s hs => ?_) ?_
  · exact (Complex.reCLM.differentiableAt).comp (I * (s : ℂ)) ((hdiff s hs.1 hs.2).restrictScalars ℝ)
  · intro s hs
    have hne : ∀ᶠ w in 𝓝 (I * (s : ℂ)), w ≠ 0 :=
      isOpen_ne.mem_nhds (fun h0 => by
        have := (hmem s hs.1 hs.2).2.1; rw [h0] at this; simp at this)
    have hev : (fun w => (T1 w).im) =ᶠ[𝓝 (I * (s : ℂ))] imAt T1 := by
      filter_upwards [hne] with w hw
      simp [imAt, hw]
    have h1 : ‖gradient (imAt T1) (I * (s : ℂ))‖ = ‖fderiv ℝ (imAt T1) (I * (s : ℂ))‖ := by
      simp [gradient]
    have h2 := norm_fderiv_re_eq_norm_fderiv_im T1 (I * (s : ℂ)) (hdiff s hs.1 hs.2)
    rw [← hev.fderiv_eq] at h1
    rw [h2, ← h1]
    exact hg s hs.1 hs.2

end BipolarUniversality.Sec6
