module

public import BipolarUniversality.Infrastructure.Harmonic.DiskPoisson
public import BipolarUniversality.Infrastructure.Harmonic.Gradient
public import BipolarUniversality.Infrastructure.Harmonic.HalfPlanePoisson
public import BipolarUniversality.Infrastructure.Harmonic.MaxPrinciple
public import BipolarUniversality.Infrastructure.Harmonic.Reflection
public import BipolarUniversality.Infrastructure.Harmonic.RemovableSingularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Proposition 5.7 providers: continuous extension and gradient bound at a boundary point.

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

/-- The punctured closed half-disc `D⁺ = {z | 0 ≤ Im z, 0 < |z| < r₀}`. -/
@[expose] def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}
/-- The open half-disc `D° = {z | 0 < Im z, 0 < |z| < r₀}`. -/
@[expose] def halfDiskOpen (r₀ : ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

/-- the cut-off extension `S̃` of Step 1 -/
noncomputable def cutoffExt (S : ℂ → ℝ) (r₁ : ℝ) (t : ℝ) : ℝ :=
  S ((max (-r₁) (min r₁ t) : ℝ) : ℂ) * max 0 (min 1 (2 - |t| / r₁))

section Assembly
variable {S : ℂ → ℝ} {r₀ r₁ : ℝ}

theorem cutoffExt_eq_of_abs_le (hr₁ : 0 < r₁) {t : ℝ} (ht : |t| ≤ r₁) :
    cutoffExt S r₁ t = S (t : ℂ) := by
  have h1 : max (-r₁) (min r₁ t) = t := by
    rw [abs_le] at ht
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have h2 : max 0 (min 1 (2 - |t| / r₁)) = 1 := by
    have : |t| / r₁ ≤ 1 := by rw [div_le_one hr₁]; exact ht
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simp [cutoffExt, h1, h2]

theorem cutoffExt_eq_zero (hr₁ : 0 < r₁) {t : ℝ} (ht : 2 * r₁ ≤ |t|) : cutoffExt S r₁ t = 0 := by
  have h2 : max 0 (min 1 (2 - |t| / r₁)) = 0 := by
    have : 2 ≤ |t| / r₁ := by rw [le_div_iff₀ hr₁]; linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  simp [cutoffExt, h2]

theorem continuous_cutoffExt (_hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀)
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀)) : Continuous (cutoffExt S r₁) := by
  have hcl : Continuous fun t : ℝ => max (-r₁) (min r₁ t) := by fun_prop
  have hmem : ∀ t : ℝ, max (-r₁) (min r₁ t) ∈ Ioo (-r₀) r₀ := by
    intro t
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hr)
  have h1 : Continuous fun t : ℝ => S ((max (-r₁) (min r₁ t) : ℝ) : ℂ) :=
    h2c.comp_continuous hcl hmem
  have h2 : Continuous fun t : ℝ => max 0 (min 1 (2 - |t| / r₁)) := by fun_prop
  exact h1.mul h2

theorem hasCompactSupport_cutoffExt (hr₁ : 0 < r₁) : HasCompactSupport (cutoffExt S r₁) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * r₁)) (b := 2 * r₁)) ?_
  intro t ht
  apply cutoffExt_eq_zero hr₁
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact ht ⟨hlt.1.le, hlt.2.le⟩

theorem abs_cutoffExt_le (_hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀) {M : ℝ}
    (hM : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M) (t : ℝ) : |cutoffExt S r₁ t| ≤ M := by
  have hmem : max (-r₁) (min r₁ t) ∈ Ioo (-r₀) r₀ := by
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hr)
  have h1 := hM _ hmem
  have h0 : 0 ≤ max 0 (min 1 (2 - |t| / r₁)) := le_max_left _ _
  have h2 : max 0 (min 1 (2 - |t| / r₁)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold cutoffExt
  rw [abs_mul, abs_of_nonneg h0]
  calc |S ((max (-r₁) (min r₁ t) : ℝ) : ℂ)| * max 0 (min 1 (2 - |t| / r₁))
      ≤ |S ((max (-r₁) (min r₁ t) : ℝ) : ℂ)| * 1 := by gcongr
    _ ≤ M := by rw [mul_one]; exact h1

theorem abs_cutoffExt_le_rpow (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀) {M C ξ : ℝ}
    (hξ : 0 < ξ) (hM : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (hC : ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |cutoffExt S r₁ t| ≤ C₀ * |t| ^ ξ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hr₀⟩)
  refine ⟨max C (M * r₁ ^ (-ξ)), le_max_of_le_right (by positivity), fun t => ?_⟩
  by_cases ht : |t| ≤ r₁
  · rw [cutoffExt_eq_of_abs_le hr₁ ht]
    have := hC t ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · rw [not_le] at ht
    have h1 := abs_cutoffExt_le hr₀ hr₁ hr hM t
    refine h1.trans ?_
    have h2 : r₁ ^ ξ ≤ |t| ^ ξ := Real.rpow_le_rpow hr₁.le ht.le hξ.le
    calc M = M * r₁ ^ (-ξ) * r₁ ^ ξ := by
          rw [mul_assoc, ← Real.rpow_add hr₁]; simp
      _ ≤ M * r₁ ^ (-ξ) * |t| ^ ξ := by gcongr
      _ ≤ max C (M * r₁ ^ (-ξ)) * |t| ^ ξ := by
          gcongr; exact le_max_right _ _

theorem halfDiskPunctured_subset_ne (r : ℝ) : halfDiskPunctured r ⊆ {0}ᶜ := by
  intro z hz h
  have := hz.2.1
  rw [mem_singleton_iff.1 h] at this
  simp at this

theorem tendsto_norm_inv_atTop_nhdsNE : Tendsto (fun z : ℂ => ‖‖z‖⁻¹‖) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun z : ℂ => ‖z‖⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine h1.congr' ?_
  filter_upwards with z
  rw [norm_inv, norm_norm]

theorem prop57_remainder (hr₀ : 0 < r₀)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀)) (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ∃ r₂ L : ℝ, 0 < r₂ ∧ r₂ ≤ r₀ / 2 ∧
      Tendsto (fun z => S z - poissonExt (cutoffExt S (r₀ / 2)) z) (𝓝[halfDiskPunctured r₀] 0) (𝓝
          0) ∧
      ∀ y : ℝ, 0 < y → y < r₂ →
        ‖fderiv ℝ (fun z => S z - poissonExt (cutoffExt S (r₀ / 2)) z) (I * y)‖ ≤ L := by
  obtain ⟨M, hM⟩ := h2b
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgs : HasCompactSupport g := hasCompactSupport_cutoffExt hr₁
  have hgb : ∀ t, |g t| ≤ M := abs_cutoffExt_le hr₀ hr₁ hr hM
  set Hc : ℂ → ℝ := poissonExt g with hHc
  have hHcc : Continuous Hc := continuous_poissonExt hgc hgb
  have hHch : HarmonicOnNhd Hc {z | 0 < z.im} := harmonicOnNhd_poissonExt hgc hgs
  have hHcb : ∀ z, |Hc z| ≤ M := abs_poissonExt_le hgb hgc
  set R : ℂ → ℝ := fun z => S z - Hc z with hR
  set U : Set ℂ := ball 0 r₁ \ {0} with hU
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hnorm_conj : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := fun z => Complex.norm_conj z
  have hsymm : ∀ z ∈ U, conj z ∈ U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hnorm_conj]; exact mem_ball_zero_iff.1 hz.1
    · intro h
      apply hz.2
      rw [mem_singleton_iff] at h ⊢
      simpa using congrArg conj h
  have hUP : {z | z ∈ U ∧ 0 ≤ z.im} ⊆ halfDiskPunctured r₀ := by
    intro z hz
    refine ⟨hz.2, norm_pos_iff.2 (fun h => hz.1.2 (by simpa using h)), ?_⟩
    have := mem_ball_zero_iff.1 hz.1.1
    linarith
  have hUPo : {z | z ∈ U ∧ 0 < z.im} ⊆ halfDiskOpen r₀ := by
    intro z hz
    refine ⟨hz.2, norm_pos_iff.2 (fun h => hz.1.2 (by simpa using h)), ?_⟩
    have := mem_ball_zero_iff.1 hz.1.1
    linarith
  have hRh : HarmonicOnNhd R {z | z ∈ U ∧ 0 < z.im} := by
    refine (h1h.mono hUPo).sub (hHch.mono ?_)
    exact fun z hz => hz.2
  have hRc : ContinuousOn R {z | z ∈ U ∧ 0 ≤ z.im} :=
    (h1c.mono hUP).sub hHcc.continuousOn
  have hg_eq : ∀ x : ℝ, |x| ≤ r₁ → g x = S (x : ℂ) := fun x hx => cutoffExt_eq_of_abs_le hr₁ hx
  have hR0 : ∀ x : ℝ, (x : ℂ) ∈ U → R x = 0 := by
    intro x hx
    have hxr : |x| < r₁ := by simpa [mem_ball_zero_iff] using hx.1
    have : Hc (x : ℂ) = g x := poissonExt_ofReal g x
    simp only [hR, this, hg_eq x hxr.le, sub_self]
  have hRth : HarmonicOnNhd (oddReflect R) U := harmonicOnNhd_oddReflect hUo hsymm hRh hRc hR0
  -- little-o of R, then of the reflection
  have hHlo : Hc =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹ := by
    have h1 : (fun z => Hc z) =O[𝓝[≠] 0] fun _ => (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun z => by simpa using hHcb z)
    exact h1.trans_isLittleO ((Asymptotics.isLittleO_one_left_iff ℝ).2
        tendsto_norm_inv_atTop_nhdsNE)
  have hRlo : R =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹ :=
    h3.sub (hHlo.mono (nhdsWithin_mono _ (halfDiskPunctured_subset_ne r₀)))
  have hRtlo : oddReflect R =o[𝓝[≠] 0] fun z : ℂ => ‖z‖⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 := (Asymptotics.isLittleO_iff.1 hRlo) hε
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 h1
    have hsmall : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < min δ r₀ := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have : (0:ℂ) ∈ ball (0:ℂ) (min δ r₀) := mem_ball_self (lt_min hδ hr₀)
      filter_upwards [isOpen_ball.mem_nhds this] with z hz using by simpa using hz
    filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz0
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzδ : ‖z‖ < δ := lt_of_lt_of_le hz (min_le_left _ _)
    have hzr : ‖z‖ < r₀ := lt_of_lt_of_le hz (min_le_right _ _)
    by_cases him : 0 ≤ z.im
    · rw [oddReflect_of_im_nonneg him]
      exact hδb (by simpa using hzδ) ⟨him, hz0', hzr⟩
    · rw [not_le] at him
      rw [oddReflect_of_im_neg him]
      have hcz : conj z ∈ halfDiskPunctured r₀ := by
        refine ⟨by simp [him.le], by rwa [hnorm_conj], by rwa [hnorm_conj]⟩
      have := hδb (y := conj z) (by rw [dist_zero_right, hnorm_conj]; exact hzδ) hcz
      rw [Real.norm_eq_abs, abs_neg]
      simpa [hnorm_conj] using this
  have hRth' : HarmonicOnNhd (oddReflect R) (ball 0 r₁ \ {0}) := hRth
  have hRt0 : ∀ x : ℝ, x ≠ 0 → |x| < r₁ → oddReflect R x = 0 := by
    intro x hx hxr
    rw [oddReflect_of_im_nonneg (by simp)]
    apply hR0
    exact ⟨by simpa [mem_ball_zero_iff] using hxr, by simpa using hx⟩
  obtain ⟨r₂, hr₂, hr₂r, L, hL⟩ := norm_fderiv_bdd_of_isLittleO hr₁ hRth' hRt0 hRtlo
  have hRth₂ : HarmonicOnNhd (oddReflect R) (ball 0 r₂ \ {0}) :=
    hRth'.mono (sdiff_subset_sdiff_left (ball_subset_ball hr₂r))
  have hRt₂0 : ∀ x : ℝ, x ≠ 0 → |x| < r₂ → oddReflect R x = 0 := fun x hx hxr =>
    hRt0 x hx (lt_of_lt_of_le hxr hr₂r)
  have hlim : Tendsto (oddReflect R) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_of_norm_fderiv_bdd hr₂ hRth₂ hRt₂0 L (fun z h1 h2 => hL z h1 h2)
  refine ⟨r₂, L, hr₂, hr₂r, ?_, ?_⟩
  · -- R = reflection on the upper half disc
    refine (hlim.mono_left (nhdsWithin_mono _ (halfDiskPunctured_subset_ne r₀))).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hr₁) : ball (0:ℂ) r₁ ∈ 𝓝 0), self_mem_nhdsWithin] with z
          hz hzD
    rw [oddReflect_of_im_nonneg hzD.1]
  · intro y hy0 hy
    have hnorm : ‖I * (y : ℂ)‖ = y := by simp [abs_of_pos hy0]
    have heq : (fun z => oddReflect R z) =ᶠ[𝓝 (I * (y : ℂ))] R := by
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hmem : I * (y : ℂ) ∈ {z : ℂ | 0 < z.im} := by simpa using hy0
      filter_upwards [hopen.mem_nhds hmem] with z hz using oddReflect_of_im_nonneg (le_of_lt hz)
    have hfd := heq.fderiv_eq (𝕜 := ℝ)
    change ‖fderiv ℝ R (I * (y : ℂ))‖ ≤ L
    rw [← hfd]
    exact hL _ (by rw [hnorm]; exact hy0) (by rw [hnorm]; exact hy)
theorem rpow_div_mul_eq {ξ y : ℝ} (hy : 0 < y) (s : ℝ) :
    |y * s| ^ ξ / ((y * s) ^ 2 + y ^ 2) = y ^ (ξ - 2) * (|s| ^ ξ / (1 + s ^ 2)) := by
  rw [abs_mul, abs_of_pos hy, Real.mul_rpow hy.le (abs_nonneg s), Real.rpow_sub hy]
  have : (y * s) ^ 2 + y ^ 2 = y ^ 2 * (1 + s ^ 2) := by ring
  rw [this]
  simp only [Real.rpow_two]
  field_simp

theorem integrable_rpow_div_sq_add {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) := by
  rw [← integrable_comp_mul_left_iff (fun t : ℝ => |t| ^ ξ / (t ^ 2 + y ^ 2)) hy.ne']
  simp_rw [rpow_div_mul_eq hy]
  exact (integrable_rpow_div_one_add_sq hξ).const_mul _

theorem rpowKernelConst_nonneg (ξ : ℝ) : 0 ≤ rpowKernelConst ξ :=
  integral_nonneg fun s => by positivity

/-- Provider for Proposition 5.7(a): `S` extends continuously to `0`. -/
theorem prop57_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀)) := by
  obtain ⟨r₂, L, hr₂, hr₂r, hT, -⟩ := prop57_remainder hr₀ h1h h1c h2c h2b h3
  obtain ⟨M, hM⟩ := h2b
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgb : ∀ t, |g t| ≤ M := abs_cutoffExt_le hr₀ hr₁ hr hM
  have hHcc : Continuous (poissonExt g) := continuous_poissonExt hgc hgb
  have hH0 : poissonExt g 0 = S 0 := by
    have := poissonExt_ofReal g 0
    simp only [Complex.ofReal_zero] at this
    rw [this, hg, cutoffExt_eq_of_abs_le hr₁ (by simp [hr₁.le])]
    simp
  intro z hz
  rcases hz with rfl | hz
  · rw [continuousWithinAt_insert_self]
    have h1 : Tendsto (fun z => poissonExt g z) (𝓝[halfDiskPunctured r₀] 0) (𝓝 (S 0)) := by
      rw [← hH0]; exact (hHcc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := hT.add h1
    rw [zero_add] at h2
    refine h2.congr (fun z => ?_)
    ring
  · exact (continuousWithinAt_insert (x := z) (y := 0)).2 (h1c z hz)

/-- Provider for Proposition 5.7(b): the gradient bound `|∇S (i y)| ≤ C y ^ (ξ - 1)`. -/
theorem prop57_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1) := by
  obtain ⟨r₂, L, hr₂, hr₂r, -, hL⟩ := prop57_remainder hr₀ h1h h1c h2c h2b h3
  obtain ⟨M, hM⟩ := h2b
  obtain ⟨C₁, hC₁⟩ := h4
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr : r₁ < r₀ := by linarith
  set g := cutoffExt S r₁ with hg
  have hgc : Continuous g := continuous_cutoffExt hr₀ hr₁ hr h2c
  have hgs : HasCompactSupport g := hasCompactSupport_cutoffExt hr₁
  obtain ⟨C₀, hC₀, hgC⟩ := abs_cutoffExt_le_rpow hr₀ hr₁ hr hξ.1 hM hC₁
  set K := rpowKernelConst ξ with hK
  have hK0 : 0 ≤ K := rpowKernelConst_nonneg ξ
  refine ⟨min r₂ 1, lt_min hr₂ one_pos, (min_le_left _ _).trans (hr₂r.trans (by linarith)),
    |L| + Real.pi⁻¹ * C₀ * K + 1, by positivity, ?_⟩
  intro y hy0 hy
  have hyr₂ : y < r₂ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : y < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hIy : I * (y : ℂ) ∈ halfDiskOpen r₀ := by
    refine ⟨by simpa using hy0, by simp [abs_of_pos hy0, hy0], ?_⟩
    simp [abs_of_pos hy0]; linarith
  -- decomposition of the gradient
  have hSd : DifferentiableAt ℝ S (I * (y : ℂ)) := (h1h _ hIy).1.differentiableAt (by norm_num)
  have hHd : DifferentiableAt ℝ (poissonExt g) (I * (y : ℂ)) := by
    have hz : (I * (y : ℂ)) ∈ {z : ℂ | 0 < z.im} := by simpa using hy0
    exact (harmonicOnNhd_poissonExt hgc hgs _ hz).1.differentiableAt (by norm_num)
  have hdec : fderiv ℝ S (I * (y : ℂ)) =
      fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ)) + fderiv ℝ (poissonExt g) (I * (y :
          ℂ)) := by
    rw [fderiv_fun_sub hSd hHd]; abel
  have hR := hL y hy0 hyr₂
  have hH := norm_fderiv_poissonExt_le hgc hgs hy0
  -- bound the integral
  have hint : ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) ≤ C₀ * (y ^ (ξ - 1) * K) := by
    have h1 : ∫ t : ℝ, |g t| / (t ^ 2 + y ^ 2) ≤ ∫ t : ℝ, C₀ * (|t| ^ ξ / (t ^ 2 + y ^ 2)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
        ((integrable_rpow_div_sq_add hξ hy0).const_mul C₀) (Eventually.of_forall fun t => ?_)
      have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
      change |g t| / (t ^ 2 + y ^ 2) ≤ C₀ * (|t| ^ ξ / (t ^ 2 + y ^ 2))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hgC t) hpos.le
    rw [integral_const_mul, integral_rpow_div_sq_add hξ hy0] at h1
    exact h1
  have hyxi : 1 ≤ y ^ (ξ - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1.le (by linarith [hξ.2])
  have hgrad : ‖gradient S (I * (y : ℂ))‖ = ‖fderiv ℝ S (I * (y : ℂ))‖ := by simp [gradient]
  rw [hgrad, hdec]
  calc ‖fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ)) + fderiv ℝ (poissonExt g) (I * (y :
      ℂ))‖
      ≤ ‖fderiv ℝ (fun z => S z - poissonExt g z) (I * (y : ℂ))‖ + ‖fderiv ℝ (poissonExt g) (I * (y
          : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ |L| + Real.pi⁻¹ * (C₀ * (y ^ (ξ - 1) * K)) :=
        add_le_add (hR.trans (le_abs_self L)) (hH.trans (by gcongr))
    _ ≤ |L| * y ^ (ξ - 1) + Real.pi⁻¹ * C₀ * K * y ^ (ξ - 1) := by
        have h1 : |L| ≤ |L| * y ^ (ξ - 1) := le_mul_of_one_le_right (abs_nonneg L) hyxi
        nlinarith
    _ ≤ (|L| + Real.pi⁻¹ * C₀ * K + 1) * y ^ (ξ - 1) := by
        have : 0 < y ^ (ξ - 1) := Real.rpow_pos_of_pos hy0 _
        nlinarith

end Assembly

end BipolarUniversality.Harmonic
