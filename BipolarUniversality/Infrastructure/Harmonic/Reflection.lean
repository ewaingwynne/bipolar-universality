module

public import BipolarUniversality.Infrastructure.Harmonic.DiskPoisson
public import BipolarUniversality.Infrastructure.Harmonic.MaxPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Odd reflection of a harmonic function vanishing on the real axis.

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

theorem harmonicAt_comp_conj {u : ℂ → ℝ} {z : ℂ} (h : HarmonicAt u (conj z)) :
    HarmonicAt (fun w => u (conj w)) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) (conj z) h
  obtain ⟨F, hFan, hFre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := u) (z := conj z) (R := ε) (fun x hx => hball hx)
  have hdiff : DifferentiableOn ℂ (fun w => conj (F (conj w))) (ball z ε) := by
    intro w hw
    have hw' : conj w ∈ ball (conj z) ε := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      simpa [← map_sub] using hw
    have h1 := (hFan _ hw').differentiableAt.conj_conj
    rw [Complex.conj_conj] at h1
    exact h1.differentiableWithinAt
  have han : AnalyticAt ℂ (fun w => conj (F (conj w))) z :=
    hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hε))
  have := han.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 this
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with w hw
  have hw' : conj w ∈ ball (conj z) ε := by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa [← map_sub] using hw
  simp only [Complex.conj_re]
  exact hFre hw'

@[expose] noncomputable def oddReflect (u : ℂ → ℝ) (z : ℂ) : ℝ := if 0 ≤ z.im then u z else -u
    (conj z)

section
variable {U : Set ℂ} {u : ℂ → ℝ}

theorem oddReflect_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : oddReflect u z = u z := by
  simp [oddReflect, hz]

theorem oddReflect_of_im_neg {z : ℂ} (hz : z.im < 0) : oddReflect u z = -u (conj z) := by
  simp [oddReflect, not_le.2 hz]

theorem oddReflect_conj (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) {z : ℂ} (hz : z ∈ U) :
    oddReflect u (conj z) = - oddReflect u z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [oddReflect_of_im_neg h, oddReflect_of_im_nonneg (by simp [h.le] : 0 ≤ (conj z).im)]; simp
  · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    have : conj z = z := by rw [Complex.conj_eq_iff_im]; exact h
    rw [this, oddReflect_of_im_nonneg h.ge, hz']
    simp [h0 z.re (hz' ▸ hz)]
  · rw [oddReflect_of_im_neg (by simp [h] : (conj z).im < 0), oddReflect_of_im_nonneg h.le]; simp

theorem continuousOn_oddReflect (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) :
    ContinuousOn (oddReflect u) U := by
  intro z hz
  have hUn : U ∈ 𝓝 z := hU.mem_nhds hz
  -- upper closed half
  have hup : ContinuousWithinAt (oddReflect u) {w | 0 ≤ w.im} z := by
    by_cases hzi : 0 ≤ z.im
    · have h1 : ContinuousWithinAt u {w | w ∈ U ∧ 0 ≤ w.im} z := hc z ⟨hz, hzi⟩
      have h2 : ContinuousWithinAt u {w | 0 ≤ w.im} z := by
        refine h1.mono_of_mem_nhdsWithin ?_
        have := inter_mem_nhdsWithin {w : ℂ | 0 ≤ w.im} hUn
        filter_upwards [this] with w hw using ⟨hw.2, hw.1⟩
      exact h2.congr (fun w hw => oddReflect_of_im_nonneg hw) (oddReflect_of_im_nonneg hzi)
    · refine continuousWithinAt_of_notMem_closure ?_
      rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq]
      simpa using hzi
  have hlow : ContinuousWithinAt (oddReflect u) {w | w.im ≤ 0} z := by
    by_cases hzi : z.im ≤ 0
    · have hcz : conj z ∈ {w | w ∈ U ∧ 0 ≤ w.im} := ⟨hsymm z hz, by simpa using hzi⟩
      have h1 : ContinuousWithinAt (fun w => -u (conj w)) {w | w ∈ U ∧ w.im ≤ 0} z :=
        (hc (conj z) hcz).neg.comp (Complex.continuous_conj.continuousWithinAt)
          (fun w hw => ⟨hsymm w hw.1, by simpa using hw.2⟩)
      have h2 : ContinuousWithinAt (fun w => -u (conj w)) {w | w.im ≤ 0} z := by
        refine h1.mono_of_mem_nhdsWithin ?_
        have := inter_mem_nhdsWithin {w : ℂ | w.im ≤ 0} hUn
        filter_upwards [this] with w hw using ⟨hw.2, hw.1⟩
      have hval : ∀ w ∈ U, w.im ≤ 0 → oddReflect u w = -u (conj w) := by
        intro w hwU hwi
        rcases hwi.lt_or_eq with h | h
        · exact oddReflect_of_im_neg h
        · have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [h]
          have hcw : conj w = w := by rw [Complex.conj_eq_iff_im]; exact h
          rw [hcw, oddReflect_of_im_nonneg h.ge, hw']
          simp [h0 w.re (hw' ▸ hwU)]
      refine h2.congr_of_eventuallyEq ?_ (hval z hz hzi)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hUn] with w hw1 hw2
      exact hval w hw2 hw1
    · refine continuousWithinAt_of_notMem_closure ?_
      rw [(isClosed_le Complex.continuous_im continuous_const).closure_eq]
      simpa using hzi
  have : ContinuousWithinAt (oddReflect u) ({w | 0 ≤ w.im} ∪ {w | w.im ≤ 0}) z := hup.union hlow
  have huniv : ({w : ℂ | 0 ≤ w.im} ∪ {w | w.im ≤ 0}) = univ := by
    ext w; simp [le_total]
  rw [huniv, continuousWithinAt_univ] at this
  exact this.continuousWithinAt

theorem harmonicAt_oddReflect_axis (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hh : HarmonicOnNhd u {z | z ∈ U ∧ 0 < z.im})
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0)
    (t0 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hcb : closedBall (t0 : ℂ) ρ ⊆ U) :
    HarmonicAt (oddReflect u) (t0 : ℂ) := by
  set c : ℂ := (t0 : ℂ) with hcdef
  set ũ : ℂ → ℝ := oddReflect u with hũ
  have hcont : ContinuousOn ũ (closedBall c ρ) :=
    (continuousOn_oddReflect hU hsymm hc h0).mono hcb
  have hconjc : conj c = c := by simp [hcdef]
  have hconj_ball : ∀ w, w ∈ ball c ρ → conj w ∈ ball c ρ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  have hconj_sph : ∀ w, w ∈ sphere c ρ → conj w ∈ sphere c ρ := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  have hodd : ∀ w ∈ closedBall c ρ, ũ (conj w) = - ũ w := fun w hw =>
    oddReflect_conj h0 (hcb hw)
  set P : ℂ → ℝ := diskPoisson c ρ ũ with hP
  have hsphc : ContinuousOn ũ (sphere c ρ) := hcont.mono sphere_subset_closedBall
  have hPh : HarmonicOnNhd P (ball c ρ) := harmonicOnNhd_diskPoisson hρ hsphc
  have hPt : ∀ z0 ∈ sphere c ρ, Tendsto P (𝓝[ball c ρ] z0) (𝓝 (ũ z0)) := fun z0 hz0 =>
    tendsto_diskPoisson hρ hsphc hz0
  classical
  set Ph : ℂ → ℝ := fun w => if w ∈ ball c ρ then P w else ũ w with hPh_def
  have hPh_ball : ∀ w ∈ ball c ρ, Ph w = P w := fun w hw => by
    by_cases hh' : w ∈ ball c ρ
    · simp only [hPh_def]; split_ifs; rfl
    · exact absurd hw hh'
  have hnotball : ∀ w ∈ sphere c ρ, w ∉ ball c ρ := fun w hw hb => by
    rw [mem_ball] at hb; rw [mem_sphere] at hw; linarith
  have hPh_sph : ∀ w ∈ sphere c ρ, Ph w = ũ w := fun w hw => by
    simp only [hPh_def]; split_ifs with h; · exact absurd h (hnotball w hw)
    · rfl
  -- continuity of Ph on the closed ball
  have hPhc : ContinuousOn Ph (closedBall c ρ) := by
    intro z hz
    rcases (mem_closedBall.1 hz).lt_or_eq with hzb | hzs
    · have hzb' : z ∈ ball c ρ := mem_ball.2 hzb
      have h1 : ContinuousAt P z := (hPh z hzb').1.continuousAt
      have h2 : Ph =ᶠ[𝓝 z] P := by
        filter_upwards [isOpen_ball.mem_nhds hzb'] with w hw using hPh_ball w hw
      exact (h1.congr h2.symm).continuousWithinAt
    · have hzs' : z ∈ sphere c ρ := mem_sphere.2 hzs
      have hcb_eq : closedBall c ρ = ball c ρ ∪ sphere c ρ := by
        rw [← Metric.ball_union_sphere]
      rw [ContinuousWithinAt, hcb_eq, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · rw [hPh_sph z hzs']
        refine (hPt z hzs').congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (hPh_ball w hw).symm
      · rw [hPh_sph z hzs']
        have : ContinuousWithinAt ũ (sphere c ρ) z := hsphc z hzs'
        refine this.tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (hPh_sph w hw).symm
  -- oddness of P via the maximum principle applied to E = Ph + Ph ∘ conj
  have hclosure : closure (ball c ρ) = closedBall c ρ := closure_ball c hρ.ne'
  have hfront : frontier (ball c ρ) = sphere c ρ := frontier_ball c hρ.ne'
  have hconj_cb : ∀ w, w ∈ closedBall c ρ → conj w ∈ closedBall c ρ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have : conj w - c = conj (w - c) := by rw [map_sub, hconjc]
    rw [this, Complex.norm_conj]; exact hw
  set E : ℂ → ℝ := fun w => Ph w + Ph (conj w) with hE
  have hEc : ContinuousOn E (closure (ball c ρ)) := by
    rw [hclosure]
    exact hPhc.add (hPhc.comp Complex.continuous_conj.continuousOn hconj_cb)
  have hEh : HarmonicOnNhd E (ball c ρ) := by
    intro w hw
    have h1 : HarmonicAt Ph w := by
      refine (harmonicAt_congr_nhds ?_).2 (hPh w hw)
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv using hPh_ball v hv
    have h2 : HarmonicAt (fun v => Ph (conj v)) w := by
      have hcw := hconj_ball w hw
      have h1' : HarmonicAt Ph (conj w) := by
        refine (harmonicAt_congr_nhds ?_).2 (hPh _ hcw)
        filter_upwards [isOpen_ball.mem_nhds hcw] with v hv using hPh_ball v hv
      exact harmonicAt_comp_conj h1'
    exact h1.add h2
  have hEsph : ∀ z ∈ sphere c ρ, E z = 0 := by
    intro z hz
    have hzc : z ∈ closedBall c ρ := sphere_subset_closedBall hz
    simp only [hE]
    rw [hPh_sph z hz, hPh_sph _ (hconj_sph z hz), hodd z hzc]; ring
  have hEle : ∀ w ∈ ball c ρ, E w ≤ 0 := by
    intro w hw
    refine harmonic_le_of_frontier_le isOpen_ball Metric.isBounded_ball hEh hEc (M := 0)
      (fun z hz => by rw [hfront] at hz; exact (hEsph z hz).le) w (subset_closure hw)
  have hEge : ∀ w ∈ ball c ρ, 0 ≤ E w := by
    intro w hw
    have hEh' : HarmonicOnNhd (fun v => - E v) (ball c ρ) := hEh.neg
    have := harmonic_le_of_frontier_le isOpen_ball Metric.isBounded_ball hEh' hEc.neg (M := 0)
      (fun z hz => by rw [hfront] at hz; simp [hEsph z hz]) w (subset_closure hw)
    linarith
  have hPodd : ∀ w ∈ ball c ρ, P (conj w) = - P w := by
    intro w hw
    have h1 := hEle w hw
    have h2 := hEge w hw
    have : E w = 0 := le_antisymm h1 h2
    simp only [hE, hPh_ball w hw, hPh_ball _ (hconj_ball w hw)] at this
    linarith
  have hPreal : ∀ w ∈ ball c ρ, w.im = 0 → P w = 0 := by
    intro w hw hwi
    have : conj w = w := by rw [Complex.conj_eq_iff_im]; exact hwi
    have h := hPodd w hw
    rw [this] at h
    linarith
  -- comparison on the open upper half ball
  set Ω : Set ℂ := ball c ρ ∩ {w | 0 < w.im} with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hΩb : Bornology.IsBounded Ω := Metric.isBounded_ball.subset inter_subset_left
  have hΩcl : closure Ω ⊆ closedBall c ρ ∩ {w | 0 ≤ w.im} := by
    refine closure_minimal ?_ ((isClosed_closedBall).inter (isClosed_le continuous_const
        Complex.continuous_im))
    intro w hw
    exact ⟨ball_subset_closedBall hw.1, le_of_lt (show 0 < w.im from hw.2)⟩
  set D : ℂ → ℝ := fun w => ũ w - Ph w with hD
  have hDc : ContinuousOn D (closure Ω) :=
    (hcont.sub hPhc).mono (fun w hw => (hΩcl hw).1)
  have hDh : HarmonicOnNhd D Ω := by
    intro w hw
    have hwU : w ∈ U := hcb (ball_subset_closedBall hw.1)
    have h1 : HarmonicAt ũ w := by
      have hu' : HarmonicAt u w := hh w ⟨hwU, hw.2⟩
      refine (harmonicAt_congr_nhds ?_).2 hu'
      filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hw.2] with v hv
      exact oddReflect_of_im_nonneg (le_of_lt hv)
    have h2 : HarmonicAt Ph w := by
      refine (harmonicAt_congr_nhds ?_).2 (hPh w hw.1)
      filter_upwards [isOpen_ball.mem_nhds hw.1] with v hv using hPh_ball v hv
    exact h1.sub h2
  have hDzero : ∀ z ∈ frontier Ω, D z = 0 := by
    intro z hz
    have hzcl : z ∈ closure Ω := hz.1
    have hzin : z ∉ Ω := by
      intro hzΩ; exact hz.2 (by rw [hΩo.interior_eq]; exact hzΩ)
    obtain ⟨hz1, hz2⟩ := hΩcl hzcl
    by_cases hzs : z ∈ sphere c ρ
    · simp only [hD, hPh_sph z hzs]; ring
    · have hzb : z ∈ ball c ρ := by
        rw [mem_ball]; rw [mem_closedBall] at hz1
        exact lt_of_le_of_ne hz1 (fun h => hzs (mem_sphere.2 h))
      have hzi : z.im = 0 := by
        by_contra hne
        exact hzin ⟨hzb, lt_of_le_of_ne hz2 (Ne.symm hne)⟩
      have hzreal : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzi]
      have hzU : z ∈ U := hcb hz1
      have hũz : ũ z = 0 := by
        rw [hũ, oddReflect_of_im_nonneg hz2, hzreal]
        exact h0 z.re (hzreal ▸ hzU)
      simp only [hD, hPh_ball z hzb, hũz, hPreal z hzb hzi]; ring
  have hDle : ∀ w ∈ Ω, D w ≤ 0 := fun w hw =>
    harmonic_le_of_frontier_le hΩo hΩb hDh hDc (M := 0) (fun z hz => (hDzero z hz).le) w
        (subset_closure hw)
  have hDge : ∀ w ∈ Ω, 0 ≤ D w := fun w hw => by
    have := harmonic_le_of_frontier_le hΩo hΩb hDh.neg hDc.neg (M := 0)
      (fun z hz => by simp [hDzero z hz]) w (subset_closure hw)
    simp only [Pi.neg_apply] at this
    linarith
  have hupper : ∀ w ∈ Ω, ũ w = P w := by
    intro w hw
    have h1 := hDle w hw
    have h2 := hDge w hw
    have : D w = 0 := le_antisymm h1 h2
    simp only [hD, hPh_ball w hw.1] at this
    linarith
  have hall : ∀ w ∈ ball c ρ, ũ w = P w := by
    intro w hw
    have hwU : w ∈ U := hcb (ball_subset_closedBall hw)
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hcw : conj w ∈ Ω := ⟨hconj_ball w hw, by simpa using h⟩
      have h1 := hupper _ hcw
      have h2 := oddReflect_conj h0 hwU
      have h3 := hPodd w hw
      rw [← hũ] at h2
      linarith
    · have hwreal : w = ((w.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
      rw [hPreal w hw h, hũ, oddReflect_of_im_nonneg h.ge, hwreal]
      exact h0 w.re (hwreal ▸ hwU)
    · exact hupper w ⟨hw, h⟩
  have hcball : c ∈ ball c ρ := mem_ball_self hρ
  refine (harmonicAt_congr_nhds ?_).2 (hPh c hcball)
  filter_upwards [isOpen_ball.mem_nhds hcball] with v hv using hall v hv

theorem harmonicOnNhd_oddReflect (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U)
    (hh : HarmonicOnNhd u {z | z ∈ U ∧ 0 < z.im})
    (hc : ContinuousOn u {z | z ∈ U ∧ 0 ≤ z.im}) (h0 : ∀ x : ℝ, (x : ℂ) ∈ U → u x = 0) :
    HarmonicOnNhd (oddReflect u) U := by
  intro z hz
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : HarmonicAt u (conj z) := hh (conj z) ⟨hsymm z hz, by simpa using h⟩
    have h2 : HarmonicAt (fun w => -u (conj w)) z := (harmonicAt_comp_conj h1).neg
    refine (harmonicAt_congr_nhds ?_).2 h2
    filter_upwards [hU.mem_nhds hz, (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h]
      with w _ hw using oddReflect_of_im_neg hw
  · have hzreal : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
    have hcb : closedBall ((z.re : ℝ) : ℂ) (ε / 2) ⊆ U := by
      rw [← hzreal]
      exact (closedBall_subset_ball (by linarith)).trans hball
    rw [hzreal]
    exact harmonicAt_oddReflect_axis hU hsymm hh hc h0 z.re (by positivity) hcb
  · have h1 : HarmonicAt u z := hh z ⟨hz, h⟩
    refine (harmonicAt_congr_nhds ?_).2 h1
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact oddReflect_of_im_nonneg (le_of_lt hw)

end

end BipolarUniversality.Harmonic
