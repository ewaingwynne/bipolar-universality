module

public import BipolarUniversality.Internal.Sec5.EpsProps
public import BipolarUniversality.Infrastructure.Harmonic.Prop57

/-!
# Holomorphy, continuity and growth of `Log ε` on the half-discs of Proposition 5.7

For a law `q` on `ℤ≥1`, the principal logarithm `Log ε(z)` is analytic on the open half-disc
(`Re ε > 0`), continuous on the punctured closed half-disc (real zeros excluded, `Re ε(t) ≥ 0` on the
real axis), and `|log |ε(z)|| ≤ A + 2 |log |z||` there (Lemma A.7 and `|ε| ≤ 2`).  A real function with
`|S(z)| ≤ A + B |log |z||` is `o(|z|⁻¹)`.
-/

public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec5

variable {q : ℤ → ℝ}

theorem norm_lt_one_of_mem_halfDisk {r : ℝ} (hr : r ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ < r) : z.im < 1 := by
  have := Complex.abs_im_le_norm z
  have := le_abs_self z.im
  linarith

theorem eps_mem_slitPlane_of_real {t : ℝ} (hre : 0 ≤ (lawDefect q t).re) (hne : lawDefect q t ≠ 0) :
    lawDefect q t ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : 0 < (lawDefect q t).re
  · exact Or.inl h
  · right
    intro him
    apply hne
    apply Complex.ext
    · exact le_antisymm (not_lt.1 h) hre
    · simpa using him

theorem eps_mem_slitPlane (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) {r : ℝ}
    (hz0 : ∀ t : ℝ, 0 < |t| → |t| < r → lawDefect q t ≠ 0) {z : ℂ} (hz : z ∈ halfDiskPunctured r) :
    lawDefect q z ∈ slitPlane := by
  obtain ⟨him, hn0, hnr⟩ := hz
  rcases him.eq_or_lt with h0 | hpos
  · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have habs : ‖z‖ = |z.re| := by
      rw [hz', Complex.norm_real, Real.norm_eq_abs]; simp
    rw [hz']
    refine eps_mem_slitPlane_of_real (eps_re_nonneg_real hq0 hq1 _) (hz0 _ ?_ ?_)
    · rw [← habs]; exact hn0
    · rw [← habs]; exact hnr
  · exact Complex.mem_slitPlane_iff.2 (Or.inl (eps_re_pos hq0 hq1 hs hpos))

theorem analyticAt_log_eps (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) {z : ℂ}
    (hz : 0 < z.im) (hz1 : z.im < 1) : AnalyticAt ℂ (fun w => Complex.log (lawDefect q w)) z := by
  have hopen : IsOpen (openStrip 1) := (isOpen_Ioo (a := (0:ℝ)) (b := 1)).preimage Complex.continuous_im
  have hmem : z ∈ openStrip 1 := ⟨hz, hz1⟩
  have han : AnalyticAt ℂ (lawDefect q) z :=
    (eps_differentiableOn hq0 hq1 hs).analyticAt (hopen.mem_nhds hmem)
  exact han.clog (Complex.mem_slitPlane_iff.2 (Or.inl (eps_re_pos hq0 hq1 hs hz)))

theorem continuousOn_log_eps (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) {r : ℝ}
    (hr : r ≤ 1 / 2) (hz0 : ∀ t : ℝ, 0 < |t| → |t| < r → lawDefect q t ≠ 0) :
    ContinuousOn (fun w => Complex.log (lawDefect q w)) (halfDiskPunctured r) := by
  refine ContinuousOn.clog ((eps_continuousOn hq0 hq1 hs).mono ?_) fun z hz => eps_mem_slitPlane hq0 hq1 hs hz0 hz
  intro z hz
  exact ⟨hz.1, (norm_lt_one_of_mem_halfDisk hr hz.2.2).le⟩

theorem abs_log_norm_eps_le (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hs : ∀ k < 1, q k = 0) :
    ∃ r A : ℝ, 0 < r ∧ ∀ z : ℂ, 0 ≤ z.im → 0 < ‖z‖ → ‖z‖ < r →
      |Real.log ‖lawDefect q z‖| ≤ A + 2 * |Real.log ‖z‖| := by
  obtain ⟨r, c, hr, hc, hge⟩ := eps_norm_ge hq0 hq1 hs
  refine ⟨min r 1, |Real.log c| + |Real.log 2|, lt_min hr one_pos, fun z hz hz0 hzr => ?_⟩
  have hzr' : ‖z‖ < r := hzr.trans_le (min_le_left _ _)
  have h1 := hge z hz hz0 hzr'
  have hpos : 0 < c * ‖z‖ ^ 2 := by positivity
  have hεpos : 0 < ‖lawDefect q z‖ := hpos.trans_le h1
  have hlow : Real.log c + 2 * Real.log ‖z‖ ≤ Real.log ‖lawDefect q z‖ := by
    have := Real.log_le_log hpos h1
    rwa [Real.log_mul hc.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at this
  have hup : Real.log ‖lawDefect q z‖ ≤ Real.log 2 :=
    Real.log_le_log hεpos (eps_norm_le_two hq0 hq1 hs hz)
  have hza : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le (by have := min_le_right r 1; linarith)
  rw [abs_of_nonpos hza] at *
  rw [abs_le]
  have a1 := le_abs_self (Real.log 2)
  have a2 := neg_abs_le (Real.log c)
  have a3 := abs_nonneg (Real.log c)
  have a4 := abs_nonneg (Real.log 2)
  constructor <;> linarith

/-- A real function bounded by `A + B |log |z||` is `o(|z|⁻¹)` at `0` along any set avoiding `0`. -/
theorem isLittleO_inv_of_log_bound {S : ℂ → ℝ} {A B : ℝ} {s : Set ℂ} (hs0 : s ⊆ {0}ᶜ)
    (hb : ∀ᶠ z in 𝓝[s] (0 : ℂ), |S z| ≤ A + B * |Real.log ‖z‖|) :
    S =o[𝓝[s] 0] fun z : ℂ => ‖z‖⁻¹ := by
  refine IsLittleO.of_bound fun c hc => ?_
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝[s] (0 : ℂ)) (𝓝[>] 0) :=
    tendsto_norm_nhdsNE_zero.mono_left (nhdsWithin_mono _ hs0)
  have hlim : Tendsto (fun x : ℝ => (A + B * (-Real.log x)) * x) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simp only [Real.rpow_one] at h1
    have h2 : Tendsto (fun x : ℝ => A * x) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun x : ℝ => A * x := by fun_prop
      have := h.tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := h2.sub (h1.const_mul B)
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun x => ?_
    ring
  have h3 := (hnorm.eventually ((tendsto_order.1 hlim).2 c hc))
  have h4 : ∀ᶠ z in 𝓝[s] (0 : ℂ), ‖z‖ < 1 := by
    have h : Tendsto (fun z : ℂ => ‖z‖) (𝓝[s] (0 : ℂ)) (𝓝 0) := hnorm.mono_right nhdsWithin_le_nhds
    exact (tendsto_order.1 h).2 1 one_pos
  filter_upwards [hb, h3, h4, self_mem_nhdsWithin] with z hbz h3z h4z hzs
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hs0 hzs)
  have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le h4z.le
  rw [abs_of_nonpos hlog] at hbz
  rw [Real.norm_of_nonneg (inv_nonneg.2 hz0.le)]
  have : (A + B * (-Real.log ‖z‖)) * ‖z‖ < c := h3z
  calc |S z| ≤ A + B * -Real.log ‖z‖ := hbz
    _ ≤ c * ‖z‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hz0]; exact this.le

/-- A bounded real function is `o(|z|⁻¹)` at `0` along any set avoiding `0`. -/
theorem isLittleO_inv_of_bdd {S : ℂ → ℝ} {M : ℝ} {s : Set ℂ} (hs0 : s ⊆ {0}ᶜ) (hb : ∀ z, |S z| ≤ M) :
    S =o[𝓝[s] 0] fun z : ℂ => ‖z‖⁻¹ := by
  refine isLittleO_inv_of_log_bound (A := M) (B := 0) hs0 (Eventually.of_forall fun z => ?_)
  simpa using hb z

end BipolarUniversality.Sec5
