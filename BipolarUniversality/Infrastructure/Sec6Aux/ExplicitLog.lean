module

public import BipolarUniversality.Infrastructure.CharFun.LogOfDefect
public import BipolarUniversality.Infrastructure.CharFun.LawChar
public import BipolarUniversality.Infrastructure.Harmonic.Prop57
public import BipolarUniversality.Infrastructure.Sec6Aux.Moments

/-!
# An explicit holomorphic logarithm of `ε` on the closed half-disc (Lemma A.8, explicit form)

For a law `q` on `ℤ≥-1` with mean zero and two atoms (`SdpLaw q`), put
`Lex q z = 2 Log z + 2 Log g(z) + Log M(z) - i z`, where `g = expQuot` and `M = defectM`.  On the
punctured closed half-disc `D⁺_r` the real parts of `g` and `M` are positive (Lemma A.8 and its
closure), so all principal logarithms are continuous there, `exp (Lex q z) = ε(z)` and `Lex q` is
holomorphic on the open half-disc.  Unlike the abstract logarithm of Lemma A.8, `Lex q` is
continuous up to the real axis; this makes the winding bookkeeping of Lemma 6.5 elementary.
-/

@[expose] public section

open Complex Filter Topology Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec6Aux

/-- A probability mass function on `ℤ≥-1` with mean zero and at least two atoms. -/
structure SdpLaw (q : ℤ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ q k
  sum_one : HasSum q 1
  supp : ∀ k < -1, q k = 0
  mean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0
  two_pos : ∃ k l : ℤ, 0 < q k ∧ 0 < q l ∧ k ≠ l

variable {q : ℤ → ℝ}

theorem SdpLaw.hexp (h : SdpLaw q) :
    Summable fun k : ℤ => q k * Real.exp (1 * max (-(k : ℝ)) 0) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (h.nonneg k) (Real.exp_nonneg _))
    (fun k => ?_) (h.sum_one.summable.mul_right (Real.exp 1))
  by_cases hk : k < -1
  · rw [h.supp k hk]; simp
  · push Not at hk
    have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
    gcongr
    · exact h.nonneg k
    · rw [one_mul]
      have : max (-(k : ℝ)) 0 ≤ 1 := max_le (by linarith) zero_le_one
      linarith

theorem SdpLaw.nc (h : SdpLaw q) : ∀ k, q k ≠ 1 := by
  intro k hk
  obtain ⟨a, b, ha, hb, hab⟩ := h.two_pos
  have hle : ∀ s : Finset ℤ, ∑ i ∈ s, q i ≤ 1 := fun s =>
    sum_le_hasSum s (fun i _ => h.nonneg i) h.sum_one
  have h1 : q a + q b ≤ 1 := by
    have := hle {a, b}
    rwa [Finset.sum_pair hab] at this
  by_cases hka : k = a
  · subst hka
    have : q b ≤ 0 := by linarith
    linarith
  · have h2 : q k + q a ≤ 1 := by
      have := hle {k, a}
      rwa [Finset.sum_pair hka] at this
    linarith

/-- A lower bound for the real part of a function continuous on `D⁺_r` that holds on the open half-disc
persists on the real axis. -/
theorem re_ge_of_open {f : ℂ → ℂ} {r c : ℝ} (hf : ContinuousOn f (halfDiskPunctured r))
    (h : ∀ z ∈ halfDiskOpen r, c ≤ (f z).re) : ∀ z ∈ halfDiskPunctured r, c ≤ (f z).re := by
  intro z hz
  have hopen : ∀ᶠ s : ℝ in 𝓝[>] 0, z + (s : ℂ) * I ∈ halfDiskOpen r := by
    have hlt : ∀ᶠ s : ℝ in 𝓝 0, ‖z + (s : ℂ) * I‖ < r := by
      have : Continuous fun s : ℝ => ‖z + (s : ℂ) * I‖ := by fun_prop
      have h0 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      exact (tendsto_order.1 h0).2 r hz.2.2
    filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with s hs hs0
    have hs0' : 0 < s := hs0
    have him : 0 < (z + (s : ℂ) * I).im := by simp; linarith [hz.1]
    exact ⟨him, norm_pos_iff.2 (fun h0 => by rw [h0] at him; simp at him), hs⟩
  have hT : Tendsto (fun s : ℝ => z + (s : ℂ) * I) (𝓝[>] 0) (𝓝[halfDiskPunctured r] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ => z + (s : ℂ) * I := by fun_prop
      have h0 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [hopen] with s hs
      exact ⟨hs.1.le, hs.2⟩
  have hc : Tendsto (fun s : ℝ => f (z + (s : ℂ) * I)) (𝓝[>] 0) (𝓝 (f z)) :=
    (hf z hz).tendsto.comp hT
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hc) ?_
  filter_upwards [hopen] with s hs
  exact h _ hs

theorem norm_lt_one_of_mem_halfDisk' {r : ℝ} (hr : r ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ < r) : z.im < 1 := by
  have := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  linarith

theorem halfDiskPunctured_subset_strip {r : ℝ} (hr : r ≤ 1 / 2) :
    halfDiskPunctured r ⊆ closedStrip 1 := fun _ hz =>
  ⟨hz.1, (norm_lt_one_of_mem_halfDisk' hr hz.2.2).le⟩

theorem halfDiskOpen_subset_openStrip {r : ℝ} (hr : r ≤ 1 / 2) :
    halfDiskOpen r ⊆ openStrip 1 := fun _ hz =>
  ⟨hz.1, norm_lt_one_of_mem_halfDisk' hr hz.2.2⟩

theorem halfDiskOpen_subset_punctured (r : ℝ) : halfDiskOpen r ⊆ halfDiskPunctured r :=
  fun _ hz => ⟨hz.1.le, hz.2.1, hz.2.2⟩

theorem expQuot_re_ge {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ (expQuot z).re := by
  have h1 := norm_expQuot_sub_one_le z hz0 (by linarith)
  have h2 : |(expQuot z - 1).re| ≤ ‖expQuot z - 1‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at h2
  have := (abs_le.1 (h2.trans h1)).1
  linarith

theorem exp_I_mul_sub_one_ne {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : cexp (I * z) - 1 ≠ 0 := by
  have hg : expQuot z ≠ 0 := by
    intro h; have := expQuot_re_ge hz0 hz; rw [h] at this; simp at this; linarith
  have hIz : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz0
  intro h
  have : expQuot z = 0 := by unfold expQuot; rw [h]; simp
  exact hg this

theorem continuousOn_defectM (h : SdpLaw q) {r : ℝ} (hr : r ≤ 1 / 2) :
    ContinuousOn (defectM q) (halfDiskPunctured r) := by
  have hε : ContinuousOn (lawDefect q) (halfDiskPunctured r) := by
    have := (lawChar_strip q h.nonneg 1 h.hexp 1 le_rfl).2.2.2
    unfold lawDefect
    exact (continuousOn_const.sub this).mono (halfDiskPunctured_subset_strip hr)
  unfold defectM
  have hnum : ContinuousOn (fun z : ℂ => -(cexp (I * z)) * lawDefect q z) (halfDiskPunctured r) :=
    (by fun_prop : Continuous fun z : ℂ => -(cexp (I * z))).continuousOn.mul hε
  have hden : ContinuousOn (fun z : ℂ => (1 - cexp (I * z)) ^ 2) (halfDiskPunctured r) :=
    (by fun_prop : Continuous fun z : ℂ => (1 - cexp (I * z)) ^ 2).continuousOn
  refine hnum.div hden fun z hz => ?_
  have := exp_I_mul_sub_one_ne (norm_pos_iff.1 hz.2.1) (hz.2.2.le.trans hr)
  exact pow_ne_zero 2 (fun h0 => this (by linear_combination -h0))

/-- Lemma A.8 (closed form): `Re M ≥ c > 0` on the punctured closed half-disc. -/
theorem exists_defectM_lb (h : SdpLaw q) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ 0 < c ∧ ∀ z ∈ halfDiskPunctured r, c ≤ (defectM q z).re := by
  have hR1 := one_le_growthRadius (one_pos : (0 : ℝ) < 1)
  have hBc := continuousOn_seriesB q h.nonneg 1 one_pos h.hexp
  have hB1 := seriesB_one_re_pos q h.nonneg h.sum_one 1 one_pos h.hexp h.mean h.nc
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Metric.closedBall (0 : ℂ) (growthRadius 1),
      ‖v - 1‖ < δ → (seriesB q 1).re / 2 < (seriesB q v).re := by
    have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) (growthRadius 1) := by simpa using hR1
    obtain ⟨δ, hδ, h'⟩ := (Metric.continuousOn_iff.1 hBc) 1 h1mem ((seriesB q 1).re / 2) (by linarith)
    refine ⟨δ, hδ, fun v hv hvd => ?_⟩
    have h3 := h' v hv (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at h3
    have h2 : |(seriesB q v - seriesB q 1).re| ≤ ‖seriesB q v - seriesB q 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h2
    have h4 := (abs_lt.1 (h2.trans_lt h3)).1
    linarith
  set c : ℝ := (seriesB q 1).re / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set r : ℝ := min (1 / 2) (δ / 2) with hr
  have hrpos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr3 : r ≤ δ / 2 := min_le_right _ _
  refine ⟨r, c, hrpos, hr1, hcpos, re_ge_of_open (continuousOn_defectM h hr1) ?_⟩
  intro z hz
  have him_le : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  refine defectM_re_ge q h.nonneg h.sum_one 1 one_pos h.hexp h.mean z hz.1 (by linarith [hz.2.2]) c
    (fun v hv hvd => ?_) (by linarith [hz.2.2])
  have := hδB v hv (by linarith [hz.2.2])
  exact this.le


/-- `ε(z) = z² g(z)² M(z) e^{-iz}` away from the lattice zeros of `e^{iz} - 1`. -/
theorem lawDefect_eq_prod' {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) :
    lawDefect q z = z ^ 2 * expQuot z ^ 2 * defectM q z * (cexp (I * z))⁻¹ := by
  have hu0 : cexp (I * z) ≠ 0 := Complex.exp_ne_zero _
  have h1u : (1 - cexp (I * z)) ≠ 0 := fun h0 => exp_I_mul_sub_one_ne hz0 hz (by linear_combination -h0)
  have hIz : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz0
  have e1 : z ^ 2 * expQuot z ^ 2 = -(1 - cexp (I * z)) ^ 2 := by
    unfold expQuot
    field_simp
    have : I ^ 2 = -1 := Complex.I_sq
    rw [this]
    ring
  rw [e1]
  unfold defectM
  field_simp

theorem neg_I_mul_mem_slitPlane' {r : ℝ} {z : ℂ} (hz : z ∈ halfDiskPunctured r) :
    -I * z ∈ slitPlane := by
  obtain ⟨him, hn0, -⟩ := hz
  rw [Complex.mem_slitPlane_iff]
  rcases him.eq_or_lt with h0 | hpos
  · right
    have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have : z.re ≠ 0 := by
      intro h; rw [hz', h] at hn0; simp at hn0
    simpa using this
  · left; simpa using hpos

/-- The explicit logarithm of `ε`: `2 Log z = 2 Log (-iz) + iπ` on the closed upper half-plane. -/
noncomputable def Lex (q : ℤ → ℝ) (z : ℂ) : ℂ :=
  2 * Complex.log (-I * z) + (Real.pi : ℂ) * I + 2 * Complex.log (expQuot z) +
    Complex.log (defectM q z) - I * z

section LexProps

variable {r c : ℝ}

theorem exp_Lex (hr : r ≤ 1 / 2) (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re) {z : ℂ}
    (hz : z ∈ halfDiskPunctured r) : cexp (Lex q z) = lawDefect q z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz.2.1
  have hzr : ‖z‖ ≤ 1 / 2 := hz.2.2.le.trans hr
  have hg0 : expQuot z ≠ 0 := by
    intro h0; have := expQuot_re_ge hz0 hzr; rw [h0] at this; simp at this; linarith
  have hM0 : defectM q z ≠ 0 := by
    intro h0; have := hM z hz; rw [h0] at this; simp at this
  have hn0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0
  have hexp2 : ∀ w : ℂ, w ≠ 0 → cexp (2 * Complex.log w) = w ^ 2 := by
    intro w hw
    rw [two_mul, Complex.exp_add, Complex.exp_log hw]; ring
  have hpi : cexp ((Real.pi : ℂ) * I) = -1 := Complex.exp_pi_mul_I
  unfold Lex
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add, hexp2 _ hn0, hpi,
    hexp2 _ hg0, Complex.exp_log hM0, lawDefect_eq_prod' hz0 hzr, div_eq_mul_inv]
  have : (-I * z) ^ 2 = -z ^ 2 := by
    have : I ^ 2 = -1 := Complex.I_sq
    calc (-I * z) ^ 2 = I ^ 2 * z ^ 2 := by ring
      _ = -z ^ 2 := by rw [this]; ring
  rw [this]
  ring

theorem continuousOn_Lex (h : SdpLaw q) (hr : r ≤ 1 / 2)
    (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re) :
    ContinuousOn (Lex q) (halfDiskPunctured r) := by
  have hz0 : ∀ z ∈ halfDiskPunctured r, z ≠ 0 := fun z hz => norm_pos_iff.1 hz.2.1
  have h1 : ContinuousOn (fun z : ℂ => Complex.log (-I * z)) (halfDiskPunctured r) :=
    ContinuousOn.clog (by fun_prop) fun z hz => neg_I_mul_mem_slitPlane' hz
  have h2 : ContinuousOn (fun z : ℂ => Complex.log (expQuot z)) (halfDiskPunctured r) := by
    refine ContinuousOn.clog ?_ fun z hz => ?_
    · unfold expQuot
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
      exact mul_ne_zero Complex.I_ne_zero (hz0 z hz)
    · exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [expQuot_re_ge (hz0 z hz) (hz.2.2.le.trans hr)]))
  have h3 : ContinuousOn (fun z : ℂ => Complex.log (defectM q z)) (halfDiskPunctured r) :=
    ContinuousOn.clog (continuousOn_defectM h hr) fun z hz =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hM z hz))
  unfold Lex
  exact ((((continuousOn_const.mul h1).add continuousOn_const).add (continuousOn_const.mul h2)).add h3).sub
    (by fun_prop)

theorem analyticAt_Lex (h : SdpLaw q) (hr : r ≤ 1 / 2)
    (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re) {z : ℂ} (hz : z ∈ halfDiskOpen r) :
    AnalyticAt ℂ (Lex q) z := by
  have hzp := halfDiskOpen_subset_punctured r hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz.2.1
  have hzs : z ∈ openStrip 1 := halfDiskOpen_subset_openStrip hr hz
  have hIz : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz0
  have hε : AnalyticAt ℂ (lawDefect q) z := by
    have := (lawChar_strip q h.nonneg 1 h.hexp 1 le_rfl).2.2.1
    have hopen : IsOpen (openStrip 1) := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage Complex.continuous_im
    unfold lawDefect
    exact analyticAt_const.sub (this.analyticAt (hopen.mem_nhds hzs))
  have hg : AnalyticAt ℂ expQuot z := by
    unfold expQuot
    exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ => cexp (I * w) - 1) z).div (by fun_prop) hIz
  have hu1 : 1 - cexp (I * z) ≠ 0 := fun h0 =>
    exp_I_mul_sub_one_ne hz0 (hz.2.2.le.trans hr) (by linear_combination -h0)
  have hMa : AnalyticAt ℂ (defectM q) z := by
    unfold defectM
    exact ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => -(cexp (I * w))) z).mul hε).div
      (by fun_prop) (pow_ne_zero 2 hu1)
  have a1 : AnalyticAt ℂ (fun w : ℂ => Complex.log (-I * w)) z :=
    AnalyticAt.clog (by fun_prop) (neg_I_mul_mem_slitPlane' hzp)
  have a2 : AnalyticAt ℂ (fun w : ℂ => Complex.log (expQuot w)) z :=
    hg.clog (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [expQuot_re_ge hz0 (hz.2.2.le.trans hr)])))
  have a3 : AnalyticAt ℂ (fun w : ℂ => Complex.log (defectM q w)) z :=
    hMa.clog (Complex.mem_slitPlane_iff.2 (Or.inl (hM z hzp)))
  unfold Lex
  exact ((((analyticAt_const.mul a1).add analyticAt_const).add (analyticAt_const.mul a2)).add a3).sub
    (by fun_prop)

theorem abs_im_Lex_le (hr : r ≤ 1 / 2) {z : ℂ} (hz : z ∈ halfDiskPunctured r) :
    |(Lex q z).im| ≤ 6 * Real.pi + 1 := by
  have a1 := Complex.neg_pi_lt_log_im (-(I * z))
  have a2 := Complex.log_im_le_pi (-(I * z))
  have b1 := Complex.neg_pi_lt_log_im (expQuot z)
  have b2 := Complex.log_im_le_pi (expQuot z)
  have c1 := Complex.neg_pi_lt_log_im (defectM q z)
  have c2 := Complex.log_im_le_pi (defectM q z)
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have := abs_le.1 hre
  have hzr : ‖z‖ < r := hz.2.2
  simp only [Lex, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num
  rw [abs_le]
  constructor <;> linarith [Real.pi_pos, this.1, this.2]

theorem re_Lex (hr : r ≤ 1 / 2) (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re) {z : ℂ}
    (hz : z ∈ halfDiskPunctured r) : (Lex q z).re = Real.log ‖lawDefect q z‖ := by
  have h := exp_Lex hr hM hz
  have : ‖lawDefect q z‖ = Real.exp (Lex q z).re := by rw [← h, Complex.norm_exp]
  rw [this, Real.log_exp]

theorem lawDefect_ne_zero (hr : r ≤ 1 / 2) (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re)
    {z : ℂ} (hz : z ∈ halfDiskPunctured r) : lawDefect q z ≠ 0 := by
  rw [← exp_Lex hr hM hz]; exact Complex.exp_ne_zero _

theorem norm_lawDefect_le_four (h : SdpLaw q) {z : ℂ} (hz : z ∈ closedStrip 1) :
    ‖lawDefect q z‖ ≤ 4 := by
  have hb : ∀ k : ℤ, ‖(q k : ℂ) * cexp (I * z * k)‖ ≤ q k * Real.exp 1 := by
    intro k
    refine (lawChar_term_bound q h.nonneg 1 z hz.1 hz.2 k).trans ?_
    by_cases hk : k < -1
    · rw [h.supp k hk]; simp
    · push Not at hk
      have : (-1 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
      · exact h.nonneg k
      · rw [one_mul]
        have : max (-(k : ℝ)) 0 ≤ 1 := max_le (by linarith) zero_le_one
        linarith
  have hs : HasSum (fun k : ℤ => q k * Real.exp 1) (Real.exp 1) := by
    simpa using h.sum_one.mul_right (Real.exp 1)
  have h1 : ‖lawChar q z‖ ≤ Real.exp 1 := tsum_of_norm_bounded hs hb
  have h2 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  unfold lawDefect
  calc ‖1 - lawChar q z‖ ≤ ‖(1 : ℂ)‖ + ‖lawChar q z‖ := norm_sub_le _ _
    _ ≤ 4 := by simp; linarith

theorem norm_lawDefect_ge (hr : r ≤ 1 / 2) {c : ℝ} (hcpos : 0 ≤ c) (hc : ∀ z ∈ halfDiskPunctured r, c ≤ (defectM q z).re)
    {z : ℂ} (hz : z ∈ halfDiskPunctured r) : c / 4 * ‖z‖ ^ 2 ≤ ‖lawDefect q z‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz.2.1
  have hzr : ‖z‖ ≤ 1 / 2 := hz.2.2.le.trans hr
  rw [lawDefect_eq_prod' hz0 hzr, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hgn : 1 / 2 ≤ ‖expQuot z‖ := (expQuot_re_ge hz0 hzr).trans (Complex.re_le_norm _)
  have hMn : c ≤ ‖defectM q z‖ := (hc z hz).trans (Complex.re_le_norm _)
  have hun : 1 ≤ ‖(cexp (I * z))⁻¹‖ := by
    rw [norm_inv, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    rw [← Real.exp_neg, neg_neg]
    exact Real.one_le_exp hz.1
  have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖expQuot z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hgn 2
  calc c / 4 * ‖z‖ ^ 2 = (‖z‖ ^ 2 * (1 / 2) ^ 2) * c * 1 := by ring
    _ ≤ (‖z‖ ^ 2 * ‖expQuot z‖ ^ 2) * ‖defectM q z‖ * ‖(cexp (I * z))⁻¹‖ := by gcongr

theorem abs_re_Lex_le (h : SdpLaw q) (hr : r ≤ 1 / 2) {c : ℝ} (hcpos : 0 < c)
    (hc : ∀ z ∈ halfDiskPunctured r, c ≤ (defectM q z).re) {z : ℂ} (hz : z ∈ halfDiskPunctured r) :
    |(Lex q z).re| ≤ (|Real.log (c / 4)| + |Real.log 4|) + 2 * |Real.log ‖z‖| := by
  have hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re := fun z hz => hcpos.trans_le (hc z hz)
  rw [re_Lex hr hM hz]
  have hz0 : 0 < ‖z‖ := hz.2.1
  have hlow := norm_lawDefect_ge hr hcpos.le hc hz
  have hpos : 0 < c / 4 * ‖z‖ ^ 2 := by positivity
  have hεpos : 0 < ‖lawDefect q z‖ := hpos.trans_le hlow
  have hl1 : Real.log (c / 4) + 2 * Real.log ‖z‖ ≤ Real.log ‖lawDefect q z‖ := by
    have := Real.log_le_log hpos hlow
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
  have hl2 : Real.log ‖lawDefect q z‖ ≤ Real.log 4 :=
    Real.log_le_log hεpos (norm_lawDefect_le_four h (halfDiskPunctured_subset_strip hr hz))
  have hza : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le (by linarith [hz.2.2])
  rw [abs_of_nonpos hza]
  have a1 := le_abs_self (Real.log 4)
  have a2 := neg_abs_le (Real.log (c / 4))
  have a3 := abs_nonneg (Real.log (c / 4))
  have a4 := abs_nonneg (Real.log 4)
  rw [abs_le]
  constructor <;> linarith

end LexProps

end BipolarUniversality.Sec6Aux
