module

public import BipolarUniversality.Infrastructure.CharFun.DefectUpperBound

/-!
# Lemma A.8: a holomorphic logarithm of `ε` on a small half-disc

Let `q` be the law of a non-constant integer random variable `X` with `E e^{ξ₀ X⁻} < ∞` and
`E X = 0` (that is `HasSum (fun k => k * q k) 0`, which includes `E|X| < ∞`; this is the hypothesis
made precise in audit finding P10).  Then there are `r > 0` and a holomorphic `Lε` on the open upper
half-disc `D° = {z : 0 < Im z, 0 < |z| < r}` with `e^{Lε(z)} = ε(z)`, `Im Lε` bounded, and
`2 log |z| - C ≤ Re Lε(z) ≤ log |z| + C`  (`lawDefect_log`).

As suggested by the survey, we use *principal* logarithms throughout:
`Lε(z) = 2 Log z + 2 Log g(z) + Log M(z) - i z`, where `g(z) = (e^{iz} - 1)/(iz)` (close to `1`),
and `M(z) = A(e^{iz}) + B(e^{-iz})` has `Re M ≥ c > 0` by (A.14), (A.15), (A.17).  Note that the
paper's `φ(z) = 4 sin²(z/2)/z²` and `Log(e^{-iz})` are replaced by `g(z)²` and `-iz`, which differ
by the exact identity `ε = z² g² M e^{-iz}` (`lawDefect_eq_prod`).
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- `M(z) = A(e^{iz}) + B(e^{-iz})`, written through `ε` as `-e^{iz} ε(z)/(1 - e^{iz})²`. -/
noncomputable def defectM (q : ℤ → ℝ) (z : ℂ) : ℂ :=
  -(cexp (I * z)) * lawDefect q z / (1 - cexp (I * z)) ^ 2

/-- `M(z) = A(e^{iz}) + B(e^{-iz})` for `0 < Im z ≤ ξ₀/2`. -/
theorem defectM_eq (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (z : ℂ) (hz : 0 < z.im) (hzR : z.im ≤ ξ₀ / 2) :
    defectM q z = seriesA q (cexp (I * z)) + seriesB q (cexp (I * z))⁻¹ := by
  have hf := lawDefect_factor q hq0 hq1 ξ₀ hξ hexp hmean z hz hzR
  have hunorm : ‖cexp (I * z)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hu1 : cexp (I * z) ≠ 1 := by
    intro h
    have : ‖cexp (I * z)‖ < 1 := by rw [hunorm]; exact Real.exp_lt_one_iff.2 (by linarith)
    rw [h] at this; simp at this
  have hu0 : cexp (I * z) ≠ 0 := Complex.exp_ne_zero _
  have h1u : (1 - cexp (I * z)) ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  unfold defectM
  rw [hf]
  field_simp

/-- `Re M(z) ≥ c` when `Re B ≥ c` near `1` (equations (A.14), (A.17)). -/
theorem defectM_re_ge (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (z : ℂ) (hz : 0 < z.im) (hzR : z.im ≤ ξ₀ / 2)
    (c : ℝ) (hc : ∀ v ∈ Metric.closedBall (0 : ℂ) (growthRadius ξ₀), ‖v - 1‖ ≤ 2 * ‖z‖ → c ≤ (seriesB q v).re)
    (hz1 : ‖z‖ ≤ 1) : c ≤ (defectM q z).re := by
  rw [defectM_eq q hq0 hq1 ξ₀ hξ hexp hmean z hz hzR, Complex.add_re]
  have hunorm : ‖cexp (I * z)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hu1 : ‖cexp (I * z)‖ < 1 := by rw [hunorm]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hA : 0 ≤ (seriesA q (cexp (I * z))).re := by
    unfold seriesA
    rw [Complex.re_tsum (summable_seriesA_terms q hq0 hmean _ hu1)]
    refine tsum_nonneg (fun n => ?_)
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (hq0 _) (fejerK_re_nonneg n _ hu1.le)
  have hinv : ‖(cexp (I * z))⁻¹‖ ≤ growthRadius ξ₀ := by
    rw [norm_inv, hunorm, ← Real.exp_neg, neg_neg]
    unfold growthRadius
    exact Real.exp_le_exp.2 hzR
  have hB := hc _ (by simpa using hinv) (norm_exp_neg_I_mul_sub_one_le z hz1)
  linarith


/-- `g(z) = (e^{iz} - 1)/(iz)`. -/
noncomputable def expQuot (z : ℂ) : ℂ := (cexp (I * z) - 1) / (I * z)

/-- `‖g(z) - 1‖ ≤ ‖z‖`. -/
theorem norm_expQuot_sub_one_le (z : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1) : ‖expQuot z - 1‖ ≤ ‖z‖ := by
  have hIz : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz0
  have h := Complex.norm_exp_sub_one_sub_id_le (x := I * z) (by simpa using hz1)
  have e : expQuot z - 1 = (cexp (I * z) - 1 - I * z) / (I * z) := by
    unfold expQuot; field_simp
  rw [e, norm_div]
  simp only [norm_mul, Complex.norm_I, one_mul] at h ⊢
  rw [div_le_iff₀ (norm_pos_iff.2 hz0)]
  nlinarith [norm_nonneg z]

/-- `ε(z) = z² g(z)² M(z) e^{-iz}`. -/
theorem lawDefect_eq_prod (q : ℤ → ℝ) (z : ℂ) (hz : 0 < z.im) :
    lawDefect q z = z ^ 2 * expQuot z ^ 2 * defectM q z * (cexp (I * z))⁻¹ := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hunorm : ‖cexp (I * z)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hu1 : cexp (I * z) ≠ 1 := by
    intro h
    have : ‖cexp (I * z)‖ < 1 := by rw [hunorm]; exact Real.exp_lt_one_iff.2 (by linarith)
    rw [h] at this; simp at this
  have hu0 : cexp (I * z) ≠ 0 := Complex.exp_ne_zero _
  have h1u : (1 - cexp (I * z)) ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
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


/-- Lemma A.8.  For a non-constant law `q` on `ℤ` with `E e^{ξ₀ X⁻} < ∞` and `E X = 0`, there are
`r > 0` and a holomorphic function `L` on `D° = {z : 0 < Im z, 0 < |z| < r}` with
`exp (L z) = ε z`, `Im L` bounded on `D°`, and
`2 log |z| - C ≤ Re L z ≤ log |z| + C` on `D°`. -/
theorem lawDefect_log (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hnc : ∀ k, q k ≠ 1) (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {z : ℂ | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r} ∧
      (∀ z : ℂ, 0 < z.im → 0 < ‖z‖ → ‖z‖ < r → cexp (L z) = lawDefect q z) ∧
      (∃ B : ℝ, ∀ z : ℂ, 0 < z.im → 0 < ‖z‖ → ‖z‖ < r → |(L z).im| ≤ B) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → 0 < ‖z‖ → ‖z‖ < r →
        2 * Real.log ‖z‖ - C ≤ (L z).re ∧ (L z).re ≤ Real.log ‖z‖ + C) := by
  have hR1 := one_le_growthRadius hξ
  have hBc := continuousOn_seriesB q hq0 ξ₀ hξ hexp
  have hB1 := seriesB_one_re_pos q hq0 hq1 ξ₀ hξ hexp hmean hnc
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Metric.closedBall (0 : ℂ) (growthRadius ξ₀),
      ‖v - 1‖ < δ → (seriesB q 1).re / 2 < (seriesB q v).re := by
    have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) (growthRadius ξ₀) := by simpa using hR1
    obtain ⟨δ, hδ, h⟩ := (Metric.continuousOn_iff.1 hBc) 1 h1mem ((seriesB q 1).re / 2) (by linarith)
    refine ⟨δ, hδ, fun v hv hvd => ?_⟩
    have h3 := h v hv (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at h3
    have h2 : |(seriesB q v - seriesB q 1).re| ≤ ‖seriesB q v - seriesB q 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h2
    have := abs_le.1 (h2.trans h3.le)
    have h4 := (abs_lt.1 (h2.trans_lt h3)).1
    linarith
  set c : ℝ := (seriesB q 1).re / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  obtain ⟨C2, hC2, hup⟩ := norm_lawDefect_le q hq0 hq1 ξ₀ hξ hexp hmean
  set r : ℝ := min (min (1 / 2) (ξ₀ / 2)) (δ / 2) with hr
  have hrpos : 0 < r := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hr1 : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ ξ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ δ / 2 := min_le_right _ _
  -- pointwise facts
  have hMre : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → c ≤ (defectM q z).re := by
    intro z hz hzr
    have hzn : ‖z‖ ≤ 1 / 2 := by linarith
    have him : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    refine defectM_re_ge q hq0 hq1 ξ₀ hξ hexp hmean z hz (by linarith) c (fun v hv hvd => ?_) (by linarith)
    have := hδB v hv (by linarith)
    exact this.le
  have hz0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h => by rw [h] at hz; simp at hz
  have him_le : ∀ z : ℂ, z.im ≤ ‖z‖ := fun z => (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hgre : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → 1 / 2 ≤ (expQuot z).re := by
    intro z hz hzr
    have h1 := norm_expQuot_sub_one_le z (hz0 z hz) (by linarith)
    have h2 : |(expQuot z - 1).re| ≤ ‖expQuot z - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h2
    have := (abs_le.1 (h2.trans h1)).1
    linarith
  have hMpos : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → 0 < (defectM q z).re :=
    fun z hz hzr => lt_of_lt_of_le hcpos (hMre z hz hzr)
  have hexp2 : ∀ w : ℂ, w ≠ 0 → cexp (2 * Complex.log w) = w ^ 2 := by
    intro w hw
    rw [two_mul, Complex.exp_add, Complex.exp_log hw]; ring
  set L : ℂ → ℂ := fun z => 2 * Complex.log z + 2 * Complex.log (expQuot z)
    + Complex.log (defectM q z) - I * z with hL
  have hexpL : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → cexp (L z) = lawDefect q z := by
    intro z hz hzr
    have hg0 : expQuot z ≠ 0 := by
      intro h; have := hgre z hz hzr; rw [h] at this; simp at this; linarith
    have hM0 : defectM q z ≠ 0 := by
      intro h; have := hMpos z hz hzr; rw [h] at this; simp at this
    simp only [hL]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, hexp2 _ (hz0 z hz), hexp2 _ hg0,
      Complex.exp_log hM0, lawDefect_eq_prod q z hz]
    rw [div_eq_mul_inv]
  have hopen : IsOpen (openStrip ξ₀) :=
    (isOpen_Ioo (a := (0:ℝ)) (b := ξ₀)).preimage Complex.continuous_im
  have hDiffε : ∀ z : ℂ, 0 < z.im → ‖z‖ < r → DifferentiableAt ℂ (lawDefect q) z := by
    intro z hz hzr
    have hmem : z ∈ openStrip ξ₀ := ⟨hz, by linarith [him_le z]⟩
    have := ((lawChar_strip q hq0 ξ₀ hexp ξ₀ le_rfl).2.2.1).differentiableAt (hopen.mem_nhds hmem)
    unfold lawDefect
    exact this.const_sub 1
  refine ⟨r, hrpos, L, ?_, fun z hz _ hzr => hexpL z hz hzr, ?_, ?_⟩
  · intro z ⟨hz, _, hzr⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    have hzn := hz0 z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log w) z :=
      DifferentiableAt.clog differentiableAt_id (Complex.mem_slitPlane_iff.2 (Or.inr hz.ne'))
    have hIz : I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hzn
    have hg : DifferentiableAt ℂ expQuot z := by
      unfold expQuot
      refine DifferentiableAt.div (by fun_prop) (by fun_prop) hIz
    have hgs : expQuot z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hgre z hz hzr]))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (expQuot w)) z := hg.clog hgs
    have hu1 : 1 - cexp (I * z) ≠ 0 := by
      have hunorm : ‖cexp (I * z)‖ = Real.exp (-z.im) := by
        rw [Complex.norm_exp]; simp
      intro h
      have h' : cexp (I * z) = 1 := by linear_combination -h
      have : ‖cexp (I * z)‖ < 1 := by rw [hunorm]; exact Real.exp_lt_one_iff.2 (by linarith)
      rw [h'] at this; simp at this
    have hM : DifferentiableAt ℂ (defectM q) z := by
      unfold defectM
      exact DifferentiableAt.div (by have := hDiffε z hz hzr; fun_prop) (by fun_prop) (pow_ne_zero 2 hu1)
    have hMs : defectM q z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (hMpos z hz hzr))
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (defectM q w)) z := hM.clog hMs
    simp only [hL]
    fun_prop
  · refine ⟨5 * Real.pi + 1, fun z hz _ hzr => ?_⟩
    have a1 := Complex.neg_pi_lt_log_im z
    have a2 := Complex.log_im_le_pi z
    have b1 := Complex.neg_pi_lt_log_im (expQuot z)
    have b2 := Complex.log_im_le_pi (expQuot z)
    have c1 := Complex.neg_pi_lt_log_im (defectM q z)
    have c2 := Complex.log_im_le_pi (defectM q z)
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have := abs_le.1 hre
    simp only [hL, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  · refine ⟨|Real.log (c / 4)| + |Real.log C2| + 1, by positivity, fun z hz hz0' hzr => ?_⟩
    have hε := hexpL z hz hzr
    have hnorm : ‖lawDefect q z‖ = Real.exp (L z).re := by
      rw [← hε, Complex.norm_exp]
    have hεpos : 0 < ‖lawDefect q z‖ := by rw [hnorm]; exact Real.exp_pos _
    have hlog : (L z).re = Real.log ‖lawDefect q z‖ := by rw [hnorm, Real.log_exp]
    -- lower bound
    have hprod := lawDefect_eq_prod q z hz
    have hgn : 1 / 2 ≤ ‖expQuot z‖ := (hgre z hz hzr).trans (Complex.re_le_norm _)
    have hMn : c ≤ ‖defectM q z‖ := (hMre z hz hzr).trans (Complex.re_le_norm _)
    have hun : 1 ≤ ‖(cexp (I * z))⁻¹‖ := by
      rw [norm_inv, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      rw [← Real.exp_neg, neg_neg]
      exact Real.one_le_exp hz.le
    have hlow : c / 4 * ‖z‖ ^ 2 ≤ ‖lawDefect q z‖ := by
      rw [hprod, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖expQuot z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hgn 2
      have h2 : 0 ≤ ‖z‖ ^ 2 := by positivity
      calc c / 4 * ‖z‖ ^ 2 = (‖z‖ ^ 2 * (1 / 2) ^ 2) * c * 1 := by ring
        _ ≤ (‖z‖ ^ 2 * ‖expQuot z‖ ^ 2) * ‖defectM q z‖ * ‖(cexp (I * z))⁻¹‖ := by
            gcongr
    have hupp : ‖lawDefect q z‖ ≤ C2 * ‖z‖ :=
      hup z hz (by linarith) (by linarith [him_le z])
    have hzpos : 0 < ‖z‖ := hz0'
    have hc4 : 0 < c / 4 := by positivity
    have hl1 : Real.log (c / 4) + 2 * Real.log ‖z‖ ≤ Real.log ‖lawDefect q z‖ := by
      have := Real.log_le_log (by positivity) hlow
      rw [Real.log_mul hc4.ne' (by positivity), Real.log_pow] at this
      push_cast at this
      exact this
    have hl2 : Real.log ‖lawDefect q z‖ ≤ Real.log C2 + Real.log ‖z‖ := by
      have := Real.log_le_log hεpos hupp
      rwa [Real.log_mul hC2.ne' hzpos.ne'] at this
    have ha := neg_abs_le (Real.log (c / 4))
    have hb := le_abs_self (Real.log C2)
    have hq := abs_nonneg (Real.log (c / 4))
    have hq2 := abs_nonneg (Real.log C2)
    constructor
    · rw [hlog]; linarith
    · rw [hlog]; linarith


end BipolarUniversality.CharFun
