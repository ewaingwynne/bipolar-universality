module

public import Mathlib

/-!
# Characteristic functions of integer laws: Appendix A (Lemmas A.1, A.3, A.4, A.5)

Setting of Appendix A of the source paper: `q : ℤ → ℝ` is the probability mass function of an
integer-valued random variable `X` (`0 ≤ q k` and `HasSum q 1`), `Q(z) = ∑ q(k) e^{izk}` is its
characteristic function (`lawChar`, equation (A.1)) and `ε = 1 - Q` (`lawDefect`).  The exponential
moment hypothesis `E e^{ξ₀ X⁻} < ∞` of the paper is `Summable fun k => q k * exp (ξ₀ * max (-k) 0)`.

* `lawChar_strip` : Lemma A.1 (absolute and uniform convergence on the closed strip `S_ξ`,
  holomorphy inside, continuity up to the edge); we prove it for every `ξ ≤ ξ₀`.
* `lawDefect_zero_mem_lattice` : Lemma A.3, with the lattice span `d = gcd{k - ℓ : q k, q ℓ > 0}`
  (`latticeSpan`) defined as the nonnegative generator of the ideal of `ℤ` spanned by the
  differences of support points; `latticeSpan_dvd`/`dvd_latticeSpan` characterise it as the gcd.
* `lawDefect_re_nonneg` : Lemma A.4.
* `lawDefect_re_pos` : Lemma A.5.  Also `norm_lawDefect_le_two`: for laws on `ℤ≥0`,
  `‖ε(z)‖ ≤ 2` on the closed upper half-plane (the bound used with Lemma A.7 in Prop. 5.6(iii), see
  the source audit finding P9).
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- The characteristic function `Q(z) = ∑_k q(k) e^{izk}` of the law `q` on `ℤ` (equation (A.1)). -/
noncomputable def lawChar (q : ℤ → ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, (q k : ℂ) * cexp (I * z * k)

/-- The defect `ε(z) = 1 - Q(z)` (equation (A.1)). -/
noncomputable def lawDefect (q : ℤ → ℝ) (z : ℂ) : ℂ := 1 - lawChar q z

/-- The closed strip `S_ξ = {z : 0 ≤ Im z ≤ ξ}`. -/
def closedStrip (ξ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ ξ}
/-- The open strip `S_ξ° = {z : 0 < Im z < ξ}`. -/
def openStrip (ξ : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < ξ}

/-- Norm of a term of the series (A.1). -/
theorem norm_lawChar_term (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (z : ℂ) (k : ℤ) :
    ‖(q k : ℂ) * cexp (I * z * k)‖ = q k * Real.exp (-(z.im * k)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k), Complex.norm_exp]
  congr 2
  simp

/-- Uniform bound on the terms of (A.1) on the strip `0 ≤ Im z ≤ ξ₀`. -/
theorem lawChar_term_bound (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (ξ₀ : ℝ) (z : ℂ) (hz0 : 0 ≤ z.im)
    (hz1 : z.im ≤ ξ₀) (k : ℤ) :
    ‖(q k : ℂ) * cexp (I * z * k)‖ ≤ q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0) := by
  rw [norm_lawChar_term q hq0]
  gcongr
  · exact hq0 k
  · rcases le_or_gt 0 k with h | h
    · have : (0:ℝ) ≤ k := by exact_mod_cast h
      have : 0 ≤ ξ₀ * max (-(k : ℝ)) 0 := mul_nonneg (hz0.trans hz1) (le_max_right _ _)
      nlinarith
    · have : (k:ℝ) < 0 := by exact_mod_cast h
      rw [max_eq_left (by linarith)]
      nlinarith

/-- Lemma A.1.  For `ξ ≤ ξ₀` (the paper takes `ξ < ξ₀`), the series for `Q` converges absolutely and
uniformly on the closed strip `S_ξ`; `Q` is holomorphic on the open strip and continuous on the closed
strip. -/
theorem lawChar_strip (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (ξ₀ : ℝ)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0)) (ξ : ℝ) (hξ : ξ ≤ ξ₀) :
    (∀ z ∈ closedStrip ξ, Summable fun k : ℤ => ‖(q k : ℂ) * cexp (I * z * k)‖) ∧
    TendstoUniformlyOn (fun (s : Finset ℤ) (z : ℂ) => ∑ k ∈ s, (q k : ℂ) * cexp (I * z * k))
      (lawChar q) atTop (closedStrip ξ) ∧
    DifferentiableOn ℂ (lawChar q) (openStrip ξ) ∧ ContinuousOn (lawChar q) (closedStrip ξ) := by
  have hb : ∀ k z, z ∈ closedStrip ξ → ‖(q k : ℂ) * cexp (I * z * k)‖ ≤ q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0) :=
    fun k z hz => lawChar_term_bound q hq0 ξ₀ z hz.1 (hz.2.trans hξ) k
  refine ⟨fun z hz => Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hb k z hz) hexp, ?_, ?_, ?_⟩
  · exact tendstoUniformlyOn_tsum hexp hb
  · have hopen : IsOpen (openStrip ξ) :=
      (isOpen_Ioo (a := (0:ℝ)) (b := ξ)).preimage Complex.continuous_im
    refine differentiableOn_tsum_of_summable_norm hexp (fun k => ?_) hopen ?_
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => (q k : ℂ) * cexp (I * z * k)).differentiableOn
    · intro k z hz
      exact hb k z ⟨hz.1.le, hz.2.le⟩
  · refine continuousOn_tsum (fun k => ?_) hexp hb
    exact (by fun_prop : Continuous fun z : ℂ => (q k : ℂ) * cexp (I * z * k)).continuousOn


/-! ### Real arguments -/

/-- The series (A.1) converges absolutely for real arguments. -/
theorem summable_lawChar_term_real (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    Summable fun k : ℤ => (q k : ℂ) * cexp (I * (t : ℂ) * k) := by
  refine Summable.of_norm_bounded hq1.summable (fun k => ?_)
  rw [norm_lawChar_term q hq0]
  simp

/-- Real part of a term of (A.1) at a real argument. -/
theorem lawChar_term_re (q : ℤ → ℝ) (t : ℝ) (k : ℤ) :
    ((q k : ℂ) * cexp (I * (t : ℂ) * k)).re = q k * Real.cos (k * t) := by
  have : I * (t : ℂ) * k = ((k * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of a term of (A.1) at a real argument. -/
theorem lawChar_term_im (q : ℤ → ℝ) (t : ℝ) (k : ℤ) :
    ((q k : ℂ) * cexp (I * (t : ℂ) * k)).im = q k * Real.sin (k * t) := by
  have : I * (t : ℂ) * k = ((k * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Summability of `q(k) (1 - cos (k t))`. -/
theorem summable_one_sub_cos (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    Summable fun k : ℤ => q k * (1 - Real.cos (k * t)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hq0 k) (by linarith [Real.cos_le_one (k * t)]))
    (fun k => ?_) (hq1.summable.mul_left 2)
  have := Real.neg_one_le_cos (k * t)
  nlinarith [hq0 k]

/-- `Re ε(t) = ∑ q(k) (1 - cos (k t))` (the formula in the proof of Lemma A.4). -/
theorem lawDefect_re_real (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    (lawDefect q t).re = ∑' k : ℤ, q k * (1 - Real.cos (k * t)) := by
  unfold lawDefect lawChar
  rw [Complex.sub_re, Complex.one_re, Complex.re_tsum (summable_lawChar_term_real q hq0 hq1 t)]
  simp only [lawChar_term_re]
  have h2 : Summable fun k : ℤ => q k * Real.cos (k * t) := by
    have := (Complex.hasSum_re (summable_lawChar_term_real q hq0 hq1 t).hasSum).summable
    simpa only [lawChar_term_re] using this
  have h3 := hq1.summable.tsum_sub h2
  rw [hq1.tsum_eq] at h3
  rw [← h3]
  exact tsum_congr (fun k => by ring)


/-! ### Lemma A.4 -/

/-- Lemma A.4.  `Re ε(t) ≥ 0` for real `t`. -/
theorem lawDefect_re_nonneg (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    0 ≤ (lawDefect q t).re := by
  rw [lawDefect_re_real q hq0 hq1]
  exact tsum_nonneg (fun k => mul_nonneg (hq0 k) (by linarith [Real.cos_le_one (k * t)]))

/-! ### Lattice span and Lemma A.3 -/

/-- Differences of two points of the support of `q`. -/
def latticeDiffs (q : ℤ → ℝ) : Set ℤ := {x | ∃ k l : ℤ, 0 < q k ∧ 0 < q l ∧ x = k - l}

/-- The lattice span `d = gcd{k - ℓ : q k > 0, q ℓ > 0}`, as the natural number generating the
ideal of `ℤ` spanned by the differences of support points. -/
noncomputable def latticeSpan (q : ℤ → ℝ) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span (latticeDiffs q))).natAbs

/-- The lattice span divides every difference of support points. -/
theorem latticeSpan_dvd (q : ℤ → ℝ) {k l : ℤ} (hk : 0 < q k) (hl : 0 < q l) :
    (latticeSpan q : ℤ) ∣ k - l := by
  unfold latticeSpan
  rw [Int.natAbs_dvd]
  have h : k - l ∈ Ideal.span (latticeDiffs q) := Ideal.subset_span ⟨k, l, hk, hl, rfl⟩
  rw [← Submodule.IsPrincipal.span_singleton_generator (Ideal.span (latticeDiffs q)),
    Ideal.mem_span_singleton] at h
  exact h

/-- Every common divisor of the differences of support points divides the lattice span (so `latticeSpan` is the gcd). -/
theorem dvd_latticeSpan (q : ℤ → ℝ) {e : ℤ} (he : ∀ k l : ℤ, 0 < q k → 0 < q l → e ∣ k - l) :
    e ∣ (latticeSpan q : ℤ) := by
  unfold latticeSpan
  rw [Int.dvd_natAbs]
  have hmem := Submodule.IsPrincipal.generator_mem (Ideal.span (latticeDiffs q))
  have hle : Ideal.span (latticeDiffs q) ≤ Ideal.span {e} := by
    rw [Ideal.span_le]
    rintro x ⟨k, l, hk, hl, rfl⟩
    exact Ideal.mem_span_singleton.2 (he k l hk hl)
  exact Ideal.mem_span_singleton.1 (hle hmem)

/-- The lattice span is positive when the support has two distinct points. -/
theorem one_le_latticeSpan (q : ℤ → ℝ) {k l : ℤ} (hk : 0 < q k) (hl : 0 < q l) (hkl : k ≠ l) :
    1 ≤ latticeSpan q := by
  by_contra h
  have h0 : latticeSpan q = 0 := by omega
  have := latticeSpan_dvd q hk hl
  rw [h0] at this
  simp only [Nat.cast_zero, zero_dvd_iff] at this
  exact hkl (by omega)

/-- The lattice span lies in the subgroup of `ℤ` generated by the differences of support points. -/
theorem latticeSpan_mem (q : ℤ → ℝ) :
    (latticeSpan q : ℤ) ∈ Ideal.span (latticeDiffs q) := by
  unfold latticeSpan
  have hmem := Submodule.IsPrincipal.generator_mem (Ideal.span (latticeDiffs q))
  exact Ideal.mem_of_dvd _ (Int.dvd_natAbs.2 dvd_rfl) hmem

/-- Lemma A.3.  If the support of `q` is not a singleton then `d = latticeSpan q ≥ 1` and the real
zeros of `ε` lie in `(2π/d) ℤ`. -/
theorem lawDefect_eq_zero_mem_lattice (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hne : ∃ k l : ℤ, 0 < q k ∧ 0 < q l ∧ k ≠ l) :
    1 ≤ latticeSpan q ∧
      ∀ t : ℝ, lawDefect q t = 0 → ∃ n : ℤ, t = 2 * Real.pi / latticeSpan q * n := by
  obtain ⟨k₀, l₀, hk₀, hl₀, hkl⟩ := hne
  have hd := one_le_latticeSpan q hk₀ hl₀ hkl
  refine ⟨hd, fun t ht => ?_⟩
  have hre : (lawDefect q t).re = 0 := by rw [ht]; simp
  rw [lawDefect_re_real q hq0 hq1] at hre
  have hz0 : HasSum (fun k : ℤ => q k * (1 - Real.cos (k * t))) 0 := by
    rw [← hre]; exact (summable_one_sub_cos q hq0 hq1 t).hasSum
  have hz := fun k => congrFun ((hasSum_zero_iff_of_nonneg
    (fun k => mul_nonneg (hq0 k) (by linarith [Real.cos_le_one (k * t)]))).1 hz0) k
  have hcos : ∀ k : ℤ, 0 < q k → ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = k * t := by
    intro k hk
    have := hz k
    have hq : q k ≠ 0 := hk.ne'
    have h1 : 1 - Real.cos (k * t) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq
      · exact h
    exact (Real.cos_eq_one_iff _).1 (by linarith)
  let J : Ideal ℤ :=
    { carrier := {s : ℤ | ∃ n : ℤ, t * s = 2 * Real.pi * n}
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨n + m, by push_cast; linarith⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨n, hn⟩
        exact ⟨c * n, by simp only [smul_eq_mul]; push_cast; linear_combination (c : ℝ) * hn⟩ }
  have hle : Ideal.span (latticeDiffs q) ≤ J := by
    rw [Ideal.span_le]
    rintro x ⟨k, l, hk, hl, rfl⟩
    obtain ⟨n, hn⟩ := hcos k hk
    obtain ⟨m, hm⟩ := hcos l hl
    exact ⟨n - m, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := hle (latticeSpan_mem q)
  have hdpos : (0 : ℝ) < latticeSpan q := by exact_mod_cast hd
  refine ⟨n, ?_⟩
  simp only [Int.cast_natCast] at hn
  field_simp
  linarith


/-! ### Support in `ℤ≥0`: Lemma A.5 and the bound `‖ε‖ ≤ 2` -/

/-- For a law on `ℤ≥0` the terms of (A.1) are bounded by `q(k)` on `Im z ≥ 0`. -/
theorem lawChar_term_norm_le_of_nonneg_support (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k)
    (hsupp : ∀ k < 0, q k = 0) (z : ℂ) (hz : 0 ≤ z.im) (k : ℤ) :
    ‖(q k : ℂ) * cexp (I * z * k)‖ ≤ q k := by
  rw [norm_lawChar_term q hq0]
  rcases lt_or_ge k 0 with h | h
  · simp [hsupp k h]
  · have : (0:ℝ) ≤ k := by exact_mod_cast h
    have : Real.exp (-(z.im * k)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [hq0 k]

/-- For a law on `ℤ≥0`, `‖Q(z)‖ ≤ 1` on the closed upper half-plane. -/
theorem norm_lawChar_le_one (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < 0, q k = 0) (z : ℂ) (hz : 0 ≤ z.im) : ‖lawChar q z‖ ≤ 1 := by
  have hs : Summable fun k : ℤ => ‖(q k : ℂ) * cexp (I * z * k)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (lawChar_term_norm_le_of_nonneg_support q hq0 hsupp z hz) hq1.summable
  unfold lawChar
  calc ‖∑' k : ℤ, (q k : ℂ) * cexp (I * z * k)‖ ≤ ∑' k : ℤ, ‖(q k : ℂ) * cexp (I * z * k)‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℤ, q k := hs.tsum_le_tsum (lawChar_term_norm_le_of_nonneg_support q hq0 hsupp z hz)
        hq1.summable
    _ = 1 := hq1.tsum_eq

/-- For a law on `ℤ≥0`, `‖ε(z)‖ ≤ 2` on the closed upper half-plane. -/
theorem norm_lawDefect_le_two (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < 0, q k = 0) (z : ℂ) (hz : 0 ≤ z.im) : ‖lawDefect q z‖ ≤ 2 := by
  unfold lawDefect
  calc ‖1 - lawChar q z‖ ≤ ‖(1:ℂ)‖ + ‖lawChar q z‖ := norm_sub_le _ _
    _ ≤ 2 := by have := norm_lawChar_le_one q hq0 hq1 hsupp z hz; simp; linarith

/-- Lemma A.5.  If `X ≥ 0` almost surely and `q 0 < 1`, then `Re ε(z) > 0` for `Im z > 0`. -/
theorem lawDefect_re_pos (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hsupp : ∀ k < 0, q k = 0) (h0 : q 0 < 1) (z : ℂ) (hz : 0 < z.im) :
    0 < (lawDefect q z).re := by
  have hb := lawChar_term_norm_le_of_nonneg_support q hq0 hsupp z hz.le
  have hs : Summable fun k : ℤ => ‖(q k : ℂ) * cexp (I * z * k)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb hq1.summable
  have hex : ∃ k : ℤ, 0 < q k ∧ k ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ k, 0 < q k → k = 0 := fun k hk => by
      by_contra hk0; exact hcon ⟨k, hk, hk0⟩
    have : ∀ k, k ≠ 0 → q k = 0 := fun k hk => by
      by_contra h; exact hk (hcon' k (lt_of_le_of_ne (hq0 k) (Ne.symm h)))
    have h1 := hq1.tsum_eq
    rw [tsum_eq_single 0 this] at h1
    linarith
  obtain ⟨k, hk, hk0⟩ := hex
  have hkpos : 0 < k := by
    rcases lt_or_gt_of_ne hk0 with h | h
    · linarith [hsupp k h]
    · exact h
  have hlt : ‖(q k : ℂ) * cexp (I * z * k)‖ < q k := by
    rw [norm_lawChar_term q hq0]
    have : (0:ℝ) < k := by exact_mod_cast hkpos
    have : Real.exp (-(z.im * k)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    nlinarith
  have hQ : ‖lawChar q z‖ < 1 := by
    unfold lawChar
    calc ‖∑' k : ℤ, (q k : ℂ) * cexp (I * z * k)‖ ≤ ∑' k : ℤ, ‖(q k : ℂ) * cexp (I * z * k)‖ :=
          norm_tsum_le_tsum_norm hs
      _ < ∑' k : ℤ, q k := Summable.tsum_lt_tsum hb hlt hs hq1.summable
      _ = 1 := hq1.tsum_eq
  have : (lawChar q z).re ≤ ‖lawChar q z‖ := Complex.re_le_norm _
  unfold lawDefect
  simp
  linarith


end BipolarUniversality.CharFun
