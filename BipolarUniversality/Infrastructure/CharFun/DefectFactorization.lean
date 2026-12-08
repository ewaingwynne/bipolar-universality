module

public import BipolarUniversality.Infrastructure.CharFun.LawChar
public import BipolarUniversality.Infrastructure.CharFun.FejerKernel

/-!
# The factorization (A.16) of `ε` in the proof of Lemma A.8

For a law `q` on `ℤ` with `E e^{ξ₀ X⁻} < ∞` and `E X = 0` (`HasSum (fun k => k * q k) 0`, which
includes `E|X| < ∞`), put `u = e^{iz}`, `A(u) = ∑_{n ≥ 1} q(n) K_n(u)` (`seriesA`) and
`B(v) = ∑_{m ≥ 1} q(-m) K_m(v)` (`seriesB`).  We prove

* `lawDefect_factor` : `ε(z) = -((1 - u)²/u) (A(u) + B(u⁻¹))` for `0 < Im z ≤ ξ₀/2`
  (equation (A.16), here without any use of a harmonic minimum principle);
* `continuousOn_seriesB` : `B` is continuous on the closed disc of radius `e^{ξ₀/2}`;
* `seriesB_one_re_pos` : `B(1) = ½ ∑ m² q(-m) > 0` when `X` is non-constant (the paper's
  `B(1) > 0`, which uses `P(X < 0) > 0` from `E X = 0` and non-constancy: `exists_neg_support`).
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- `A(u) = ∑_{n ≥ 1} q(n) K_n(u)`. -/
noncomputable def seriesA (q : ℤ → ℝ) (u : ℂ) : ℂ := ∑' n : ℕ, (q n : ℂ) * fejerK n u

/-- `B(v) = ∑_{m ≥ 1} q(-m) K_m(v)`. -/
noncomputable def seriesB (q : ℤ → ℝ) (v : ℂ) : ℂ := ∑' m : ℕ, (q (-(m : ℤ)) : ℂ) * fejerK m v

/-- `∑ n q(n) < ∞` from `E|X| < ∞`. -/
theorem summable_nat_pos (q : ℤ → ℝ) (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) :
    Summable fun n : ℕ => (n : ℝ) * q n := by
  have := hmean.summable.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  simpa [Function.comp_def] using this

/-- `∑ m q(-m) m < ∞` from `E|X| < ∞`. -/
theorem summable_nat_neg (q : ℤ → ℝ) (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) :
    Summable fun m : ℕ => (m : ℝ) * q (-(m : ℤ)) := by
  have := hmean.summable.comp_injective (i := fun m : ℕ => -(m : ℤ)) (by intro a b h; simpa using h)
  have := this.neg
  simpa [Function.comp_def] using this

/-- The exponential moment of the negative part, along `m ↦ -m`. -/
theorem summable_exp_neg (q : ℤ → ℝ) (ξ₀ : ℝ)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0)) :
    Summable fun m : ℕ => q (-(m : ℤ)) * Real.exp (ξ₀ * m) := by
  have := hexp.comp_injective (i := fun m : ℕ => -(m : ℤ)) (by intro a b h; simpa using h)
  refine this.congr (fun m => ?_)
  simp

/-- The radius `R = e^{ξ₀/2} > 1` (the paper's `R ∈ (1, r₀)`, with `r₀ = e^{ξ₀}`). -/
noncomputable def growthRadius (ξ₀ : ℝ) : ℝ := Real.exp (ξ₀ / 2)

/-- `1 ≤ R`. -/
theorem one_le_growthRadius {ξ₀ : ℝ} (h : 0 < ξ₀) : 1 ≤ growthRadius ξ₀ := by
  unfold growthRadius; exact Real.one_le_exp (by linarith)

/-- `m² R^m ≤ (8/ξ₀²) e^{ξ₀ m}`. -/
theorem sq_growth_le (ξ₀ : ℝ) (h : 0 < ξ₀) (m : ℕ) :
    (m : ℝ) ^ 2 * growthRadius ξ₀ ^ m ≤ 8 / ξ₀ ^ 2 * Real.exp (ξ₀ * m) := by
  unfold growthRadius
  have h1 : Real.exp (ξ₀ / 2) ^ m = Real.exp (ξ₀ / 2 * m) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 := Real.quadratic_le_exp_of_nonneg (x := ξ₀ / 2 * m) (by positivity)
  have h3 : Real.exp (ξ₀ * m) = Real.exp (ξ₀ / 2 * m) * Real.exp (ξ₀ / 2 * m) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h3]
  have hpos := Real.exp_pos (ξ₀ / 2 * m)
  have hx : 0 ≤ ξ₀ / 2 * m := by positivity
  have hξ : 0 < ξ₀ ^ 2 := by positivity
  have hm : (m : ℝ) ^ 2 ≤ 8 / ξ₀ ^ 2 * Real.exp (ξ₀ / 2 * m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hξ]
    nlinarith [sq_nonneg (ξ₀ / 2 * m), sq_nonneg ξ₀]
  calc (m : ℝ) ^ 2 * Real.exp (ξ₀ / 2 * m) ≤ 8 / ξ₀ ^ 2 * Real.exp (ξ₀ / 2 * m) * Real.exp (ξ₀ / 2 * m) :=
        mul_le_mul_of_nonneg_right hm hpos.le
    _ = _ := by ring


/-- The series defining `A(u)` converges for `‖u‖ < 1`. -/
theorem summable_seriesA_terms (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (u : ℂ) (hu : ‖u‖ < 1) :
    Summable fun n : ℕ => (q n : ℂ) * fejerK n u := by
  have hs := (summable_nat_pos q hmean).mul_right (1 / 2 + 1 / (1 - ‖u‖))
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 n)]
  have := norm_fejerK_le_of_lt_one n u ‖u‖ le_rfl hu
  calc q n * ‖fejerK n u‖ ≤ q n * (n * (1 / 2 + 1 / (1 - ‖u‖))) :=
        mul_le_mul_of_nonneg_left this (hq0 n)
    _ = _ := by ring

/-- Term bound for the series `B`. -/
theorem norm_seriesB_term_le (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (ξ₀ : ℝ) (hξ : 0 < ξ₀) (v : ℂ)
    (hv : ‖v‖ ≤ growthRadius ξ₀) (m : ℕ) :
    ‖(q (-(m : ℤ)) : ℂ) * fejerK m v‖ ≤ 16 / ξ₀ ^ 2 * (q (-(m : ℤ)) * Real.exp (ξ₀ * m)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 _)]
  have h1 := norm_fejerK_le_of_ge_one m v _ hv (one_le_growthRadius hξ)
  have h2 := sq_growth_le ξ₀ hξ m
  have hq := hq0 (-(m : ℤ))
  calc q (-(m : ℤ)) * ‖fejerK m v‖ ≤ q (-(m : ℤ)) * (2 * m ^ 2 * growthRadius ξ₀ ^ m) :=
        mul_le_mul_of_nonneg_left h1 hq
    _ = q (-(m : ℤ)) * (2 * ((m : ℝ) ^ 2 * growthRadius ξ₀ ^ m)) := by ring
    _ ≤ q (-(m : ℤ)) * (2 * (8 / ξ₀ ^ 2 * Real.exp (ξ₀ * m))) := by gcongr
    _ = _ := by ring

/-- Summable majorant for the series `B`. -/
theorem summable_seriesB_bound (q : ℤ → ℝ)
    (ξ₀ : ℝ) (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0)) :
    Summable fun m : ℕ => 16 / ξ₀ ^ 2 * (q (-(m : ℤ)) * Real.exp (ξ₀ * m)) :=
  (summable_exp_neg q ξ₀ hexp).mul_left _

/-- `B` is continuous on the closed disc of radius `R`. -/
theorem continuousOn_seriesB (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0)) :
    ContinuousOn (seriesB q) (Metric.closedBall 0 (growthRadius ξ₀)) := by
  unfold seriesB
  refine continuousOn_tsum (fun m => ?_) (summable_seriesB_bound q ξ₀ hexp) (fun m v hv => ?_)
  · exact (continuous_const.mul (differentiable_fejerK m).continuous).continuousOn
  · exact norm_seriesB_term_le q hq0 ξ₀ hξ v (by simpa using hv) m


/-- A non-constant law with mean zero charges the negative integers. -/
theorem exists_neg_support (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (hnc : ∀ k, q k ≠ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < q (-(m : ℤ)) := by
  by_contra hcon
  have hneg : ∀ m : ℕ, 1 ≤ m → q (-(m : ℤ)) = 0 := fun m hm => by
    by_contra h
    exact hcon ⟨m, hm, lt_of_le_of_ne (hq0 _) (Ne.symm h)⟩
  have h1 : Summable fun n : ℕ => (n : ℝ) * q n := summable_nat_pos q hmean
  have h2 : Summable fun n : ℕ => (((n : ℤ) : ℝ)) * q (n : ℤ) := by simpa using h1
  have h3 : Summable fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ)) * q (-((n : ℤ) + 1)) := by
    have := hmean.summable.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro a b h; simpa using h)
    exact this
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => (k : ℝ) * q k) h2 h3
  rw [hmean.tsum_eq] at hsplit
  have hneg' : ∀ n : ℕ, q (-((n : ℤ) + 1)) = 0 := fun n => by
    have := hneg (n + 1) (by omega)
    push_cast at this
    exact this
  have hz : ∑' n : ℕ, (((-((n : ℤ) + 1) : ℤ) : ℝ)) * q (-((n : ℤ) + 1)) = 0 := by
    have : ∀ n : ℕ, (((-((n : ℤ) + 1) : ℤ) : ℝ)) * q (-((n : ℤ) + 1)) = 0 := fun n => by
      rw [hneg' n]; simp
    exact (tsum_congr this).trans tsum_zero
  rw [hz, add_zero] at hsplit
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * q n := fun n => mul_nonneg (Nat.cast_nonneg n) (hq0 n)
  have e0 : ∑' n : ℕ, (n : ℝ) * q n = 0 := by
    simp only [Int.cast_natCast] at hsplit
    exact hsplit.symm
  have hz2 : HasSum (fun n : ℕ => (n : ℝ) * q n) 0 := by
    have := h1.hasSum
    rwa [e0] at this
  have hzero := hasSum_zero_iff_of_nonneg hnn |>.1 hz2
  have hq_zero : ∀ n : ℕ, 1 ≤ n → q n = 0 := fun n hn => by
    have := congrFun hzero n
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · have : (n : ℝ) = 0 := h
      have : n = 0 := by exact_mod_cast this
      omega
    · exact h
  have hall : ∀ k : ℤ, k ≠ 0 → q k = 0 := fun k hk => by
    rcases lt_or_gt_of_ne hk with h | h
    · have := hneg (-k).toNat (by omega)
      have e : -(((-k).toNat : ℕ) : ℤ) = k := by omega
      rw [e] at this; exact this
    · have := hq_zero k.toNat (by omega)
      have e : ((k.toNat : ℕ) : ℤ) = k := by omega
      rw [e] at this; exact this
  have : q 0 = 1 := by
    have := hq1.tsum_eq
    rw [tsum_eq_single 0 hall] at this
    exact this
  exact hnc 0 this


/-- The series defining `B(v)` converges for `‖v‖ ≤ R`. -/
theorem summable_seriesB_terms (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0)) (v : ℂ)
    (hv : ‖v‖ ≤ growthRadius ξ₀) : Summable fun m : ℕ => (q (-(m : ℤ)) : ℂ) * fejerK m v :=
  Summable.of_norm_bounded (summable_seriesB_bound q ξ₀ hexp) (fun m => norm_seriesB_term_le q hq0 ξ₀ hξ v hv m)

/-- `Re B(1) > 0`. -/
theorem seriesB_one_re_pos (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (hnc : ∀ k, q k ≠ 1) :
    0 < (seriesB q 1).re := by
  have hs := summable_seriesB_terms q hq0 ξ₀ hξ hexp 1 (by simpa using one_le_growthRadius hξ)
  unfold seriesB
  rw [Complex.re_tsum hs]
  have hterm : ∀ m : ℕ, ((q (-(m : ℤ)) : ℂ) * fejerK m 1).re = q (-(m : ℤ)) * ((m : ℝ) ^ 2 / 2) := by
    intro m
    rw [fejerK_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [hterm]
  obtain ⟨m, hm1, hm⟩ := exists_neg_support q hq0 hq1 hmean hnc
  have hs' : Summable fun m : ℕ => q (-(m : ℤ)) * ((m : ℝ) ^ 2 / 2) := by
    have := (Complex.hasSum_re hs.hasSum).summable
    simpa only [hterm] using this
  refine Summable.tsum_pos hs' (fun i => by have := hq0 (-(i : ℤ)); positivity) m ?_
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  positivity


/-- Splitting a sum over `ℤ` into `ℕ` and `-ℕ`. -/
theorem tsum_int_split_complex (f : ℤ → ℂ) (hf : Summable f) :
    ∑' k : ℤ, f k = ∑' n : ℕ, f (n : ℤ) + ∑' m : ℕ, f (-(m : ℤ)) - f 0 := by
  have h1 : Summable fun n : ℕ => f (n : ℤ) := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => f (-((n : ℤ) + 1)) := by
    refine hf.comp_injective (i := fun n : ℕ => (-((n : ℤ) + 1))) ?_
    intro a c h; simpa using h
  have h3 : Summable fun m : ℕ => f (-(m : ℤ)) :=
    hf.comp_injective (i := fun m : ℕ => -(m : ℤ)) (by intro a b h; simpa using h)
  rw [tsum_of_nat_of_neg_add_one (f := f) h1 h2]
  have := (Summable.tsum_eq_zero_add (f := fun m : ℕ => f (-(m : ℤ))) h3)
  simp only [Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one] at this
  rw [this]
  ring

/-- `∑ n q(n) = ∑ m q(-m) m` (equation (A.12)). -/
theorem mean_eq (q : ℤ → ℝ) (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) :
    ∑' n : ℕ, (n : ℝ) * q n = ∑' m : ℕ, (m : ℝ) * q (-(m : ℤ)) := by
  have h2 : Summable fun n : ℕ => (((n : ℤ) : ℝ)) * q (n : ℤ) := by
    simpa using summable_nat_pos q hmean
  have h3 : Summable fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ)) * q (-((n : ℤ) + 1)) :=
    hmean.summable.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro a b h; simpa using h)
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => (k : ℝ) * q k) h2 h3
  rw [hmean.tsum_eq] at hsplit
  have hs := summable_nat_neg q hmean
  have h4 := Summable.tsum_eq_zero_add hs
  simp only [Nat.cast_zero, neg_zero, zero_mul, zero_add] at h4
  rw [h4]
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one] at hsplit
  have : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) * q (-((n + 1 : ℕ) : ℤ)) =
      -∑' n : ℕ, (-((n : ℝ) + 1)) * q (-((n : ℤ) + 1)) := by
    rw [← tsum_neg]
    refine tsum_congr (fun n => ?_)
    push_cast; ring
  rw [this]
  linarith


/-- `e^{izk} = (e^{iz})^k`. -/
theorem lawChar_term_eq_zpow (q : ℤ → ℝ) (z : ℂ) (k : ℤ) :
    (q k : ℂ) * cexp (I * z * k) = (q k : ℂ) * cexp (I * z) ^ k := by
  rw [show I * z * (k : ℂ) = (k : ℂ) * (I * z) by ring, Complex.exp_int_mul]

/-- `ε(z) = ∑_k q(k) (1 - (e^{iz})^k)` for `0 ≤ Im z ≤ ξ₀`. -/
theorem hasSum_lawDefect_zpow (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (z : ℂ) (hz : 0 ≤ z.im) (hzξ : z.im ≤ ξ₀) :
    HasSum (fun k : ℤ => (q k : ℂ) * (1 - cexp (I * z) ^ k)) (lawDefect q z) := by
  set u : ℂ := cexp (I * z) with hu
  have hT : Summable fun k : ℤ => (q k : ℂ) * u ^ k := by
    have := (lawChar_strip q hq0 ξ₀ hexp ξ₀ le_rfl).1 z ⟨hz, hzξ⟩
    have h2 := Summable.of_norm this
    refine h2.congr (fun k => ?_)
    exact lawChar_term_eq_zpow q z k
  have h1 : HasSum (fun k : ℤ => (q k : ℂ)) 1 := by simpa using Complex.hasSum_ofReal.2 hq1
  have := h1.sub hT.hasSum
  have e : lawDefect q z = 1 - ∑' k : ℤ, (q k : ℂ) * u ^ k := by
    unfold lawDefect lawChar
    congr 1
    exact tsum_congr (fun k => lawChar_term_eq_zpow q z k)
  rw [e]
  convert this using 1
  funext k; ring

/-- Equation (A.16): `ε(z) = -((1 - u)²/u)(A(u) + B(u⁻¹))`, `u = e^{iz}`. -/
theorem lawDefect_factor (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1)
    (ξ₀ : ℝ) (hξ : 0 < ξ₀)
    (hexp : Summable fun k : ℤ => q k * Real.exp (ξ₀ * max (-(k : ℝ)) 0))
    (hmean : HasSum (fun k : ℤ => (k : ℝ) * q k) 0) (z : ℂ) (hz : 0 < z.im)
    (hzR : z.im ≤ ξ₀ / 2) :
    lawDefect q z = -((1 - cexp (I * z)) ^ 2 / cexp (I * z)) *
      (seriesA q (cexp (I * z)) + seriesB q (cexp (I * z))⁻¹) := by
  set u : ℂ := cexp (I * z) with hu
  have hunorm : ‖u‖ = Real.exp (-z.im) := by
    rw [hu, Complex.norm_exp]; simp
  have hu1 : ‖u‖ < 1 := by rw [hunorm]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have huinv : ‖u⁻¹‖ ≤ growthRadius ξ₀ := by
    rw [norm_inv, hunorm, ← Real.exp_neg, neg_neg]
    unfold growthRadius
    exact Real.exp_le_exp.2 hzR
  have hfsum := hasSum_lawDefect_zpow q hq0 hq1 ξ₀ hexp z hz.le (by linarith)
  set f : ℤ → ℂ := fun k => (q k : ℂ) * (1 - u ^ k) with hf
  -- series A and B
  have hA := summable_seriesA_terms q hq0 hmean u hu1
  have hB := summable_seriesB_terms q hq0 ξ₀ hξ hexp u⁻¹ huinv
  have hmp : Summable fun n : ℕ => ((n : ℝ) * q n : ℝ) := summable_nat_pos q hmean
  have hmm : Summable fun m : ℕ => ((m : ℝ) * q (-(m : ℤ)) : ℝ) := summable_nat_neg q hmean
  have hmpC : HasSum (fun n : ℕ => (((n : ℝ) * q n : ℝ) : ℂ)) ((∑' n : ℕ, (n : ℝ) * q n : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.2 hmp.hasSum
  have hmmC : HasSum (fun m : ℕ => (((m : ℝ) * q (-(m : ℤ)) : ℝ) : ℂ))
      ((∑' m : ℕ, (m : ℝ) * q (-(m : ℤ)) : ℝ) : ℂ) := Complex.hasSum_ofReal.2 hmm.hasSum
  set P : ℂ := (1 - u) ^ 2 / u with hP
  set μ : ℝ := ∑' n : ℕ, (n : ℝ) * q n with hμ
  have hμ' : ∑' m : ℕ, (m : ℝ) * q (-(m : ℤ)) = μ := (mean_eq q hmean).symm
  rw [hμ'] at hmmC
  have hfn : ∀ n : ℕ, f (n : ℤ) = -P * ((q n : ℂ) * fejerK n u)
      - ((u - u⁻¹) / 2) * (((n : ℝ) * q n : ℝ) : ℂ) := by
    intro n
    have := fejerK_identity n u hu0
    simp only [hf, zpow_natCast]
    push_cast
    linear_combination (-(q n : ℂ)) * this
  have hfm : ∀ m : ℕ, f (-(m : ℤ)) = -P * ((q (-(m : ℤ)) : ℂ) * fejerK m u⁻¹)
      + ((u - u⁻¹) / 2) * (((m : ℝ) * q (-(m : ℤ)) : ℝ) : ℂ) := by
    intro m
    have := fejerK_identity_inv m u hu0
    simp only [hf, zpow_neg, zpow_natCast, ← inv_pow]
    push_cast
    linear_combination (-(q (-(m : ℤ)) : ℂ)) * this
  have hsumA : HasSum (fun n : ℕ => f (n : ℤ)) (-P * seriesA q u - ((u - u⁻¹) / 2) * (μ : ℂ)) := by
    have := (hA.hasSum.mul_left (-P)).sub (hmpC.mul_left ((u - u⁻¹) / 2))
    convert this using 1
    · funext n; exact hfn n
    · rfl
  have hsumB : HasSum (fun m : ℕ => f (-(m : ℤ)))
      (-P * seriesB q u⁻¹ + ((u - u⁻¹) / 2) * (μ : ℂ)) := by
    have := (hB.hasSum.mul_left (-P)).add (hmmC.mul_left ((u - u⁻¹) / 2))
    convert this using 1
    · funext m; exact hfm m
    · rfl
  have hsplit := tsum_int_split_complex f hfsum.summable
  rw [hfsum.tsum_eq, hsumA.tsum_eq, hsumB.tsum_eq] at hsplit
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hsplit
  rw [hsplit]
  ring


end BipolarUniversality.CharFun
