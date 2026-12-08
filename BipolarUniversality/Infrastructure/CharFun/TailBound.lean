module

public import BipolarUniversality.Infrastructure.CharFun.LawChar

/-!
# Lemma A.2: Hölder bound for `Q` from a tail bound

For a law `q` on `ℤ≥-1` with tails `∑_{k ≥ n} q(k) ≤ C n^{-α}` (`α ∈ (0,1)`) we prove
`|Q(t) - 1| ≤ C' |t|^α` for all real `t` (`lawChar_sub_one_le`), with `C'` depending only on
`(C, α)`.  The proof is the summation by parts of the paper: the finite identity
`∑_{k ≥ 1} q(k) min(k, J) = ∑_{j = 1}^J S_j` (`tsum_mul_min_eq`) and the Bernoulli estimate
`∑_{j ≤ J} j^{-α} ≤ J^{1-α} / (1 - α)` (`sum_inv_rpow_le`).  The case `t < 0` is not treated
separately, since the bound `|e^{ikt} - 1| ≤ min(2, |k t|)` is even in `t`.
-/

@[expose] public section

open Complex Filter Topology

namespace BipolarUniversality.CharFun


/-- Auxiliary form of `if_pos`. -/
theorem if_pos_alt {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) : (if c then a else b) = a :=
  by simp [h]

/-- Auxiliary form of `if_neg`. -/
theorem if_neg_alt {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬c) : (if c then a else b) = b :=
  by simp [h]

/-- Abel summation: `∑' n, p n * min n J = ∑_{j < J} ∑' m, p (m + j + 1)`. -/
theorem tsum_mul_min_eq (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp : Summable p) (J : ℕ) :
    Summable (fun n : ℕ => p n * (min n J : ℕ)) ∧
    ∑' n : ℕ, p n * (min n J : ℕ) = ∑ j ∈ Finset.range J, ∑' m : ℕ, p (m + (j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    obtain ⟨ihs, ihe⟩ := ih
    have hs : Summable fun n : ℕ => p n * (min n (J + 1) : ℕ) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (Nat.cast_nonneg _)) (fun n => ?_)
        (hp.mul_right ((J + 1 : ℕ) : ℝ))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) (hp0 n)
    refine ⟨hs, ?_⟩
    set g : ℕ → ℝ := fun n => if J + 1 ≤ n then p n else 0 with hg
    have hgs : Summable g := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hp
      · simp only [hg]; split_ifs <;> simp [hp0 n]
      · simp only [hg]; split_ifs <;> simp [hp0 n]
    have hsplit : ∀ n : ℕ, p n * (min n (J + 1) : ℕ) = p n * (min n J : ℕ) + g n := by
      intro n
      simp only [hg]
      by_cases h : J + 1 ≤ n
      · rw [if_pos_alt h, min_eq_right h, min_eq_right (by omega)]
        push_cast; ring
      · rw [if_neg_alt h, min_eq_left (by omega), min_eq_left (by omega)]; ring
    simp_rw [hsplit]
    rw [ihs.tsum_add hgs, ihe, Finset.sum_range_succ]
    congr 1
    have h1 := Summable.sum_add_tsum_nat_add (J + 1) hgs
    have h2 : ∑ i ∈ Finset.range (J + 1), g i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [hg, Finset.mem_range] at hi ⊢
      rw [if_neg_alt (by omega)]
    rw [h2, zero_add] at h1
    rw [← h1]
    refine tsum_congr (fun m => ?_)
    simp only [hg]
    rw [if_pos_alt (by omega)]

/-- `∑_{j < J} (j+1)^(-α) ≤ J^(1-α)/(1-α)` for `α ∈ (0,1)`. -/
theorem sum_inv_rpow_le (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-α) ≤ (J : ℝ) ^ (1 - α) / (1 - α) := by
  induction J with
  | zero => simp [Real.zero_rpow (show (1 - α) ≠ 0 by linarith)]
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hx : (0:ℝ) < (J : ℝ) + 1 := by positivity
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / ((J : ℝ) + 1))) (by
      have : 1 / ((J : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hx]; linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
      linarith) (p := 1 - α) (by linarith) (by linarith)
    have h1 : (J : ℝ) = ((J : ℝ) + 1) * (1 + -(1 / ((J : ℝ) + 1))) := by field_simp; ring
    have h2 : (J : ℝ) ^ (1 - α) ≤ ((J : ℝ) + 1) ^ (1 - α) - (1 - α) * ((J : ℝ) + 1) ^ (-α) := by
      have hnn : (0:ℝ) ≤ 1 + -(1 / ((J : ℝ) + 1)) := by
        have : 1 / ((J : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hx]; linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
        linarith
      calc (J : ℝ) ^ (1 - α) = (((J : ℝ) + 1) * (1 + -(1 / ((J : ℝ) + 1)))) ^ (1 - α) := by
            rw [← h1]
        _ = ((J : ℝ) + 1) ^ (1 - α) * (1 + -(1 / ((J : ℝ) + 1))) ^ (1 - α) :=
            Real.mul_rpow hx.le hnn
        _ ≤ ((J : ℝ) + 1) ^ (1 - α) * (1 + (1 - α) * -(1 / ((J : ℝ) + 1))) := by gcongr
        _ = ((J : ℝ) + 1) ^ (1 - α) - (1 - α) * (((J : ℝ) + 1) ^ (1 - α) / ((J : ℝ) + 1)) := by
            field_simp; ring
        _ = _ := by
            rw [← Real.rpow_sub_one hx.ne']
            congr 3; ring
    push_cast
    have h3 : (1 - α) ≠ 0 := by linarith
    have : (1 - α) > 0 := by linarith
    calc ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-α) + ((J : ℝ) + 1) ^ (-α)
        ≤ (J : ℝ) ^ (1 - α) / (1 - α) + ((J : ℝ) + 1) ^ (-α) := by gcongr
      _ ≤ _ := by
        rw [div_add' _ _ _ h3, div_le_div_iff_of_pos_right this]
        nlinarith


/-- `‖e^{ix} - 1‖ ≤ min 2 |x|`. -/
theorem norm_cexp_sub_one_le_min (x : ℝ) : ‖cexp (I * x) - 1‖ ≤ min 2 |x| := by
  refine le_min ?_ ?_
  · calc ‖cexp (I * x) - 1‖ ≤ ‖cexp (I * x)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show (I * (x:ℂ)) = ((x:ℂ)) * I by ring, Complex.norm_exp_ofReal_mul_I]; norm_num
  · simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

/-- `Q(t) - 1 = ∑ q(k) (e^{ikt} - 1)`. -/
theorem lawChar_sub_one_eq (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    lawChar q t - 1 = ∑' k : ℤ, (q k : ℂ) * (cexp (I * (t : ℂ) * k) - 1) := by
  have h1 : HasSum (fun k : ℤ => (q k : ℂ)) 1 := by
    simpa using Complex.hasSum_ofReal.2 hq1
  have h2 := (summable_lawChar_term_real q hq0 hq1 t).hasSum.sub h1
  unfold lawChar
  rw [← h2.tsum_eq]
  exact tsum_congr fun k => by ring


/-- Lemma A.2 for `0 < |t| ≤ 1`. -/
theorem lawChar_sub_one_le_of_pos (α C : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (hsupp : ∀ k < -1, q k = 0)
    (htail : ∀ n : ℕ, 1 ≤ n → ∑' k : ℕ, q ((n : ℤ) + k) ≤ C * (n : ℝ) ^ (-α))
    (t : ℝ) (ht0 : 0 < |t|) (ht1 : |t| ≤ 1) :
    ‖lawChar q t - 1‖ ≤ (1 + 3 * C / (1 - α)) * |t| ^ α := by
  set τ : ℝ := |t| with hτ
  set b : ℤ → ℝ := fun k => q k * min 2 (τ * |(k : ℝ)|) with hbdef
  have hbnn : ∀ k, 0 ≤ b k := fun k => mul_nonneg (hq0 k) (le_min (by norm_num) (by positivity))
  have hb2 : ∀ k, b k ≤ 2 * q k := fun k => by
    simp only [hbdef]; nlinarith [hq0 k, min_le_left (2:ℝ) (τ * |(k : ℝ)|)]
  have hbs : Summable b := Summable.of_nonneg_of_le hbnn hb2 (hq1.summable.mul_left 2)
  have hterm : ∀ k : ℤ, ‖(q k : ℂ) * (cexp (I * (t : ℂ) * k) - 1)‖ ≤ b k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k)]
    have : I * (t : ℂ) * k = I * ((t * k : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    have h := norm_cexp_sub_one_le_min (t * k)
    simp only [hbdef]
    rw [abs_mul] at h
    exact mul_le_mul_of_nonneg_left h (hq0 k)
  rw [lawChar_sub_one_eq q hq0 hq1 t]
  refine (tsum_of_norm_bounded hbs.hasSum hterm).trans ?_
  -- split ℤ into ℕ and negatives
  have hb_nat : Summable fun n : ℕ => b (n : ℤ) := hbs.comp_injective Nat.cast_injective
  have hb_neg : Summable fun n : ℕ => b (-((n : ℤ) + 1)) := by
    refine hbs.comp_injective (i := fun n : ℕ => (-((n : ℤ) + 1))) ?_
    intro a c h; simpa using h
  rw [tsum_of_nat_of_neg_add_one hb_nat hb_neg]
  have hneg : ∑' n : ℕ, b (-((n : ℤ) + 1)) = b (-1) := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have : q (-((n : ℤ) + 1)) = 0 := hsupp _ (by
        have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        omega)
      simp only [hbdef, this, zero_mul]
  rw [hneg]
  have hq_le : q (-1) ≤ 1 := by
    have := le_hasSum hq1 (-1) (fun j _ => hq0 j)
    exact this
  have hb1 : b (-1) ≤ τ := by
    simp only [hbdef]
    calc q (-1) * min 2 (τ * |((-1 : ℤ) : ℝ)|) ≤ 1 * (τ * |((-1 : ℤ) : ℝ)|) := by
          apply mul_le_mul hq_le (min_le_right _ _) (le_min (by norm_num) (by positivity)) zero_le_one
      _ = τ := by simp
  -- the natural part
  set J : ℕ := ⌈2 / τ⌉₊ with hJ
  have hJ2 : 2 / τ ≤ J := Nat.le_ceil _
  have hJτ : 2 ≤ τ * J := by
    have := (div_le_iff₀ ht0).1 hJ2
    linarith
  set p : ℕ → ℝ := fun n => q (n : ℤ) with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => hq0 _
  have hps : Summable p := hq1.summable.comp_injective Nat.cast_injective
  obtain ⟨hms, hme⟩ := tsum_mul_min_eq p hp0 hps J
  have hnat : ∑' n : ℕ, b (n : ℤ) ≤ τ * ∑' n : ℕ, p n * (min n J : ℕ) := by
    rw [← tsum_mul_left]
    refine hb_nat.tsum_le_tsum (fun n => ?_) (hms.mul_left τ)
    simp only [hbdef, hp]
    have hmin : min 2 (τ * |((n : ℤ) : ℝ)|) ≤ τ * (min n J : ℕ) := by
      rcases le_total n J with h | h
      · rw [min_eq_left h]
        calc min 2 (τ * |((n : ℤ) : ℝ)|) ≤ τ * |((n : ℤ) : ℝ)| := min_le_right _ _
          _ = τ * (n : ℝ) := by simp
      · rw [min_eq_right h]
        exact (min_le_left _ _).trans hJτ
    calc q (n : ℤ) * min 2 (τ * |((n : ℤ) : ℝ)|) ≤ q (n : ℤ) * (τ * (min n J : ℕ)) :=
          mul_le_mul_of_nonneg_left hmin (hq0 _)
      _ = τ * (q (n : ℤ) * (min n J : ℕ)) := by ring
  rw [hme] at hnat
  have hS : ∑ j ∈ Finset.range J, ∑' m : ℕ, p (m + (j + 1)) ≤ ∑ j ∈ Finset.range J, C * ((j : ℝ) + 1) ^ (-α) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := htail (j + 1) (by omega)
    have e : ∀ m : ℕ, p (m + (j + 1)) = q (((j + 1 : ℕ) : ℤ) + m) := fun m => by
      simp only [hp]; congr 1; push_cast; ring
    simp_rw [e]
    simpa using this
  have hBern := sum_inv_rpow_le α hα0 hα1 J
  have hsumle : ∑ j ∈ Finset.range J, ∑' m : ℕ, p (m + (j + 1)) ≤ C * ((J : ℝ) ^ (1 - α) / (1 - α)) := by
    refine hS.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hBern hC.le
  have hτpos : 0 < τ := ht0
  have hJle : (J : ℝ) ≤ 3 / τ := by
    have h1 : (J : ℝ) < 2 / τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / τ := by rw [le_div_iff₀ hτpos]; linarith
    have : 3 / τ = 2 / τ + 1 / τ * 1 := by ring
    linarith
  have hJpow : (J : ℝ) ^ (1 - α) ≤ 3 * τ ^ (-(1 - α)) := by
    calc (J : ℝ) ^ (1 - α) ≤ (3 / τ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) hJle (by linarith)
      _ = 3 ^ (1 - α) * τ ^ (-(1 - α)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hτpos.le,
            ← Real.rpow_neg hτpos.le]
      _ ≤ 3 * τ ^ (-(1 - α)) := by
          gcongr
          calc (3:ℝ) ^ (1 - α) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := by norm_num
  have hτα : τ * τ ^ (-(1 - α)) = τ ^ α := by
    calc τ * τ ^ (-(1 - α)) = τ ^ (1 : ℝ) * τ ^ (-(1 - α)) := by rw [Real.rpow_one]
      _ = τ ^ ((1 : ℝ) + -(1 - α)) := (Real.rpow_add hτpos _ _).symm
      _ = τ ^ α := by congr 1; ring
  have hττ : τ ≤ τ ^ α := by
    have := Real.rpow_le_rpow_of_exponent_ge hτpos ht1 hα1.le
    simpa using this
  have hτ0' : 0 ≤ τ ^ (-(1 - α)) := Real.rpow_nonneg hτpos.le _
  have h1a : 0 < 1 - α := by linarith
  calc ∑' n : ℕ, b (n : ℤ) + b (-1) ≤ τ * (C * ((J : ℝ) ^ (1 - α) / (1 - α))) + τ := by
        have := mul_le_mul_of_nonneg_left hsumle hτpos.le
        linarith
    _ ≤ τ * (C * ((3 * τ ^ (-(1 - α))) / (1 - α))) + τ := by
        gcongr
    _ = (3 * C / (1 - α)) * (τ * τ ^ (-(1 - α))) + τ := by ring
    _ = (3 * C / (1 - α)) * τ ^ α + τ := by rw [hτα]
    _ ≤ _ := by
        have : 0 ≤ 3 * C / (1 - α) := by positivity
        nlinarith


/-- `‖Q(t) - 1‖ ≤ 2`. -/
theorem norm_lawChar_sub_one_le_two (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    ‖lawChar q t - 1‖ ≤ 2 := by
  rw [lawChar_sub_one_eq q hq0 hq1 t]
  have h2 : HasSum (fun k : ℤ => 2 * q k) 2 := by simpa using hq1.mul_left 2
  refine (tsum_of_norm_bounded h2 (fun k => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k)]
  have : I * (t : ℂ) * k = I * ((t * k : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  have := (norm_cexp_sub_one_le_min (t * k)).trans (min_le_left _ _)
  nlinarith [hq0 k]

/-- Lemma A.2.  If `P(X ∈ ℤ≥-1) = 1` and the tails satisfy `∑_{k ≥ n} q(k) ≤ C n^{-α}` for
`n ≥ 1` with `α ∈ (0,1)`, then `|Q(t) - 1| ≤ C' |t|^α` for all real `t`, with `C'` depending only on
`(C, α)`. -/
theorem lawChar_sub_one_le (α C : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ q : ℤ → ℝ, (∀ k, 0 ≤ q k) → HasSum q 1 → (∀ k < -1, q k = 0) →
      (∀ n : ℕ, 1 ≤ n → ∑' k : ℕ, q ((n : ℤ) + k) ≤ C * (n : ℝ) ^ (-α)) →
      ∀ t : ℝ, ‖lawChar q t - 1‖ ≤ C' * |t| ^ α := by
  refine ⟨3 + 3 * C / (1 - α), by have : 0 < 1 - α := by linarith
                                  positivity, ?_⟩
  intro q hq0 hq1 hsupp htail t
  have h1a : 0 < 1 - α := by linarith
  have hpos : 0 ≤ 3 * C / (1 - α) := by positivity
  rcases (abs_nonneg t).eq_or_lt with h0 | hpos'
  · have : t = 0 := abs_eq_zero.1 h0.symm
    subst this
    rw [lawChar_sub_one_eq q hq0 hq1 0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self, norm_zero,
      tsum_zero, abs_zero]
    have : (0:ℝ) ≤ 0 ^ α := Real.rpow_nonneg le_rfl α
    positivity
  · rcases le_or_gt |t| 1 with h1 | h1
    · refine (lawChar_sub_one_le_of_pos α C hα0 hα1 hC q hq0 hq1 hsupp htail t hpos' h1).trans ?_
      gcongr
      linarith
    · have h2 := norm_lawChar_sub_one_le_two q hq0 hq1 t
      have h3 : 1 ≤ |t| ^ α := Real.one_le_rpow h1.le hα0.le
      have : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
      nlinarith


end BipolarUniversality.CharFun
