module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Core

/-!
# Geometric sums and product weights (§1.4 examples)
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BipolarUniversality.Examples

open BipolarBusemann

theorem hasSum_geo0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 0 * r ^ n) (1 / (1 - r)) := by
  have := hasSum_geometric_of_lt_one h0 h1
  simpa [one_div] using this

theorem hasSum_geo1 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) (r / (1 - r) ^ 2) := by
  simpa using hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

theorem summable_geo (k : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) :=
  summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

theorem hasSum_geo2 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
  have s0 := hasSum_geo0 h0 h1
  have s1 := hasSum_geo1 h0 h1
  have s2 := (summable_geo 2 h0 h1).hasSum
  set a := ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n with ha
  have hsh : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ 2 * r ^ (n + 1)) a := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) 1).2 s2
    simpa using this
  have hsh2 : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ 2 * r ^ (n + 1))
      (r * (a + 2 * (r / (1 - r) ^ 2) + 1 / (1 - r))) := by
    have := ((s2.add (s1.mul_left 2)).add s0).mul_left r
    convert this using 1
    funext n
    push_cast
    simp only [pow_one, pow_zero, one_mul]
    ring
  have hr : (0 : ℝ) < 1 - r := by linarith
  have e := hsh.unique hsh2
  have : a = r * (1 + r) / (1 - r) ^ 3 := by
    field_simp at e ⊢
    nlinarith [e]
  rw [← this]; exact s2

/-- The tail geometric sequence `0, r, r², …` shifted: `t r n = r ^ n` for `n ≥ 1`, `0` at `n = 0`. -/
def tailGeo (r : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else r ^ n

theorem tailGeo_moment (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (n : ℕ) :
    (n : ℝ) ^ k * tailGeo r n = (n : ℝ) ^ k * r ^ n := by
  unfold tailGeo
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [Nat.pos_iff_ne_zero.1 hk]
  · simp [h.ne']

theorem tailGeo_nonneg {r : ℝ} (h0 : 0 ≤ r) (n : ℕ) : 0 ≤ tailGeo r n := by
  unfold tailGeo; split_ifs <;> positivity

theorem hasSum_tail0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 0 * tailGeo r n) (r / (1 - r)) := by
  have := (hasSum_geo0 h0 h1).update 0 0
  have hr : (1 - r) ≠ 0 := by linarith
  convert this using 1
  · funext n
    by_cases hn : n = 0
    · subst hn; simp [tailGeo]
    · simp [tailGeo, hn]
  · simp; field_simp; ring

theorem hasSum_tail1 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 1 * tailGeo r n) (r / (1 - r) ^ 2) := by
  simpa only [tailGeo_moment 1 le_rfl] using hasSum_geo1 h0 h1

theorem hasSum_tail2 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * tailGeo r n) (r * (1 + r) / (1 - r) ^ 3) := by
  simpa only [tailGeo_moment 2 (by norm_num)] using hasSum_geo2 h0 h1

theorem summable_tail3 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ 3 * tailGeo r n) := by
  simpa only [tailGeo_moment 3 (by norm_num)] using summable_geo 3 h0 h1

theorem enn_moment (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) (k : ℕ) {m : ℝ}
    (hs : HasSum (fun n : ℕ => (n : ℝ) ^ k * P n) m) :
    ∑' n : ℕ, (n : ℝ≥0∞) ^ k * ENNReal.ofReal (P n) = ENNReal.ofReal m := by
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ k * P n := fun n => mul_nonneg (by positivity) (hP n)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

theorem enn_moment_lt_top (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) (k : ℕ)
    (hs : Summable (fun n : ℕ => (n : ℝ) ^ k * P n)) :
    ∑' n : ℕ, (n : ℝ≥0∞) ^ k * ENNReal.ofReal (P n) ≠ ⊤ := by
  rw [enn_moment P hP k hs.hasSum]; exact ENNReal.ofReal_ne_top

theorem tsum_pq (P Q : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) (a b : ℕ) :
    ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ a * (p.2 : ℝ≥0∞) ^ b) * ENNReal.ofReal (P p.1 * Q p.2) =
      (∑' n : ℕ, (n : ℝ≥0∞) ^ a * ENNReal.ofReal (P n)) *
        (∑' n : ℕ, (n : ℝ≥0∞) ^ b * ENNReal.ofReal (Q n)) := by
  have : ∀ p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ a * (p.2 : ℝ≥0∞) ^ b) * ENNReal.ofReal (P p.1 * Q p.2) =
      ((p.1 : ℝ≥0∞) ^ a * ENNReal.ofReal (P p.1)) * ((p.2 : ℝ≥0∞) ^ b * ENNReal.ofReal (Q p.2)) := by
    intro p; rw [ENNReal.ofReal_mul (hP _)]; ring
  simp only [this]
  refine (tsum_prod (f := fun i j : ℕ => ((i : ℝ≥0∞) ^ a * ENNReal.ofReal (P i)) *
    ((j : ℝ≥0∞) ^ b * ENNReal.ofReal (Q j)))).trans ?_
  simp only [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

section prod

variable (P Q : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) (hQ : ∀ n, 0 ≤ Q n) (ω' : ℕ → ℕ → ℝ≥0)
  (hω : ∀ i j, (ω' i j : ℝ≥0∞) = ENNReal.ofReal (P i * Q j))

include hP hQ hω in
theorem prod_data (a b : ℕ) {m n : ℝ} (hm : HasSum (fun n : ℕ => (n : ℝ) ^ a * P n) m)
    (hn : HasSum (fun n : ℕ => (n : ℝ) ^ b * Q n) n) :
    ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ a * (p.2 : ℝ≥0∞) ^ b) * ω' p.1 p.2 = ENNReal.ofReal (m * n) := by
  simp only [hω]
  rw [tsum_pq P Q hP, enn_moment P hP a hm, enn_moment Q hQ b hn,
    ← ENNReal.ofReal_mul (hm.nonneg fun n => mul_nonneg (by positivity) (hP n))]

include hP hQ hω in
theorem prod_data_top (a b : ℕ) (hm : Summable (fun n : ℕ => (n : ℝ) ^ a * P n))
    (hn : Summable (fun n : ℕ => (n : ℝ) ^ b * Q n)) :
    ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ a * (p.2 : ℝ≥0∞) ^ b) * ω' p.1 p.2 ≠ ⊤ := by
  simp only [hω]
  rw [tsum_pq P Q hP]
  exact ENNReal.mul_ne_top (enn_moment_lt_top P hP a hm) (enn_moment_lt_top Q hQ b hn)

end prod

theorem exists_weights_prod (P Q : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) (hQ : ∀ n, 0 ≤ Q n)
    (ω' : ℕ → ℕ → ℝ≥0) (hω : ∀ i j, (ω' i j : ℝ≥0∞) = ENNReal.ofReal (P i * Q j))
    (hnd : ∃ i j, i ≠ j ∧ ω' i j ≠ 0)
    {p0 p1 p2 q0 q1 q2 : ℝ}
    (hp0 : HasSum (fun n : ℕ => (n : ℝ) ^ 0 * P n) p0)
    (hp1 : HasSum (fun n : ℕ => (n : ℝ) ^ 1 * P n) p1)
    (hp2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * P n) p2)
    (hp3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * P n))
    (hq0 : HasSum (fun n : ℕ => (n : ℝ) ^ 0 * Q n) q0)
    (hq1 : HasSum (fun n : ℕ => (n : ℝ) ^ 1 * Q n) q1)
    (hq2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * Q n) q2)
    (hq3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * Q n))
    (e1 : p1 * q0 = 1) (e2 : p0 * q1 = 1) :
    ∃ W : Weights, (∀ a b : ℕ+, W.ω a b = ω' a.natPred b.natPred) ∧
      W.nuMass .east = ENNReal.ofReal (1 / (1 + p0 * q0)) ∧
      (∀ x y : ℕ, W.nuMass (.face x y) = ENNReal.ofReal (1 / (1 + p0 * q0)) * ω' y x) ∧
      W.rho = -(1 + p1 * q1) / (Real.sqrt (1 + p0 * q2) * Real.sqrt (1 + p2 * q0)) := by
  have nn : ∀ (k : ℕ) (R : ℕ → ℝ) (m : ℝ), (∀ n, 0 ≤ R n) →
      HasSum (fun n : ℕ => (n : ℝ) ^ k * R n) m → 0 ≤ m := fun k R m hR h =>
    h.nonneg fun n => mul_nonneg (by positivity) (hR n)
  have P0 := nn _ _ _ hP hp0
  have P2 := nn _ _ _ hP hp2
  have P1 := nn _ _ _ hP hp1
  have Q0 := nn _ _ _ hQ hq0
  have Q1 := nn _ _ _ hQ hq1
  have Q2 := nn _ _ _ hQ hq2
  refine exists_weights_rho ω' hnd (p0 * q0) (p2 * q0) (p0 * q2) (p1 * q1)
    (mul_nonneg P0 Q0) (mul_nonneg P2 Q0) (mul_nonneg P0 Q2) (mul_nonneg P1 Q1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using prod_data P Q hP hQ ω' hω 0 0 hp0 hq0
  · simpa [e1] using prod_data P Q hP hQ ω' hω 1 0 hp1 hq0
  · simpa [e2] using prod_data P Q hP hQ ω' hω 0 1 hp0 hq1
  · simpa using prod_data P Q hP hQ ω' hω 2 0 hp2 hq0
  · simpa using prod_data P Q hP hQ ω' hω 0 2 hp0 hq2
  · simpa using prod_data P Q hP hQ ω' hω 1 1 hp1 hq1
  · have a1 := prod_data_top P Q hP hQ ω' hω 3 0 hp3 (by simpa using hq0.summable)
    have a2 := prod_data_top P Q hP hQ ω' hω 0 3 (by simpa using hp0.summable) hq3
    simp only [pow_zero, mul_one, one_mul] at a1 a2
    simp only [add_mul, tsum_add]
    exact ENNReal.add_ne_top.2 ⟨a1, a2⟩

theorem hω_of_real (ω' : ℕ → ℕ → ℝ≥0) (P Q : ℕ → ℝ) (h : ∀ i j, (ω' i j : ℝ) = P i * Q j) (i j : ℕ) :
    (ω' i j : ℝ≥0∞) = ENNReal.ofReal (P i * Q j) := by
  rw [← h, ENNReal.ofReal_coe_nnreal]

theorem hasSum_scale {k : ℕ} {f : ℕ → ℝ} {m : ℝ} (h : HasSum (fun n : ℕ => (n : ℝ) ^ k * f n) m)
    (c : ℝ) : HasSum (fun n : ℕ => (n : ℝ) ^ k * (c * f n)) (c * m) := by
  simpa [mul_left_comm] using h.mul_left c

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem gammaOf_of_cos (W : Weights) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hρ : W.rho = -Real.cos t) : gammaOf W = Real.sqrt (4 / Real.pi * t) := by
  rw [gammaOf_eq, hρ, neg_neg, Real.arccos_cos ht0 htπ]

theorem natPred_eq (a : ℕ+) : (a : ℕ) = a.natPred + 1 := (PNat.natPred_add_one a).symm

theorem ofReal_eq_div (x : ℝ) (n d : ℕ) (hd : 0 < d) (h : x = n / d) :
    ENNReal.ofReal x = (n : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [h, ENNReal.ofReal_div_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

theorem coe_half : (((1 / 2 : ℝ≥0)) : ℝ≥0∞) = 1 / 2 := by
  rw [one_div, one_div, ENNReal.coe_inv (by norm_num)]
  simp

theorem exists_unique_root (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ m = (1 - q) ^ n := by
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → a ^ m - (1 - a) ^ n < b ^ m - (1 - b) ^ n := by
    intro a b ha hab hb
    have h1 : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha hm
    have h2 : (1 - b) ^ n < (1 - a) ^ n := pow_lt_pow_left₀ (by linarith) (by linarith) hn
    linarith
  have hcont : ContinuousOn (fun q : ℝ => q ^ m - (1 - q) ^ n) (Set.Icc 0 1) := by fun_prop
  have h0 : (0 : ℝ) ^ m - (1 - 0) ^ n = -1 := by simp [zero_pow hm]
  have h1 : (1 : ℝ) ^ m - (1 - 1) ^ n = 1 := by simp [zero_pow hn]
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (show (0 : ℝ) ∈ Set.Icc ((fun q : ℝ => q ^ m - (1 - q) ^ n) 0)
      ((fun q : ℝ => q ^ m - (1 - q) ^ n) 1) from ⟨by simp only [h0]; norm_num, by simp only [h1]; norm_num⟩)
  have hq' : q ^ m - (1 - q) ^ n = 0 := hq
  have hqpos : 0 < q := by
    rcases hq0.eq_or_lt with h | h
    · subst h; simp [zero_pow hm] at hq'
    · exact h
  have hqlt : q < 1 := by
    rcases hq1.eq_or_lt with h | h
    · subst h; simp [zero_pow hn] at hq'
    · exact h
  refine ⟨q, ⟨hqpos, hqlt, by linarith⟩, ?_⟩
  rintro y ⟨hy0, hy1, hy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hmono y q hy0.le h hq1; linarith
  · have := hmono q y hqpos.le h hy1.le; linarith

theorem ofReal_mul_coe (c r : ℝ) (hc : 0 ≤ c) (w : ℝ≥0) (hw : (w : ℝ) = r) :
    ENNReal.ofReal c * (w : ℝ≥0∞) = ENNReal.ofReal (c * r) := by
  rw [← ENNReal.ofReal_coe_nnreal (p := w), ← ENNReal.ofReal_mul hc, hw]

end BipolarUniversality.Examples
