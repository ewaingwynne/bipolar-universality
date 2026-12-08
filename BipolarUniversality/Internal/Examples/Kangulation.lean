module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo
import BipolarUniversality.Internal.Examples.KangulationSums

/-!
# Section 1.4: bipolar-oriented `k`-angulations

Proof of the statement of the frozen anchor `example_kangulation` (restated verbatim as
`example_kangulation_proof`).  The weights are supported on the finite antidiagonal `a + b = k`; the
moment sums are polynomial sums over it (`BipolarUniversality.Internal.Examples.KangulationSums`).
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem example_kangulation_proof (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if (a : ℕ) + (b : ℕ) = k then 2 / (((k - 1 : ℕ) : ℝ≥0) * ((k - 2 : ℕ) : ℝ≥0)) else 0) ∧
      W.nuMass Step.east = ((k - 2 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if x + y = k - 2 then 2 / ((k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) else 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn : 1 ≤ n := by omega
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : n + 2 - 2 = n := by omega
  simp only [e1, e2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ≥0 := 2 / (((n + 1 : ℕ) : ℝ≥0) * (n : ℝ≥0)) with hcdef
  have hc : (c : ℝ) = 2 / (((n : ℝ) + 1) * n) := by
    simp [hcdef, NNReal.coe_div]
  have hcnn : (0 : ℝ) ≤ c := c.2
  have hnat : ∀ i : ℕ, ((i : ℝ≥0∞)) = ENNReal.ofReal (i : ℝ) := fun i => (ENNReal.ofReal_natCast i).symm
  have Z := kang_sum n c (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => 1) (by simp)
  have I1 := kang_sum n c (fun i _ => (i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => (i : ℝ≥0∞)) (fun i _ => hnat i)
  have J1 := kang_sum n c (fun _ j => (j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ j => (j : ℝ≥0∞)) (fun _ j => hnat j)
  have I2 := kang_sum n c (fun i _ => (i : ℝ) ^ 2) (fun _ _ => by positivity)
    (fun i _ => (i : ℝ≥0∞) ^ 2) (fun i _ => by rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  have J2 := kang_sum n c (fun _ j => (j : ℝ) ^ 2) (fun _ _ => by positivity)
    (fun _ j => (j : ℝ≥0∞) ^ 2) (fun _ j => by rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  have M := kang_sum n c (fun i j => (i : ℝ) * j) (fun _ _ => by positivity)
    (fun i j => (i : ℝ≥0∞) * (j : ℝ≥0∞)) (fun i j => by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast])
  simp only [one_mul, ad_sum_one, ad_sum_i, ad_sum_j, ad_sum_i2, ad_sum_j2, ad_sum_ij] at Z I1 J1 I2 J2 M
  have hM0 : (0 : ℝ) ≤ ((n : ℝ) - 1) / 3 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by norm_num)
  have C3 := kang_sum n c (fun i j => (i : ℝ) ^ 3 + (j : ℝ) ^ 3) (fun _ _ => by positivity)
    (fun i j => (i : ℝ≥0∞) ^ 3 + (j : ℝ≥0∞) ^ 3) (fun i j => by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast])
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_rho (fun i j => if i + j = n then c else 0)
    ⟨0, n, by omega, by simp [hcdef]; omega⟩ (2 / n) ((2 * n + 1) / 3) ((2 * n + 1) / 3) ((n - 1) / 3)
    (by positivity) (by positivity) (by positivity)
    hM0
    (by
      rw [Z]; congr 1
      rw [hc]; field_simp)
    (by
      rw [I1, ← ENNReal.ofReal_one]; congr 1
      rw [hc]; field_simp)
    (by
      rw [J1, ← ENNReal.ofReal_one]; congr 1
      rw [hc]; field_simp)
    (by
      rw [I2]; congr 1
      rw [hc]; field_simp; ring)
    (by
      rw [J2]; congr 1
      rw [hc]; field_simp; ring)
    (by
      rw [M]; congr 1
      rw [hc]; field_simp; ring)
    (by rw [C3]; exact ENNReal.ofReal_ne_top)
  have hρ' : W.rho = -1 / 2 := by
    rw [hρ, Real.mul_self_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨W, ?_, ?_, ?_, hρ', ?_⟩
  · intro a b
    rw [hWω, natPred_eq a, natPred_eq b]
    generalize a.natPred = i
    generalize b.natPred = j
    have h : i + 1 + (j + 1) = n + 2 ↔ i + j = n := by omega
    simp only [h]
  · rw [hE, ofReal_eq_div _ n (n + 2) (by omega) (by push_cast; field_simp)]
  · intro x y
    rw [hF]
    by_cases h : x + y = n
    · have h' : y + x = n := by omega
      simp only [h, h', ite_true]
      rw [ofReal_mul_coe _ (c : ℝ) (by positivity) c rfl,
        ofReal_eq_div _ 2 ((n + 2) * (n + 1)) (by positivity) ?_]
      · push_cast; simp only []
      · rw [hc]; push_cast; field_simp
    · have h' : ¬ y + x = n := by omega
      simp [h, h']
  · rw [gammaOf_of_cos W (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
      (by rw [Real.cos_pi_div_three, hρ']; ring)]
    congr 1
    field_simp

end BipolarUniversality.Examples
