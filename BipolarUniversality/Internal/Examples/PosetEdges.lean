module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo

/-!
# Section 1.4: plane bipolar posets counted by edges

Proof of the statement of the frozen anchor `example_poset_edges` (restated verbatim as
`example_poset_edges_proof`).  The weights `ω^e_{a,b} = q^{a+b} 1_{a ≥ 2, b ≥ 2}` form a product of
tail geometric weights.
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem example_poset_edges_exists_unique :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 4 = (1 - q) ^ 3 :=
  exists_unique_root 4 3 (by norm_num) (by norm_num)

theorem example_poset_edges_proof :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 4 = (1 - q) ^ 3) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 4 = (1 - q) ^ 3 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal (1 / (2 - q)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (1 / (2 - q) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((2 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((2 - q) / 2)) := by
  refine ⟨example_poset_edges_exists_unique, ?_⟩
  intro q hq0 hq1 hq
  set P : ℕ → ℝ := fun n => q * tailGeo q n with hPdef
  have hP : ∀ n, 0 ≤ P n := fun n => mul_nonneg hq0.le (tailGeo_nonneg hq0.le n)
  have s0 := hasSum_scale (hasSum_tail0 hq0.le hq1) q
  have s1 := hasSum_scale (hasSum_tail1 hq0.le hq1) q
  have s2 := hasSum_scale (hasSum_tail2 hq0.le hq1) q
  have s3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * P n) := by
    have := (summable_tail3 hq0.le hq1).mul_left q
    simpa [hPdef, mul_left_comm] using this
  have h1q : (0 : ℝ) < 1 - q := by linarith
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_prod P P hP hP
    (fun i j => if 1 ≤ i ∧ 1 ≤ j then Real.toNNReal (q ^ (i + j + 2)) else 0)
    (hω_of_real _ P P (fun i j => by
      by_cases h : 1 ≤ i ∧ 1 ≤ j
      · simp only [h, and_self, ite_true]; rw [Real.coe_toNNReal _ (by positivity)]
        have hi : i ≠ 0 := by omega
        have hj : j ≠ 0 := by omega
        simp only [hPdef, tailGeo, hi, hj, ite_false]; ring
      · simp only [h, ite_false]
        have : i = 0 ∨ j = 0 := by omega
        rcases this with rfl | rfl <;> simp [hPdef, tailGeo]))
    ⟨1, 2, by norm_num, by simp [Real.toNNReal_eq_zero]; positivity⟩ s0 s1 s2 s3 s0 s1 s2 s3
    (by field_simp; linear_combination hq) (by field_simp; linear_combination hq)
  have hc : (1 / (1 + q * (q / (1 - q)) * (q * (q / (1 - q)))) : ℝ) = 1 / (2 - q) := by
    have h2q : 2 - q ≠ 0 := by linarith
    field_simp
    linear_combination (-1 : ℝ) * hq
  have hρ' : W.rho = -((2 - q) / 2) := by
    rw [hρ]
    have hr : (1 + q * (q * (1 + q) / (1 - q) ^ 3) * (q * (q / (1 - q)))) =
        (1 + q * (q / (1 - q)) * (q * (q * (1 + q) / (1 - q) ^ 3))) := by ring
    have hpos : (0 : ℝ) ≤ 1 + q * (q / (1 - q)) * (q * (q * (1 + q) / (1 - q) ^ 3)) := by
      positivity
    rw [hr, Real.mul_self_sqrt hpos]
    have h2q : 2 - q ≠ 0 := by linarith
    field_simp
    linear_combination (q * (1 - q)) * hq
  refine ⟨W, ?_, ?_, ?_, hρ', ?_⟩
  · intro a b
    rw [hWω, natPred_eq a, natPred_eq b]
    generalize a.natPred = i
    generalize b.natPred = j
    by_cases h : 1 ≤ i ∧ 1 ≤ j
    · have h' : 2 ≤ i + 1 ∧ 2 ≤ j + 1 := by omega
      simp only [h, h', and_self, ite_true]
      rw [show i + 1 + (j + 1) = i + j + 2 by ring]
    · have h' : ¬(2 ≤ i + 1 ∧ 2 ≤ j + 1) := by omega
      simp only [h, h', ite_false]
  · rw [hE, hc]
  · intro x y
    rw [hF, hc]
    by_cases h : 1 ≤ x ∧ 1 ≤ y
    · have h' : 1 ≤ y ∧ 1 ≤ x := ⟨h.2, h.1⟩
      simp only [h, and_self, ite_true]
      change ENNReal.ofReal _ * ENNReal.ofReal _ = _
      have h2 : 0 < 2 - q := by linarith
      rw [← ENNReal.ofReal_mul (by positivity), add_comm y x]
    · have h' : ¬(1 ≤ y ∧ 1 ≤ x) := by omega
      simp [h, h']
  · rw [gammaOf_eq, hρ', neg_neg]

end BipolarUniversality.Examples
