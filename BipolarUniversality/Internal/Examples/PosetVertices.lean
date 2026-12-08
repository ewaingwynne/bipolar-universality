module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo

/-!
# Section 1.4: plane bipolar posets counted by vertices and plane permutations

Proof of the statement of the frozen anchor `example_poset_vertices` (restated verbatim as
`example_poset_vertices_proof`).  First a version for a general `q ∈ (0,1)` with `(1-q)² = q`,
then `q = (3-√5)/2`.
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem poset_vertices_of_q (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hq : (1 - q) ^ 2 = q) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then
          Real.toNNReal q ^ ((a : ℕ) + (b : ℕ) - 2) / Real.toNNReal (1 - q)
        else 0) ∧
      W.nuMass Step.east = ENNReal.ofReal (1 - q) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (q ^ (x + y)) else 0) ∧
      W.rho = -((2 - q) / 2) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  set P : ℕ → ℝ := fun n => tailGeo q n with hPdef
  set Q : ℕ → ℝ := fun n => (1 / (1 - q)) * tailGeo q n with hQdef
  have hP : ∀ n, 0 ≤ P n := fun n => tailGeo_nonneg hq0.le n
  have hQ : ∀ n, 0 ≤ Q n := fun n => mul_nonneg (by positivity) (tailGeo_nonneg hq0.le n)
  have s0 := hasSum_tail0 hq0.le hq1
  have s1 := hasSum_tail1 hq0.le hq1
  have s2 := hasSum_tail2 hq0.le hq1
  have t0 := hasSum_scale s0 (1 / (1 - q))
  have t1 := hasSum_scale s1 (1 / (1 - q))
  have t2 := hasSum_scale s2 (1 / (1 - q))
  have s3 := summable_tail3 hq0.le hq1
  have t3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * Q n) := by
    have := s3.mul_left (1 / (1 - q))
    simpa [hQdef, mul_left_comm] using this
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_prod P Q hP hQ
    (fun i j => if 1 ≤ i ∧ 1 ≤ j then Real.toNNReal q ^ (i + j) / Real.toNNReal (1 - q) else 0)
    (hω_of_real _ P Q (fun i j => by
      by_cases h : 1 ≤ i ∧ 1 ≤ j
      · simp only [h, and_self, ite_true]
        have hi : i ≠ 0 := by omega
        have hj : j ≠ 0 := by omega
        rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal _ hq0.le,
          Real.coe_toNNReal _ h1q.le]
        simp only [hPdef, hQdef, tailGeo, hi, hj, ite_false]
        rw [pow_add]; field_simp
      · simp only [h, ite_false]
        have : i = 0 ∨ j = 0 := by omega
        rcases this with rfl | rfl <;> simp [hPdef, hQdef, tailGeo]))
    ⟨1, 2, by norm_num, by
      simp only [one_le_two, le_refl, and_self, ite_true]
      simp [Real.toNNReal_eq_zero]; exact ⟨hq0, hq1⟩⟩ s0 s1 s2 s3 t0 t1 t2 t3
    (by field_simp; linear_combination (-(q + (1 - q) ^ 2)) * hq)
    (by field_simp; linear_combination (-(q + (1 - q) ^ 2)) * hq)
  have hc : (1 / (1 + q / (1 - q) * (1 / (1 - q) * (q / (1 - q)))) : ℝ) = 1 - q := by
    field_simp
    linear_combination q * hq
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hWω, natPred_eq a, natPred_eq b]
    generalize a.natPred = i
    generalize b.natPred = j
    by_cases h : 1 ≤ i ∧ 1 ≤ j
    · have h' : 2 ≤ i + 1 ∧ 2 ≤ j + 1 := by omega
      simp only [h, h', and_self, ite_true]
      rw [show i + 1 + (j + 1) - 2 = i + j by omega]
    · have h' : ¬(2 ≤ i + 1 ∧ 2 ≤ j + 1) := by omega
      simp only [h, h', ite_false]
  · rw [hE, hc]
  · intro x y
    rw [hF, hc]
    by_cases h : 1 ≤ x ∧ 1 ≤ y
    · have h' : 1 ≤ y ∧ 1 ≤ x := ⟨h.2, h.1⟩
      simp only [h, and_self, ite_true]
      rw [ofReal_mul_coe _ (q ^ (y + x) / (1 - q)) h1q.le]
      · rw [add_comm y x]; congr 1; field_simp
      · rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ h1q.le]
    · have h' : ¬(1 ≤ y ∧ 1 ≤ x) := by omega
      simp [h, h']
  · rw [hρ]
    have hr : (1 + q * (1 + q) / (1 - q) ^ 3 * (1 / (1 - q) * (q / (1 - q)))) =
        (1 + q / (1 - q) * (1 / (1 - q) * (q * (1 + q) / (1 - q) ^ 3))) := by ring
    have hpos : (0 : ℝ) ≤ 1 + q / (1 - q) * (1 / (1 - q) * (q * (1 + q) / (1 - q) ^ 3)) := by
      positivity
    rw [hr, Real.mul_self_sqrt hpos]
    field_simp
    linear_combination (-q * (1 - q) * ((1 - q) ^ 2 + q)) * hq

theorem example_poset_vertices_proof :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then
          Real.toNNReal ((3 - Real.sqrt 5) / 2) ^ ((a : ℕ) + (b : ℕ) - 2) / Real.toNNReal (1 - (3 - Real.sqrt 5) / 2)
        else 0) ∧
      W.nuMass Step.east = ENNReal.ofReal (1 - (3 - Real.sqrt 5) / 2) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (((3 - Real.sqrt 5) / 2) ^ (x + y)) else 0) ∧
      W.rho = -((2 - (3 - Real.sqrt 5) / 2) / 2) ∧ W.rho = -((1 + Real.sqrt 5) / 4) ∧
      W.rho = -Real.cos (Real.pi / 5) ∧ gammaOf W = 2 / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [sqrt_four]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨W, h1, h2, h3, h4⟩ := poset_vertices_of_q ((3 - Real.sqrt 5) / 2) (by linarith)
    (by linarith) (by nlinarith)
  have hρ5 : W.rho = -((1 + Real.sqrt 5) / 4) := by rw [h4]; ring
  have hρc : W.rho = -Real.cos (Real.pi / 5) := by rw [hρ5, Real.cos_pi_div_five]
  refine ⟨W, h1, h2, h3, h4, hρ5, hρc, ?_⟩
  rw [gammaOf_of_cos W (Real.pi / 5) (by positivity) (by linarith [Real.pi_pos]) hρc]
  rw [show 4 / Real.pi * (Real.pi / 5) = 4 / 5 by field_simp, Real.sqrt_div (by norm_num), sqrt_four]

end BipolarUniversality.Examples
