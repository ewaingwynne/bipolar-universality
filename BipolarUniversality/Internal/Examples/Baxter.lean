module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo

/-!
# Section 1.4: uniform bipolar-oriented maps (Baxter permutations)

Proof of the statement of the frozen anchor `example_baxter` (restated verbatim as
`example_baxter_proof`): `ω_{a,b} = 2^{-(a+b)}` is a product of geometric weights.
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem example_baxter_proof :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = (1 / 2 : ℝ≥0) ^ ((a : ℕ) + (b : ℕ))) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = (1 / 2 : ℝ≥0∞) ^ (x + y + 3)) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  set P : ℕ → ℝ := fun n => (1 / 2) * (1 / 2) ^ n with hPdef
  have hP : ∀ n, 0 ≤ P n := fun n => by positivity
  have hr0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have s0 := hasSum_scale (hasSum_geo0 hr0 hr1) (1 / 2)
  have s1 := hasSum_scale (hasSum_geo1 hr0 hr1) (1 / 2)
  have s2 := hasSum_scale (hasSum_geo2 hr0 hr1) (1 / 2)
  have s3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * P n) := by
    have := (summable_geo 3 hr0 hr1).mul_left (1 / 2)
    simpa [hPdef, mul_left_comm] using this
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_prod P P hP hP
    (fun i j => (1 / 2 : ℝ≥0) ^ (i + j + 2))
    (hω_of_real _ P P (fun i j => by simp [hPdef]; ring))
    ⟨0, 1, by norm_num, by simp⟩ s0 s1 s2 s3 s0 s1 s2 s3 (by norm_num) (by norm_num)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hWω, natPred_eq a, natPred_eq b]
    ring
  · rw [hE, ofReal_eq_div _ 1 2 (by norm_num) (by norm_num)]
    simp
  · intro x y
    rw [hF, ofReal_eq_div _ 1 2 (by norm_num) (by norm_num)]
    rw [ENNReal.coe_pow, coe_half]
    rw [show x + y + 3 = (y + x + 2) + 1 by ring, pow_succ]
    ring_nf
  · rw [hρ]; norm_num [sqrt_four]
  · have hρ' : W.rho = -1 / 2 := by rw [hρ]; norm_num [sqrt_four]
    rw [gammaOf_of_cos W (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
      (by rw [Real.cos_pi_div_three, hρ']; ring)]
    congr 1
    field_simp

end BipolarUniversality.Examples
