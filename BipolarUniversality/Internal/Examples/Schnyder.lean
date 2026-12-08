module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo

/-!
# Section 1.4: Schnyder-wood decorated maps

Proof of the statement of the frozen anchor `example_schnyder` (restated verbatim as
`example_schnyder_proof`): `ω_{a,b} = 2^{-a} 1_{b=2}` is a product of a geometric weight and a Dirac
weight.
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem example_schnyder_proof :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 := by
  set P : ℕ → ℝ := fun n => (1 / 2) * (1 / 2) ^ n with hPdef
  set Q : ℕ → ℝ := fun n => if n = 1 then 1 else 0 with hQdef
  have hP : ∀ n, 0 ≤ P n := fun n => by positivity
  have hQ : ∀ n, 0 ≤ Q n := fun n => by simp only [hQdef]; split_ifs <;> norm_num
  have hr0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have s0 := hasSum_scale (hasSum_geo0 hr0 hr1) (1 / 2)
  have s1 := hasSum_scale (hasSum_geo1 hr0 hr1) (1 / 2)
  have s2 := hasSum_scale (hasSum_geo2 hr0 hr1) (1 / 2)
  have s3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * P n) := by
    have := (summable_geo 3 hr0 hr1).mul_left (1 / 2)
    simpa [hPdef, mul_left_comm] using this
  have hQk : ∀ k : ℕ, HasSum (fun n : ℕ => (n : ℝ) ^ k * Q n) 1 := fun k => by
    have := hasSum_ite_eq (1 : ℕ) (1 : ℝ)
    convert this using 1
    funext n
    by_cases hn : n = 1 <;> simp [hQdef, hn]
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_prod P Q hP hQ
    (fun i j => if j = 1 then (1 / 2 : ℝ≥0) ^ (i + 1) else 0)
    (hω_of_real _ P Q (fun i j => by
      by_cases hj : j = 1 <;> simp [hPdef, hQdef, hj]; ring))
    ⟨0, 1, by norm_num, by simp⟩ s0 s1 s2 s3 (hQk 0) (hQk 1) (hQk 2) (hQk 3).summable
    (by norm_num) (by norm_num)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hWω]
    have hb : (b.natPred = 1) ↔ b = 2 := by
      constructor
      · intro h; rw [← PNat.natPred_inj, h]; rfl
      · rintro rfl; rfl
    simp only [hb]
    rw [natPred_eq a]
  · rw [hE, ofReal_eq_div _ 1 2 (by norm_num) (by norm_num)]
    simp
  · intro x y
    rw [hF, ofReal_eq_div _ 1 2 (by norm_num) (by norm_num)]
    by_cases hx : x = 1
    · simp only [hx, ite_true, ENNReal.coe_pow, coe_half]
      rw [pow_succ]; simp; ring_nf
    · simp [hx]
  · have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [hρ]; norm_num [sqrt_four]
    field_simp
  · have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hρ' : W.rho = -(1 / Real.sqrt 2) := by
      rw [hρ]; norm_num [sqrt_four]; field_simp
    rw [gammaOf_of_cos W (Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
      (by
        rw [Real.cos_pi_div_four, hρ']
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        field_simp
        linarith)]
    rw [show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp, Real.sqrt_one]

end BipolarUniversality.Examples
