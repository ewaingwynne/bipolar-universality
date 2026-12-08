module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo
import BipolarUniversality.Internal.Examples.Kangulation

/-!
# Section 1.4: uniform bipolar-oriented triangulations

Proof of the statement of the frozen anchor `example_triangulation` (restated verbatim as
`example_triangulation_proof`): the triangulation case is `k = 3` of the `k`-angulation family
(`example_kangulation_proof`).
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem example_triangulation_proof :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0) ∧
      W.nuMass Step.east = 1 / 3 ∧ W.nuMass (Step.face 1 0) = 1 / 3 ∧ W.nuMass (Step.face 0 1) = 1 / 3 ∧
      (∀ x y : ℕ, (x, y) ≠ (1, 0) → (x, y) ≠ (0, 1) → W.nuMass (Step.face x y) = 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  obtain ⟨W, hω, hE, hF, hρ, hγ⟩ := example_kangulation_proof 3 le_rfl
  have key : ∀ a b : ℕ+, ((a : ℕ) + (b : ℕ) = 3) ↔ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
    intro a b
    have := a.pos
    have := b.pos
    simp only [← PNat.coe_inj, PNat.val_ofNat]
    omega
  have h23 : (2 : ℝ≥0) / (((3 - 1 : ℕ) : ℝ≥0) * ((3 - 2 : ℕ) : ℝ≥0)) = 1 := by norm_num
  have h13 : (2 : ℝ≥0∞) / ((3 : ℝ≥0∞) * ((3 - 1 : ℕ) : ℝ≥0∞)) = 1 / 3 := by
    simp
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, hρ, hγ⟩
  · intro a b
    rw [hω]
    simp only [key a b, h23]
  · rw [hE]; simp
  · rw [hF]; simpa using h13
  · rw [hF]; simpa using h13
  · intro x y h1 h2
    rw [hF]
    have : ¬ x + y = 3 - 2 := by
      intro h
      simp only [ne_eq, Prod.mk.injEq] at h1 h2
      omega
    simp [this]

end BipolarUniversality.Examples
