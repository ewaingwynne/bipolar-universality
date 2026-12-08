/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.DiagWeights_nu

/-!
# `ν⁰` is a probability measure

(1.25), `paper.txt:L886-894`, PDF p. 15: total mass `c (1 + ∑ ω⁰) = 1`; `∑ ω⁰ < ∞` follows from (1.3) since
`a^{2+η} + b^{2+η} ≥ 2`. Proof copied from the frozen `BipolarBusemann.instIsProbabilityMeasureNu`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `ν⁰` is a probability measure. -/
instance instIsProbabilityMeasureDiagNu (D : DiagWeights) : IsProbabilityMeasure D.nu where
  measure_univ := by
    have hS : (∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top D.moment.ne ?_
      refine tsum_le_tsum fun p => ?_
      have h1 : (1 : ℝ≥0∞) ≤ ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + D.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [D.η_pos])
        exact_mod_cast p.1.pos
      have h2 : (1 : ℝ≥0∞) ≤ ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + D.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [D.η_pos])
        exact_mod_cast p.2.pos
      calc (D.ω p.1 p.2 : ℝ≥0∞) = 1 * (D.ω p.1 p.2 : ℝ≥0∞) := (one_mul _).symm
        _ ≤ 1 * (D.ω p.1 p.2 : ℝ≥0∞) + 1 * (D.ω p.1 p.2 : ℝ≥0∞) := le_self_add
        _ ≤ _ := by rw [← add_mul]; gcongr
    have hsum : ∑' s : Step, D.nuMass s = 1 := by
      let e : Unit ⊕ (ℕ × ℕ) ≃ Step :=
        { toFun := fun o => o.elim (fun _ => .east) fun p => .face p.1 p.2
          invFun := fun s => match s with | .east => Sum.inl Unit.unit | .face x y => Sum.inr (x, y)
          left_inv := by rintro (_ | ⟨x, y⟩) <;> rfl
          right_inv := by rintro (_ | ⟨x, y⟩) <;> rfl }
      let eqv : ℕ × ℕ ≃ ℕ+ × ℕ+ :=
        (Equiv.prodComm ℕ ℕ).trans (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm)
      rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      have h1 : ∑' p : ℕ × ℕ, D.nuMass (e (Sum.inr p)) = D.c * ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞) := by
        rw [← eqv.tsum_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rfl
      rw [h1]
      have h0 : ∑' i : Unit, D.nuMass (e (Sum.inl i)) = D.c := by
        rw [tsum_fintype]; simp [e, DiagWeights.nuMass]
      rw [h0]
      have hne : (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by simpa using hS
      calc D.c + D.c * ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)
          = D.c * (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) := by rw [mul_add, mul_one]
        _ = 1 := ENNReal.inv_mul_cancel (by simp) hne
    unfold DiagWeights.nu
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum

end BipolarUniversality
