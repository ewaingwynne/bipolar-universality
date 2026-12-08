module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Geo

/-!
# Strong Baxter weights: sums over the two axes
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BipolarUniversality.Examples

/-- The strong Baxter weights `q^{a+b} 1_{a=1 ∨ b=1}` indexed by `i = a - 1`, `j = b - 1`. -/
def sbw (q : ℝ) (i j : ℕ) : ℝ≥0 := if i = 0 ∨ j = 0 then Real.toNNReal (q ^ (i + j + 2)) else 0

theorem sbw_coe (q : ℝ) (i j : ℕ) : (sbw q i j : ℝ≥0∞) =
    if i = 0 then ENNReal.ofReal (q ^ (j + 2)) else
      if j = 0 then ENNReal.ofReal (q ^ (i + 2)) else 0 := by
  unfold sbw
  by_cases hi : i = 0
  · subst hi; simp [ENNReal.ofReal]
  · by_cases hj : j = 0
    · subst hj; simp [ENNReal.ofReal, hi]
    · simp [hi, hj]

theorem sb_sum (q : ℝ) (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' p : ℕ × ℕ, f p.1 p.2 * (sbw q p.1 p.2 : ℝ≥0∞) =
      ∑' j : ℕ, f 0 j * ENNReal.ofReal (q ^ (j + 2)) +
        ∑' i : ℕ, f (i + 1) 0 * ENNReal.ofReal (q ^ (i + 1 + 2)) := by
  refine (tsum_prod (f := fun i j : ℕ => f i j * (sbw q i j : ℝ≥0∞))).trans ?_
  rw [tsum_eq_zero_add' (f := fun i : ℕ => ∑' j : ℕ, f i j * (sbw q i j : ℝ≥0∞))
    CompleteLattice.summable]
  have h0 : ∑' j : ℕ, f 0 j * (sbw q 0 j : ℝ≥0∞) = ∑' j : ℕ, f 0 j * ENNReal.ofReal (q ^ (j + 2)) := by
    refine tsum_congr fun j => ?_
    rw [sbw_coe]; simp
  have h1 : ∀ i : ℕ, ∑' j : ℕ, f (i + 1) j * (sbw q (i + 1) j : ℝ≥0∞) =
      f (i + 1) 0 * ENNReal.ofReal (q ^ (i + 1 + 2)) := by
    intro i
    rw [tsum_eq_single 0]
    · rw [sbw_coe]; simp
    · intro j hj
      rw [sbw_coe]; simp [hj]
  rw [h0]
  simp only [h1]

end BipolarUniversality.Examples
