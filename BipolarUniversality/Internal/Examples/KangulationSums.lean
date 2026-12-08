module

public import Mathlib
public import BipolarUniversality.Internal.Examples.Geo

/-!
# Kangulation weights: sums over an antidiagonal
-/

@[expose] public section

open scoped ENNReal NNReal
open Finset

namespace BipolarUniversality.Examples

theorem ad_sum_one (n : ℕ) : ∑ _p ∈ antidiagonal n, (1 : ℝ) = n + 1 := by
  simp

theorem ad_sum_j (n : ℕ) : ∑ p ∈ antidiagonal n, (p.2 : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [ih]
    push_cast; ring

theorem ad_sum_i (n : ℕ) : ∑ p ∈ antidiagonal n, (p.1 : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [ih]
    push_cast; ring

theorem ad_sum_j2 (n : ℕ) :
    ∑ p ∈ antidiagonal n, (p.2 : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [ih]
    push_cast; ring

theorem ad_sum_i2 (n : ℕ) :
    ∑ p ∈ antidiagonal n, (p.1 : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [ih]
    push_cast; ring

theorem ad_sum_ij (n : ℕ) :
    ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (p.2 : ℝ) = (n - 1) * n * (n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib, ih,
      ad_sum_j]
    push_cast; ring

/-- Sums against weights supported on the antidiagonal `i + j = n` with constant value `c`. -/
theorem kang_sum (n : ℕ) (c : ℝ≥0) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (F : ℕ → ℕ → ℝ≥0∞) (hF : ∀ i j, F i j = ENNReal.ofReal (f i j)) :
    ∑' p : ℕ × ℕ, F p.1 p.2 * ((if p.1 + p.2 = n then c else 0 : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((c : ℝ) * ∑ p ∈ antidiagonal n, f p.1 p.2) := by
  rw [tsum_eq_sum (s := antidiagonal n)]
  · rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (f := fun p : ℕ × ℕ => (c : ℝ) * f p.1 p.2) (fun p _ => mul_nonneg c.2 (hf _ _))]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [hp, ite_true, hF]
    rw [mul_comm (c : ℝ), ENNReal.ofReal_mul (hf _ _), ENNReal.ofReal_coe_nnreal]
  · intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp [hp]

end BipolarUniversality.Examples
