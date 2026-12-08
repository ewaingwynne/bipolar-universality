module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Examples.Geo
import BipolarUniversality.Internal.Examples.StrongBaxterSums

/-!
# Section 1.4: strong Baxter

Proof of the statement of the frozen anchor `example_strong_baxter` (restated verbatim as
`example_strong_baxter_proof`).  The weights are supported on the two axes `a = 1`, `b = 1`; the
moment sums are computed with `sb_sum` and the geometric series.
-/

@[expose] public section

namespace BipolarUniversality.Examples

open BipolarBusemann
open scoped NNReal ENNReal

theorem enn_hs {g : ℕ → ℝ} {m : ℝ} (h : HasSum g m) (hg : ∀ n, 0 ≤ g n) {F : ℕ → ℝ≥0∞}
    (hF : ∀ n, F n = ENNReal.ofReal (g n)) : ∑' n, F n = ENNReal.ofReal m := by
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hg h.summable]
  exact tsum_congr hF

theorem enn_nat_mul (n : ℕ) (x : ℝ) : (n : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (n * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem enn_nat_sq_mul (n : ℕ) (x : ℝ) :
    (n : ℝ≥0∞) ^ 2 * ENNReal.ofReal x = ENNReal.ofReal ((n : ℝ) ^ 2 * x) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem enn_nat_cube_mul (n : ℕ) (x : ℝ) :
    (n : ℝ≥0∞) ^ 3 * ENNReal.ofReal x = ENNReal.ofReal ((n : ℝ) ^ 3 * x) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem example_strong_baxter_exists_unique :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2 :=
  exists_unique_root 3 2 (by norm_num) (by norm_num)

theorem strong_baxter_of_q (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hq : q ^ 3 = (1 - q) ^ 2) :
    ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have S0 := hasSum_geo0 hq0.le hq1
  have S1 := hasSum_geo1 hq0.le hq1
  have S2 := hasSum_geo2 hq0.le hq1
  -- real series along the `a`-axis (`j`) and the `b`-axis (`i + 1`)
  have HA : ∀ (k : ℕ) (m : ℝ), HasSum (fun j : ℕ => (j : ℝ) ^ k * q ^ j) m →
      HasSum (fun j : ℕ => (j : ℝ) ^ k * q ^ (j + 2)) (q ^ 2 * m) := fun k m h => by
    convert h.mul_left (q ^ 2) using 1
    funext j; ring
  have HB0 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 0 * q ^ (i + 1 + 2)) (q ^ 3 * (1 / (1 - q))) := by
    convert S0.mul_left (q ^ 3) using 1
    funext i; push_cast; ring
  have HB1 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 1 * q ^ (i + 1 + 2))
      (q ^ 3 * (q / (1 - q) ^ 2 + 1 / (1 - q))) := by
    convert (S1.add S0).mul_left (q ^ 3) using 1
    funext i; push_cast; ring
  have HB2 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 2 * q ^ (i + 1 + 2))
      (q ^ 3 * (q * (1 + q) / (1 - q) ^ 3 + 2 * (q / (1 - q) ^ 2) + 1 / (1 - q))) := by
    convert ((S2.add (S1.mul_left 2)).add S0).mul_left (q ^ 3) using 1
    funext i; push_cast; ring
  have pos : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ 0 * q ^ (n + 2) := fun n => by positivity
  have hcomb : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (a + b) :=
    fun ha hb => (ENNReal.ofReal_add ha hb).symm
  have hA : ∀ (k : ℕ) (m : ℝ) (F : ℕ → ℝ≥0∞),
      HasSum (fun j : ℕ => (j : ℝ) ^ k * q ^ (j + 2)) m →
      (∀ j : ℕ, F j = ENNReal.ofReal ((j : ℝ) ^ k * q ^ (j + 2))) →
      ∑' j, F j = ENNReal.ofReal m := fun k m F h hF =>
    enn_hs h (fun n => by positivity) hF
  have hB : ∀ (k : ℕ) (m : ℝ) (F : ℕ → ℝ≥0∞),
      HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ k * q ^ (i + 1 + 2)) m →
      (∀ i : ℕ, F i = ENNReal.ofReal (((i + 1 : ℕ) : ℝ) ^ k * q ^ (i + 1 + 2))) →
      ∑' i, F i = ENNReal.ofReal m := fun k m F h hF =>
    enn_hs h (fun n => by positivity) hF
  have A0 := hA 0 _ (fun j => 1 * ENNReal.ofReal (q ^ (j + 2))) (HA 0 _ S0) (fun j => by simp)
  have A1 := hA 1 _ (fun j => (j : ℝ≥0∞) * ENNReal.ofReal (q ^ (j + 2))) (HA 1 _ S1)
    (fun j => by rw [enn_nat_mul, pow_one])
  have A2 := hA 2 _ (fun j => (j : ℝ≥0∞) ^ 2 * ENNReal.ofReal (q ^ (j + 2))) (HA 2 _ S2)
    (fun j => by rw [enn_nat_sq_mul])
  have B0 := hB 0 _ (fun i => 1 * ENNReal.ofReal (q ^ (i + 1 + 2))) HB0 (fun i => by simp)
  have B1 := hB 1 _ (fun i => ((i + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q ^ (i + 1 + 2))) HB1
    (fun i => by rw [enn_nat_mul, pow_one])
  have B2 := hB 2 _ (fun i => ((i + 1 : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (q ^ (i + 1 + 2))) HB2
    (fun i => by rw [enn_nat_sq_mul])
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ 3 * q ^ (n + 2) := fun n => by positivity
  have A3 : ∑' j : ℕ, ((j : ℝ≥0∞) ^ 3) * ENNReal.ofReal (q ^ (j + 2)) ≠ ⊤ := by
    have hs : Summable (fun j : ℕ => (j : ℝ) ^ 3 * q ^ (j + 2)) := by
      convert (summable_geo 3 hq0.le hq1).mul_left (q ^ 2) using 1
      funext j; ring
    rw [enn_hs hs.hasSum hnn (F := fun j : ℕ => ((j : ℝ≥0∞) ^ 3) * ENNReal.ofReal (q ^ (j + 2)))
      (fun j => by rw [enn_nat_cube_mul])]
    exact ENNReal.ofReal_ne_top
  have B3 : ∑' i : ℕ, (((i + 1 : ℕ) : ℝ≥0∞) ^ 3) * ENNReal.ofReal (q ^ (i + 1 + 2)) ≠ ⊤ := by
    have hs : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 3 * q ^ (i + 1 + 2)) := by
      have := ((summable_nat_add_iff 1).2 (summable_geo 3 hq0.le hq1)).mul_left (q ^ 2)
      convert this using 1
      funext i; ring
    rw [enn_hs hs.hasSum (fun n => by positivity)
      (F := fun i : ℕ => (((i + 1 : ℕ) : ℝ≥0∞) ^ 3) * ENNReal.ofReal (q ^ (i + 1 + 2)))
      (fun i => by rw [enn_nat_cube_mul])]
    exact ENNReal.ofReal_ne_top
  have hZv : (0 : ℝ) ≤ q ^ 2 * (1 / (1 - q)) + q ^ 3 * (1 / (1 - q)) := by positivity
  obtain ⟨W, hWω, hE, hF, hρ⟩ := exists_weights_rho (sbw q)
    ⟨0, 1, by norm_num, by
      simp only [sbw, true_or, ite_true]; simp [Real.toNNReal_eq_zero]; exact pow_pos hq0 3⟩
    (q ^ 2 * (1 / (1 - q)) + q ^ 3 * (1 / (1 - q)))
    (q ^ 3 * (q * (1 + q) / (1 - q) ^ 3 + 2 * (q / (1 - q) ^ 2) + 1 / (1 - q)))
    (q ^ 2 * (q * (1 + q) / (1 - q) ^ 3)) 0 hZv (by positivity) (by positivity) le_rfl
    (by
      have := sb_sum q (fun _ _ => 1)
      simp only [one_mul] at this
      rw [this]
      simp only [one_mul] at A0 B0
      rw [A0, B0, hcomb (by positivity) (by positivity)])
    (by
      have := sb_sum q (fun i _ => (i : ℝ≥0∞))
      rw [this]
      simp only [Nat.cast_zero, zero_mul, tsum_zero, zero_add, Nat.cast_add, Nat.cast_one] at B1 ⊢
      rw [B1]
      rw [show q ^ 3 * (q / (1 - q) ^ 2 + 1 / (1 - q)) = 1 by
        field_simp; linear_combination hq]
      simp)
    (by
      have := sb_sum q (fun _ j => (j : ℝ≥0∞))
      rw [this]
      simp only [Nat.cast_zero, mul_zero, zero_mul, tsum_zero, add_zero] at A1 ⊢
      rw [A1]
      rw [show q ^ 2 * (q / (1 - q) ^ 2) = 1 by
        field_simp; linear_combination hq]
      simp)
    (by
      have := sb_sum q (fun i _ => (i : ℝ≥0∞) ^ 2)
      rw [this]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        tsum_zero, zero_add, Nat.cast_add, Nat.cast_one] at B2 ⊢
      rw [B2])
    (by
      have := sb_sum q (fun _ j => (j : ℝ≥0∞) ^ 2)
      rw [this]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul, tsum_zero, add_zero] at A2 ⊢
      rw [A2])
    (by
      have := sb_sum q (fun i j => (i : ℝ≥0∞) * (j : ℝ≥0∞))
      rw [this]
      simp)
    (by
      have := sb_sum q (fun i j => (i : ℝ≥0∞) ^ 3 + (j : ℝ≥0∞) ^ 3)
      rw [this]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        add_zero, Nat.cast_add, Nat.cast_one] at A3 B3 ⊢
      exact ENNReal.add_ne_top.2 ⟨A3, B3⟩)
  have hc : (1 / (1 + (q ^ 2 * (1 / (1 - q)) + q ^ 3 * (1 / (1 - q)))) : ℝ) =
      (1 - q) / (1 - q + q ^ 2 + q ^ 3) := by
    have : 0 < 1 - q + q ^ 2 + q ^ 3 := by positivity
    field_simp
    ring
  have hρ' : W.rho = -((1 - q) / 2) := by
    rw [hρ]
    have hTS : (1 + q ^ 2 * (q * (1 + q) / (1 - q) ^ 3)) =
        (1 + q ^ 3 * (q * (1 + q) / (1 - q) ^ 3 + 2 * (q / (1 - q) ^ 2) + 1 / (1 - q))) := by
      field_simp; ring
    have hpos : (0 : ℝ) ≤ 1 + q ^ 2 * (q * (1 + q) / (1 - q) ^ 3) := by positivity
    rw [hTS, Real.mul_self_sqrt (hTS ▸ hpos), ← hTS]
    field_simp
    linear_combination (1 + q) * hq
  refine ⟨W, ?_, ?_, ?_, hρ'⟩
  · intro a b
    rw [hWω, natPred_eq a, natPred_eq b]
    have ha1 : a = 1 ↔ a.natPred = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; exact PNat.natPred_inj.1 (h.trans rfl)
    have hb1 : b = 1 ↔ b.natPred = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; exact PNat.natPred_inj.1 (h.trans rfl)
    simp only [ha1, hb1]
    generalize a.natPred = i
    generalize b.natPred = j
    unfold sbw
    rw [show i + 1 + (j + 1) = i + j + 2 by ring]
  · rw [hE, hc]
  · intro x y
    rw [hF, hc]
    by_cases h : x = 0 ∨ y = 0
    · have h' : y = 0 ∨ x = 0 := h.symm
      simp only [h, ite_true]
      rw [ofReal_mul_coe _ (q ^ (y + x + 2)) (by positivity) (sbw q y x)]
      · rw [add_comm y x]
      · simp only [sbw, h', ite_true]
        exact Real.coe_toNNReal _ (by positivity)
    · have h' : ¬(y = 0 ∨ x = 0) := fun h'' => h h''.symm
      simp [h, sbw, h']

theorem example_strong_baxter_proof :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 3 = (1 - q) ^ 2 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) := by
  refine ⟨example_strong_baxter_exists_unique, fun q h0 h1 hq => ?_⟩
  obtain ⟨W, hω, hE, hF, hρ⟩ := strong_baxter_of_q q h0 h1 hq
  exact ⟨W, hω, hE, hF, hρ, by rw [gammaOf_eq, hρ, neg_neg]⟩

end BipolarUniversality.Examples
