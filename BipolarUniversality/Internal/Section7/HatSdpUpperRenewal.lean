module

public import Mathlib
public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal
public import BipolarUniversality.Frozen.Defs.uJump

/-!
# Section 7: the renewal inequality used in Lemma 7.8

`renewalU_add_succ_le`: `U(x + y + 1) ≤ U(x) + U(y)`: the expected number of ladder heights in an
interval of `y + 1` consecutive integers is at most `U(y)`.  `U_nat_le_add` gives it for `W.U`:
`W.U ℓ ≤ W.U p + W.U (ℓ - p - 1)` for `p < ℓ`.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries
open scoped ENNReal NNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Walk.Fluct BipolarBusemann.Internal.Walk

variable {h u : ℕ → ℝ}

/-- Shifted subadditivity of the partial sums of a renewal sequence. -/
theorem renewalPartial_add_succ_le (R : RenewalData h u) (x y : ℕ) :
    renewalPartial u (x + y + 1) ≤ renewalPartial u x + renewalPartial u y := by
  have h1 := R.partialSum_sub x (N := x + y + 1) (by omega)
  have e : renewalUGt u x * renewalOnes =
      renewalFirstPassage h u x * (PowerSeries.mk u * renewalOnes) := by
    rw [R.uGt_eq x]; ring
  rw [e, coeff_mul_range] at h1
  have h2 : renewalPartial u (x + y + 1) - renewalPartial u x ≤ renewalPartial u y := by
    rw [h1]
    calc ∑ n ∈ range (x + y + 1 + 1), coeff n (renewalFirstPassage h u x) *
          coeff (x + y + 1 - n) (PowerSeries.mk u * renewalOnes)
        ≤ ∑ n ∈ range (x + y + 1 + 1), coeff n (renewalFirstPassage h u x) * renewalPartial u y := by
          refine sum_le_sum fun n hn' => ?_
          have hn := Finset.mem_range.1 hn'
          rw [R.coeff_mul_ones_eq]
          by_cases hnx : n ≤ x
          · rw [R.coeff_firstPassage_le x hnx]; simp
          · exact mul_le_mul_of_nonneg_left (R.partialSum_mono (by omega))
              (R.coeff_firstPassage_nonneg x n)
      _ = (∑ n ∈ range (x + y + 1 + 1), coeff n (renewalFirstPassage h u x)) * renewalPartial u y := by
          rw [Finset.sum_mul]
      _ ≤ 1 * renewalPartial u y :=
          mul_le_mul_of_nonneg_right (R.sum_firstPassage_le x _) (by linarith [R.one_le_partialSum y])
      _ = _ := one_mul _
  linarith

/-- `U(x + y + 1) ≤ U(x) + U(y)` for the generic renewal function of the ladder heights. -/
theorem renewalU_add_succ_le {p : MeasureTheory.Measure ℤ} [SkipFreeStepLaw p] (x y : ℕ) :
    renewalU p (x + y + 1) ≤ renewalU p x + renewalU p y := by
  simp only [renewalU_eq_renewalPartial]
  exact renewalPartial_add_succ_le renewalData_ladder x y

/-- **The renewal inequality** for the frozen renewal function: for `p < ℓ`,
`U(ℓ) ≤ U(p) + U(ℓ - p - 1)`. -/
theorem U_nat_le_add (W : Weights) {p ℓ : ℕ} (hpl : p < ℓ) :
    W.U (ℓ : ℝ≥0) ≤ W.U (p : ℝ≥0) + W.U ((ℓ - p - 1 : ℕ) : ℝ≥0) := by
  have hl : ℓ = p + (ℓ - p - 1) + 1 := by omega
  have nn : ∀ n : ℕ, 0 ≤ renewalU (W.nu.map Lstep) n := fun n => by
    rw [renewalU_eq_renewalPartial]; linarith [(renewalData_ladder (p := W.nu.map Lstep)).one_le_partialSum n]
  rw [U_natCast, U_natCast, U_natCast, ← ENNReal.ofReal_add
    (nn _) (nn _)]
  refine ENNReal.ofReal_le_ofReal ?_
  conv_lhs => rw [hl]
  exact renewalU_add_succ_le (p := W.nu.map Lstep) _ _

end BipolarUniversality.Section7

end
