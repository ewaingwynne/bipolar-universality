module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Def110Total
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Infrastructure.Walk.Fluct.Renewal

/-!
# The total mass of Definition 7.2 (Sec7Base)

`paper.txt:L4739-4764`.  Summing the weights of (7.7) over the marked vertex `j ∈ [0, ℓ(m)]` telescopes to
`U(ℓ(m)) c^{s(m)} ∏ ω^{f(m)}` (`uTiltedTotal_eq`).  Since `1 ≤ U(ℓ) ≤ ℓ + 1` (`renewalU_le`, the dependency's
version of the linear bound (7.6)), `C_r` is sandwiched between `∑_m c^{s(m)} ∏ ω^{f(m)}` and `C̃_r`, hence
`0 < C_r < ∞`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk.Fluct

namespace BipolarUniversality.Sec7Base

/-- `U(n)` in terms of the generic renewal function of the first-coordinate walk. -/
theorem U_nat_eq (W : Weights) (n : ℕ) :
    W.U (n : ℝ≥0) = ENNReal.ofReal (renewalU (W.nu.map Lstep) n) := U_natCast W n

theorem U_nat_mono (W : Weights) {m n : ℕ} (h : m ≤ n) : W.U (m : ℝ≥0) ≤ W.U (n : ℝ≥0) := by
  rw [U_nat_eq, U_nat_eq]
  exact ENNReal.ofReal_le_ofReal (renewalU_mono h)

theorem one_le_U_nat (W : Weights) (n : ℕ) : 1 ≤ W.U (n : ℝ≥0) := by
  rw [U_nat_eq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_renewalU n)

theorem U_nat_le (W : Weights) (n : ℕ) : W.U (n : ℝ≥0) ≤ (n : ℝ≥0∞) + 1 := by
  rw [U_nat_eq]
  calc ENNReal.ofReal (renewalU (W.nu.map Lstep) n) ≤ ENNReal.ofReal ((n : ℝ) + 1) :=
        ENNReal.ofReal_le_ofReal (renewalU_le n)
    _ = (n : ℝ≥0∞) + 1 := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]

theorem U_nat_ne_top (W : Weights) (n : ℕ) : W.U (n : ℝ≥0) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (U_nat_le W n)

/-- Telescoping: `∑_{j=0}^{ℓ} (U(j) - U(j-1)) = U(ℓ)`. -/
theorem sum_range_uJump (W : Weights) (ℓ : ℕ) :
    ∑ j ∈ Finset.range (ℓ + 1), uJump W j = W.U (ℓ : ℝ≥0) := by
  induction ℓ with
  | zero => simp [uJump]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : uJump W (n + 1) = W.U ((n + 1 : ℕ) : ℝ≥0) - W.U (n : ℝ≥0) := by
      simp [uJump]
    rw [this]
    exact add_tsub_cancel_of_le (U_nat_mono W (Nat.le_succ n))

/-- Regrouping marked maps by their underlying map. -/
def markedEquiv (r : ℕ) : MRightMarked r ≃ Σ m : MRight r, Fin (m.2.1 + 1) where
  toFun p := ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
  invFun q := ⟨q.1.1, q.1.2.1, q.1.2.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `C_r = ∑_m U(ℓ(m)) c^{s(m)} ∏ ω^{f(m)}`: the marginal of `M(r)` in Definition 7.2. -/
theorem uTiltedTotal_eq (W : Weights) (r : ℕ) :
    uTiltedTotal W r =
      ∑' m : MRight r, W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) := by
  unfold uTiltedTotal
  rw [← (markedEquiv r).symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  have : ∀ j : Fin (m.2.1 + 1),
      uTiltedMass W ((markedEquiv r).symm ⟨m, j⟩) =
        uJump W (j : ℕ) * (W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)) := fun j => by
    unfold uTiltedMass
    rw [mul_assoc]
    rfl
  simp_rw [this]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => uJump W j) (m.2.1 + 1),
    sum_range_uJump]
  ring

theorem uTiltedMass_marginal_le (W : Weights) {r : ℕ} (m : MRight r) :
    W.U ((m.2.1 : ℕ) : ℝ≥0) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) ≤ leftTiltedMass W m := by
  unfold leftTiltedMass
  exact mul_le_mul' (mul_le_mul' (U_nat_le W _) le_rfl) le_rfl

end BipolarUniversality.Sec7Base

end
