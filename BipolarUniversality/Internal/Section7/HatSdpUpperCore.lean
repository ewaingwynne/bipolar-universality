module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatSdpUpperGeom
public import BipolarUniversality.Internal.Section7.HatSdpUpperRenewal
public import BipolarUniversality.Internal.Sec7Base.Def72Total
public import BipolarUniversality.Frozen.Defs.uTiltedTotal

/-!
# Section 7: the mass bookkeeping of Lemma 7.8, Step 2

`paper.txt:L4946-5017`.  Let `G1` be the set of marked classes `(c, j)` for which some `b ∈ [ℓ - j, ℓ]` has
`SrcOK N c b` (the conclusion of Step 1), and `Bad` the set of marked classes whose class has no
`a ≤ b ≤ ℓ` with `SrcOK N c b` and `SnkOK N c a`.  Reversal + reflection (`revReflMarked`) and the renewal
inequality give `uTiltedMass (Bad) ≤ 2 uTiltedMass (G1ᶜ)` (`tsum_bad_le`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarUniversality
open scoped ENNReal NNReal
open Finset



open Classical in
/-- The per-class inequality: `U(ℓ) ≤` (mass of failures of `G1`) `+` (mass of failures of the reversed `G1`). -/
theorem class_ineq (f : ℕ → ℝ≥0∞) (U : ℕ → ℝ≥0∞) (hU : ∀ ℓ, ∑ j ∈ range (ℓ + 1), f j = U ℓ)
    (hmono : Monotone U) (hren : ∀ p ℓ, p < ℓ → U ℓ ≤ U p + U (ℓ - p - 1)) (ℓ : ℕ)
    (Src Snk : ℕ → Prop) (h0 : Src 0) (hℓ : Snk ℓ)
    (hbad : ¬ ∃ a b, a ≤ b ∧ b ≤ ℓ ∧ Src b ∧ Snk a) :
    U ℓ ≤ (∑ j ∈ range (ℓ + 1), if ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ Src b then 0 else f j) +
      ∑ j ∈ range (ℓ + 1), if ∃ a, a ≤ ℓ - j ∧ Snk a then 0 else f (ℓ - j) := by
  classical
  have hex : ∃ a, Snk a := ⟨ℓ, hℓ⟩
  set P := Nat.findGreatest Src ℓ with hP
  set Q := Nat.find hex with hQ
  have hPs : Src P := Nat.findGreatest_spec (P := Src) (Nat.zero_le ℓ) h0
  have hPl : P ≤ ℓ := Nat.findGreatest_le ℓ
  have hQs : Snk Q := Nat.find_spec hex
  have hQl : Q ≤ ℓ := Nat.find_min' hex hℓ
  have hPQ : P < Q := by
    by_contra h
    exact hbad ⟨Q, P, not_lt.1 h, hPl, hPs, hQs⟩
  have hgr : ∀ b, P < b → b ≤ ℓ → ¬ Src b := fun b h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hmin : ∀ a, a < Q → ¬ Snk a := fun a h => Nat.find_min hex h
  have h1 : U (ℓ - P - 1) ≤ ∑ j ∈ range (ℓ + 1), if ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ Src b then 0 else f j := by
    rw [← hU]
    have e : ℓ - P - 1 + 1 = ℓ - P := by omega
    rw [e]
    calc ∑ j ∈ range (ℓ - P), f j
        = ∑ j ∈ range (ℓ - P), (if ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ Src b then 0 else f j) := by
          refine sum_congr rfl fun j hj => ?_
          have hj := mem_range.1 hj
          have hn : ¬ ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ Src b := by
            rintro ⟨b, hb1, hb2, hb3⟩
            exact hgr b (by omega) hb2 hb3
          simp only [hn, ↓reduceIte]
      _ ≤ _ := sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h2 : U (Q - 1) ≤ ∑ j ∈ range (ℓ + 1), if ∃ a, a ≤ ℓ - j ∧ Snk a then 0 else f (ℓ - j) := by
    rw [← hU]
    have e : Q - 1 + 1 = Q := by omega
    rw [e]
    set g : ℕ → ℝ≥0∞ := fun i => if ∃ a, a ≤ i ∧ Snk a then 0 else f i with hg
    have : ∑ j ∈ range (ℓ + 1), (if ∃ a, a ≤ ℓ - j ∧ Snk a then 0 else f (ℓ - j)) =
        ∑ j ∈ range (ℓ + 1), g j := by
      have := sum_range_reflect g (ℓ + 1)
      simpa [hg] using this
    rw [this]
    calc ∑ j ∈ range Q, f j = ∑ j ∈ range Q, g j := by
          refine sum_congr rfl fun j hj => ?_
          have hj := mem_range.1 hj
          simp only [hg]
          have hn : ¬ ∃ a, a ≤ j ∧ Snk a := by
            rintro ⟨a, ha1, ha2⟩
            exact hmin a (by omega) ha2
          simp only [hn, ↓reduceIte]
      _ ≤ _ := sum_le_sum_of_subset (range_subset_range.2 (by omega))
  calc U ℓ ≤ U P + U (ℓ - P - 1) := hren P ℓ (by omega)
    _ ≤ U (Q - 1) + U (ℓ - P - 1) := add_le_add_left (hmono (by omega)) _
    _ ≤ _ := by rw [add_comm]; exact add_le_add h1 h2

/-- Marked classes for which the Step-1 conclusion holds. -/
def G1set (N r : ℕ) : Set (MRightMarked r) :=
  {p | ∃ b, p.2.1 - (p.2.2.2 : ℕ) ≤ b ∧ b ≤ p.2.1 ∧ SrcOK N p.2.2.1 b}

/-- Marked classes whose class has no pair `a ≤ b ≤ ℓ` with `SrcOK N c b` and `SnkOK N c a`. -/
def BadSet (N r : ℕ) : Set (MRightMarked r) :=
  {p | ¬ ∃ a b, a ≤ b ∧ b ≤ p.2.1 ∧ SrcOK N p.2.2.1 b ∧ SnkOK N p.2.2.1 a}

theorem tsum_marked {r : ℕ} (F : MRightMarked r → ℝ≥0∞) :
    ∑' p, F p = ∑' n : ℕ, ∑' ℓ : ℕ, ∑' c : Mnlr n ℓ r, ∑ j : Fin (ℓ + 1), F ⟨n, ℓ, c, j⟩ := by
  have key : ∀ G : (Σ n : ℕ, Σ ℓ : ℕ, Mnlr n ℓ r × Fin (ℓ + 1)) → ℝ≥0∞,
      ∑' p, G p = ∑' n : ℕ, ∑' ℓ : ℕ, ∑' c : Mnlr n ℓ r, ∑ j : Fin (ℓ + 1), G ⟨n, ℓ, c, j⟩ := by
    intro G
    rw [tsum_sigma']
    refine tsum_congr fun n => ?_
    rw [tsum_sigma']
    refine tsum_congr fun ℓ => ?_
    refine (tsum_prod (f := fun (c : Mnlr n ℓ r) (i : Fin (ℓ + 1)) => G ⟨n, ℓ, (c, i)⟩)).trans ?_
    refine tsum_congr fun c => ?_
    rw [tsum_fintype]
  exact key F

open Classical in
/-- The sum of the masses of the failures of `G1`, after reversal + reflection, is unchanged. -/
theorem tsum_rev_G1 (W : Weights) (N r : ℕ) :
    ∑' p : MRightMarked r, (if revReflMarked p ∈ G1set N r then 0 else uTiltedMass W (revReflMarked p)) =
      ∑' p : MRightMarked r, (if p ∈ G1set N r then 0 else uTiltedMass W p) :=
  (revReflMarked_involutive.toPerm _).tsum_eq
    (fun p : MRightMarked r => if p ∈ G1set N r then 0 else uTiltedMass W p)

open Classical in
/-- **Mass bookkeeping of Lemma 7.8, Step 2.** -/
theorem tsum_bad_le (W : Weights) (N : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑' p : MRightMarked r, (if p ∈ BadSet N r then uTiltedMass W p else 0) ≤
      2 * ∑' p : MRightMarked r, (if p ∈ G1set N r then 0 else uTiltedMass W p) := by
  rw [two_mul]
  nth_rewrite 2 [← tsum_rev_G1 W N r]
  rw [← tsum_add, tsum_marked, tsum_marked]
  refine tsum_le_tsum fun n => tsum_le_tsum fun ℓ => tsum_le_tsum fun c => ?_
  by_cases hB : ¬ ∃ a b, a ≤ b ∧ b ≤ ℓ ∧ SrcOK N c b ∧ SnkOK N c a
  swap
  · have : ∀ j : Fin (ℓ + 1), (⟨n, ℓ, c, j⟩ : MRightMarked r) ∉ BadSet N r := fun j hj => hB hj
    exact le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (this j)))
      (Finset.sum_nonneg fun _ _ => zero_le)
  have hℓ1 : 1 ≤ ℓ := by
    by_contra h
    have h0 : ℓ = 0 := by omega
    subst h0
    exact hB ⟨0, 0, le_rfl, le_rfl, srcOK_zero N c, snkOK_last N c⟩
  have hmem : ∀ j : Fin (ℓ + 1), (⟨n, ℓ, c, j⟩ : MRightMarked r) ∈ BadSet N r := fun j => hB
  set w : ℝ≥0∞ := W.c ^ n * (weight W.ω c : ℝ≥0∞) with hw
  have hm1 : ∀ j : Fin (ℓ + 1), uTiltedMass W (⟨n, ℓ, c, j⟩ : MRightMarked r) =
      uJump W (j : ℕ) * w := fun j => uTiltedMass_eq_jump_mul W _
  have hm2 : ∀ j : Fin (ℓ + 1), uTiltedMass W (revReflMarked (⟨n, ℓ, c, j⟩ : MRightMarked r)) =
      uJump W (ℓ - (j : ℕ)) * w := fun j => uTiltedMass_revReflMarked W _
  have hG1 : ∀ j : Fin (ℓ + 1), ((⟨n, ℓ, c, j⟩ : MRightMarked r) ∈ G1set N r ↔
      ∃ b, ℓ - (j : ℕ) ≤ b ∧ b ≤ ℓ ∧ SrcOK N c b) := fun j => Iff.rfl
  have hG2 : ∀ j : Fin (ℓ + 1), (revReflMarked (⟨n, ℓ, c, j⟩ : MRightMarked r) ∈ G1set N r ↔
      ∃ a, a ≤ ℓ - (j : ℕ) ∧ SnkOK N c a) := by
    intro j
    have hj := j.2
    have hv : ((Fin.rev j : Fin (ℓ + 1)) : ℕ) = ℓ - j := by rw [Fin.val_rev]; omega
    change (∃ b, ℓ - ((Fin.rev j : Fin (ℓ + 1)) : ℕ) ≤ b ∧ b ≤ ℓ ∧ SrcOK N (revReflClass c) b) ↔ _
    rw [hv]
    constructor
    · rintro ⟨b, hb1, hb2, hb3⟩
      exact ⟨ℓ - b, by omega, (srcOK_revReflClass_iff N hℓ1 hr c hb2).1 hb3⟩
    · rintro ⟨a, ha1, ha2⟩
      refine ⟨ℓ - a, by omega, by omega, (srcOK_revReflClass_iff N hℓ1 hr c (by omega)).2 ?_⟩
      rwa [show ℓ - (ℓ - a) = a by omega]
  set g1 : ℕ → ℝ≥0∞ := fun j => if ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ SrcOK N c b then 0 else uJump W j * w with hg1
  set g2 : ℕ → ℝ≥0∞ := fun j => if ∃ a, a ≤ ℓ - j ∧ SnkOK N c a then 0 else uJump W (ℓ - j) * w with hg2
  have e1 : (∑ j : Fin (ℓ + 1), if (⟨n, ℓ, c, j⟩ : MRightMarked r) ∈ BadSet N r then
      uTiltedMass W (⟨n, ℓ, c, j⟩ : MRightMarked r) else 0) = ∑ j ∈ range (ℓ + 1), uJump W j * w := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => uJump W j * w) (ℓ + 1)]
    exact Finset.sum_congr rfl fun j _ => by simp only [hmem j, hm1 j, ↓reduceIte]
  have e2 : (∑ j : Fin (ℓ + 1), ((if (⟨n, ℓ, c, j⟩ : MRightMarked r) ∈ G1set N r then 0 else
      uTiltedMass W (⟨n, ℓ, c, j⟩ : MRightMarked r)) + if revReflMarked (⟨n, ℓ, c, j⟩ : MRightMarked r) ∈
        G1set N r then 0 else uTiltedMass W (revReflMarked (⟨n, ℓ, c, j⟩ : MRightMarked r)))) =
      ∑ j ∈ range (ℓ + 1), (g1 j + g2 j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => g1 j + g2 j) (ℓ + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg1, hg2]
    rw [if_congr (hG1 j) (by rfl) (by rw [hm1 j]), if_congr (hG2 j) (by rfl) (by rw [hm2 j])]
  refine le_of_eq_of_le e1 (le_of_le_of_eq ?_ e2.symm)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have key := class_ineq (uJump W) (fun m => W.U (m : ℝ≥0)) (fun m => Sec7Base.sum_range_uJump W m)
    (fun a b hab => Sec7Base.U_nat_mono W hab) (fun p ℓ h => U_nat_le_add W h) ℓ (SrcOK N c) (SnkOK N c)
    (srcOK_zero N c) (snkOK_last N c) hB
  rw [Sec7Base.sum_range_uJump]
  calc W.U (ℓ : ℝ≥0) * w ≤ ((∑ j ∈ range (ℓ + 1), if ∃ b, ℓ - j ≤ b ∧ b ≤ ℓ ∧ SrcOK N c b then 0 else uJump W j) +
      ∑ j ∈ range (ℓ + 1), if ∃ a, a ≤ ℓ - j ∧ SnkOK N c a then 0 else uJump W (ℓ - j)) * w :=
        mul_le_mul_left key _
    _ = _ := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        simp only [hg1, hg2, ite_mul, zero_mul]

end BipolarUniversality.Section7

end
