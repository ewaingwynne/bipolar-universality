module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.maxDrawup

/-!
# The maximal-drawup functional: Lipschitz bound, scaling, and step functions

`DU φ = sup_{t ∈ [0,1]} (φ t - inf_{s ∈ [0,t]} φ s)` for `φ : ℝ≥0 → ℝ`, so that `maxDrawup f = DU f.1`
(`maxDrawup_eq`).  We prove: dependence on `[0,1]` only (`DU_congr`), homogeneity (`DU_const_mul`),
the `2 ε`-Lipschitz bound for uniformly close bounded functions (`abs_DU_sub_le`), and the value on
the step function `t ↦ c S_{⌊n t⌋}` (`DU_step`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

namespace BipolarUniversality.Prop114

/-- `sup_{t ∈ [0,1]} (φ t - inf_{s ∈ [0,t]} φ s)`. -/
def DU (φ : ℝ≥0 → ℝ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ≥0) 1, (φ t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), φ s)

theorem maxDrawup_eq (f : ContPath) : BipolarUniversality.maxDrawup f = DU f.1 := rfl

/-- `φ` is bounded on `[0,1]`. -/
def Bnd (φ : ℝ≥0 → ℝ) : Prop := ∃ M : ℝ, ∀ t : ℝ≥0, t ≤ 1 → |φ t| ≤ M

theorem DU_congr {φ ψ : ℝ≥0 → ℝ} (h : ∀ t : ℝ≥0, t ≤ 1 → φ t = ψ t) : DU φ = DU ψ := by
  unfold DU
  refine iSup_congr fun t => ?_
  rw [h t t.2.2]
  congr 1
  refine iInf_congr fun s => h s (s.2.2.trans t.2.2)

theorem DU_const_mul {c : ℝ} (hc : 0 ≤ c) (φ : ℝ≥0 → ℝ) : DU (fun t => c * φ t) = c * DU φ := by
  unfold DU
  rw [Real.mul_iSup_of_nonneg hc]
  refine iSup_congr fun t => ?_
  show c * φ t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), c * φ s = _
  rw [← Real.mul_iInf_of_nonneg hc, mul_sub]

section
variable {φ ψ : ℝ≥0 → ℝ}

theorem bddBelow_inf (hφ : Bnd φ) (t : Set.Icc (0 : ℝ≥0) 1) :
    BddBelow (Set.range fun s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0) => φ s) := by
  obtain ⟨M, hM⟩ := hφ
  refine ⟨-M, ?_⟩
  rintro _ ⟨s, rfl⟩
  have := hM s (s.2.2.trans t.2.2)
  linarith [(abs_le.1 this).1]

theorem bddAbove_drawup (hφ : Bnd φ) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 =>
      (φ t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), φ s)) := by
  obtain ⟨M, hM⟩ := hφ
  refine ⟨M + M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have : Nonempty (Set.Icc (0 : ℝ≥0) (t : ℝ≥0)) := ⟨⟨0, zero_le, zero_le⟩⟩
  have h1 : -M ≤ ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), φ s := by
    refine le_ciInf fun s => ?_
    have := hM s (s.2.2.trans t.2.2)
    linarith [(abs_le.1 this).1]
  have h2 := (abs_le.1 (hM t t.2.2)).2
  show φ t - _ ≤ M + M
  linarith

theorem DU_le_add (_hφ : Bnd φ) (hψ : Bnd ψ) {ε : ℝ} (hε : ∀ t : ℝ≥0, t ≤ 1 → |φ t - ψ t| ≤ ε) :
    DU φ ≤ DU ψ + 2 * ε := by
  unfold DU
  have : Nonempty (Set.Icc (0 : ℝ≥0) 1) := ⟨⟨0, zero_le, zero_le⟩⟩
  refine ciSup_le fun t => ?_
  have : Nonempty (Set.Icc (0 : ℝ≥0) (t : ℝ≥0)) := ⟨⟨0, zero_le, zero_le⟩⟩
  have h1 : (⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), ψ s) - ε ≤
      ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), φ s := by
    refine le_ciInf fun s => ?_
    have h3 := ciInf_le (bddBelow_inf hψ t) s
    have h4 := (abs_le.1 (hε s (s.2.2.trans t.2.2))).2
    have h5 := (abs_le.1 (hε s (s.2.2.trans t.2.2))).1
    linarith
  have h2 : ψ t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), ψ s ≤
      ⨆ t : Set.Icc (0 : ℝ≥0) 1, (ψ t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), ψ s) :=
    le_ciSup (bddAbove_drawup hψ) t
  have h6 := (abs_le.1 (hε t t.2.2)).2
  linarith

theorem abs_DU_sub_le (hφ : Bnd φ) (hψ : Bnd ψ) {ε : ℝ}
    (hε : ∀ t : ℝ≥0, t ≤ 1 → |φ t - ψ t| ≤ ε) : |DU φ - DU ψ| ≤ 2 * ε := by
  have h1 := DU_le_add hφ hψ hε
  have h2 := DU_le_add hψ hφ (fun t ht => by rw [abs_sub_comm]; exact hε t ht)
  rw [abs_le]
  constructor <;> linarith

end

/-- The step function `t ↦ c S_{⌊n t⌋}`. -/
def stepFun (S : ℕ → ℝ) (c : ℝ) (n : ℕ) (t : ℝ≥0) : ℝ := c * S ⌊(n : ℝ) * (t : ℝ)⌋₊

theorem floor_le_n {n : ℕ} {t : ℝ≥0} (ht : t ≤ 1) : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n := by
  refine Nat.floor_le_of_le ?_
  have : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem bnd_stepFun (S : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : Bnd (stepFun S c n) := by
  refine ⟨c * ∑ j ∈ Finset.range (n + 1), |S j|, fun t ht => ?_⟩
  unfold stepFun
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact Finset.single_le_sum (f := fun j => |S j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (floor_le_n ht)))

theorem DU_step (S : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) {Dn : ℝ}
    (h1 : ∀ j k, j ≤ k → k ≤ n → S k - S j ≤ Dn)
    (h2 : ∃ j k, j ≤ k ∧ k ≤ n ∧ S k - S j = Dn) :
    DU (stepFun S c n) = c * Dn := by
  have hb := bnd_stepFun S hc n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfl_mono : ∀ {s t : ℝ≥0}, s ≤ t → ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    intro s t hst
    refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ hnR.le)
    exact_mod_cast hst
  have hup : ∀ t : Set.Icc (0 : ℝ≥0) 1,
      stepFun S c n t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), stepFun S c n s ≤ c * Dn := by
    intro t
    have : Nonempty (Set.Icc (0 : ℝ≥0) (t : ℝ≥0)) := ⟨⟨0, zero_le, zero_le⟩⟩
    have : stepFun S c n t - c * Dn ≤ ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), stepFun S c n s := by
      refine le_ciInf fun s => ?_
      have hjk := hfl_mono s.2.2
      have := h1 _ _ hjk (floor_le_n t.2.2)
      unfold stepFun
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    linarith
  unfold DU
  have : Nonempty (Set.Icc (0 : ℝ≥0) 1) := ⟨⟨0, zero_le, zero_le⟩⟩
  apply le_antisymm
  · exact ciSup_le hup
  · obtain ⟨j, k, hjk, hkn, hD⟩ := h2
    have hk1 : (k : ℝ≥0) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hkn
    have hj1 : (j : ℝ≥0) / n ≤ (k : ℝ≥0) / n := by gcongr
    have hfk : ⌊(n : ℝ) * (((k : ℝ≥0) / n : ℝ≥0) : ℝ)⌋₊ = k := by
      have : (n : ℝ) * (((k : ℝ≥0) / n : ℝ≥0) : ℝ) = k := by
        push_cast; field_simp
      rw [this, Nat.floor_natCast]
    have hfj : ⌊(n : ℝ) * (((j : ℝ≥0) / n : ℝ≥0) : ℝ)⌋₊ = j := by
      have : (n : ℝ) * (((j : ℝ≥0) / n : ℝ≥0) : ℝ) = j := by
        push_cast; field_simp
      rw [this, Nat.floor_natCast]
    let t0 : Set.Icc (0 : ℝ≥0) 1 := ⟨(k : ℝ≥0) / n, zero_le, hk1⟩
    let s0 : Set.Icc (0 : ℝ≥0) (t0 : ℝ≥0) := ⟨(j : ℝ≥0) / n, zero_le, hj1⟩
    have hinf : ⨅ s : Set.Icc (0 : ℝ≥0) (t0 : ℝ≥0), stepFun S c n s ≤ stepFun S c n s0 :=
      ciInf_le (bddBelow_inf hb t0) s0
    have e0 : stepFun S c n t0 = c * S k := by simp only [stepFun, t0, hfk]
    have e1 : stepFun S c n s0 = c * S j := by simp only [stepFun, s0, hfj]
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 =>
        (stepFun S c n t - ⨅ s : Set.Icc (0 : ℝ≥0) (t : ℝ≥0), stepFun S c n s)) :=
      ⟨c * Dn, by rintro _ ⟨t, rfl⟩; exact hup t⟩
    refine le_trans ?_ (le_ciSup hbdd t0)
    rw [e0] at *
    rw [e1] at hinf
    rw [← hD]
    nlinarith

end BipolarUniversality.Prop114

end
