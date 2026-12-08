module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairUL
public import BipolarBusemann.Internal.KMSW.Lemma218Main
public import BipolarBusemann.Internal.KMSW.Lemma218Final
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.Section4.QBusCut
public import BipolarUniversality.Frozen.Defs.uJump

/-!
# Section 7: the hat pair event as a cylinder event (Lemma 7.4, steps (a)-(b), deterministic part)

For the one-sided quadrant walk `ζ` (extended to a two-sided sequence by `hatExt`, so that the sealed
Lemma 2.18 machinery applies pointwise):

* `hat_cone_iff`: `τ̂_r^R = k + 1` and `M̂(r) = stageN ζ k` represents the class `c` iff `ζ` starts with the cone
  word of `c` followed by an east step (`coneWord`);
* `hatPairIs_iff`: for a good quadrant walk, `HatPairIs r ζ p` iff `ζ ∈ hatSet r hr p`, i.e. `ζ` starts with the
  cone word of the class of `p` and the future minimum of `L̂` after `τ̂` equals `ℓ - j` (`minEv`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7
open BipolarBusemann BipolarBusemann.Cor26 BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
  MeasureTheory
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant

/-- The two-sided extension of a one-sided step sequence (`twoToOne (hatExt ζ) = ζ`). -/
def hatExt (ζ : ℕ → Step) : ℤ → Step := fun i => if 0 < i then ζ (i - 1).toNat else Step.east

theorem twoToOne_hatExt (ζ : ℕ → Step) : twoToOne (hatExt ζ) = ζ := by
  funext i
  simp [twoToOne, hatExt]

theorem Zwalk_hatExt (ζ : ℕ → Step) (n : ℕ) : Zwalk (hatExt ζ) (n : ℤ) = ZwalkN ζ n := by
  rw [Zwalk_twoToOne, twoToOne_hatExt]

theorem walkPrefix_hatExt (ζ : ℕ → Step) (k : ℕ) :
    walkPrefix (hatExt ζ) k = (List.range k).map ζ := by
  rw [walkPrefix_eq_map, twoToOne_hatExt]

theorem tauR_hatExt (r : ℕ) (hr : 1 ≤ r) (ζ : ℕ → Step) : tauR r (hatExt ζ) = hatTauR r ζ := by
  unfold tauR hatTauR
  apply le_antisymm
  · refine le_iInf₂ fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [ZwalkN] at hn
      omega
    · refine iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk (hatExt ζ) (n : ℤ)).2 = -(r : ℤ)}) =>
        (n : ℕ∞)) n ⟨hpos, ?_⟩
      rw [Zwalk_hatExt]; exact hn
  · refine le_iInf₂ fun n hn => ?_
    refine iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | (ZwalkN ζ n).2 = -(r : ℤ)}) => (n : ℕ∞)) n ?_
    have := hn.2
    rw [Zwalk_hatExt] at this
    exact this

theorem hatExt_mem_eventR (r : ℕ) {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) :
    hatExt ζ ∈ eventR r := by
  intro n _
  rw [Zwalk_hatExt]; exact hL n

theorem hatTauR_eq_coe_iff (r : ℕ) (hr : 1 ≤ r) (ζ : ℕ → Step) (k : ℕ) :
    hatTauR r ζ = (k : ℕ∞) ↔ 1 ≤ k ∧ (ZwalkN ζ k).2 = -(r : ℤ) ∧
      ∀ m : ℕ, 1 ≤ m → m < k → (ZwalkN ζ m).2 ≠ -(r : ℤ) := by
  rw [← tauR_hatExt r hr, tauR_eq_coe_iff]
  simp only [Zwalk_hatExt]


theorem hatExt_mem_cyl_iff (ζ : ℕ → Step) (u : List Step) :
    hatExt ζ ∈ cyl u ↔ ζ ∈ fixedCyl u := by
  rw [cyl_eq_preimage]
  simp [twoToOne_hatExt]

theorem hat_cone_iff (r : ℕ) (hr : 1 ≤ r) {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {n ℓ : ℕ}
    (c : Mnlr n ℓ r) :
    (∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧ KReps (stageN ζ k) c) ↔
      ζ ∈ fixedCyl (((coneEquiv (rep_pos c).2 hr).symm c).1 ++ [Step.east]) := by
  rw [← hatExt_mem_cyl_iff, ← eventR_inter_eq_cyl r hr c]
  have hE := hatExt_mem_eventR r hL
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hE, true_and]
  constructor
  · rintro ⟨k, hk, hkr⟩
    refine ⟨k + 1, by rw [tauR_hatExt r hr, hk], ?_⟩
    simp only [Nat.add_sub_cancel, walkPrefix_hatExt]
    rwa [← stageN_eq_runSteps]
  · rintro ⟨k', hk', hkr⟩
    rw [tauR_hatExt r hr] at hk'
    have h1 := ((hatTauR_eq_coe_iff r hr ζ k').mp hk').1
    obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    refine ⟨k, hk', ?_⟩
    simp only [Nat.add_sub_cancel, walkPrefix_hatExt] at hkr
    rwa [stageN_eq_runSteps]


/-- The cone word of a class `c`, followed by the final east step: `E(r) ∩ {M(r) = c}` is its cylinder. -/
def coneWord (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) : List Step :=
  ((coneEquiv (rep_pos c).2 hr).symm c).1 ++ [Step.east]

theorem length_coneWord (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) :
    (coneWord r hr c).length = n := by
  unfold coneWord
  rw [List.length_append, length_cone]
  have := (rep_pos c).1
  simp; omega

theorem coneWord_facts (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) {ζ : ℕ → Step}
    (hζ : ζ ∈ fixedCyl (coneWord r hr c)) :
    ZwalkN ζ n = ((ℓ : ℤ), -(r : ℤ)) ∧ ζ (n - 1) = Step.east ∧
      (∀ j, j ≤ n → 0 ≤ (ZwalkN ζ j).1) ∧ hatTauR r ζ = (n : ℕ∞) := by
  obtain ⟨hn, hℓ⟩ := rep_pos c
  set w := (coneEquiv hℓ hr).symm c with hw
  have hξ : hatExt ζ ∈ cyl (w.1 ++ [Step.east]) := (hatExt_mem_cyl_iff ζ _).2 hζ
  rw [mem_cyl_append] at hξ
  obtain ⟨hcyl, hlast⟩ := hξ
  have hlen : w.1.length = n - 1 := length_cone w
  have hpre : walkPrefix (hatExt ζ) (n - 1) = w.1 := by
    have : walkPrefix (hatExt ζ) w.1.length = w.1 := hcyl
    rwa [hlen] at this
  have hcone : IsConeWalk n ℓ r (walkPrefix (hatExt ζ) (n - 1)) := by rw [hpre]; exact w.2
  have heast : hatExt ζ (n : ℤ) = Step.east := by
    rw [hlen] at hlast
    have : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
    rwa [this] at hlast
  obtain ⟨htau, hE⟩ := tauR_of_cone r hn hcone heast
  have hz : ∀ j, j ≤ n - 1 → ZwalkN ζ j = partSum w.1 j := by
    intro j hj
    rw [← Zwalk_hatExt, Zwalk_eq_partSum (hatExt ζ) (n - 1) j hj, hpre]
  have hzend : ZwalkN ζ (n - 1) = ((ℓ : ℤ) - 1, 1 - (r : ℤ)) := by
    rw [hz _ le_rfl, ← hlen]; exact w.2.2.1
  have hζe : ζ (n - 1) = Step.east := by
    have := heast
    simp only [hatExt] at this
    have hc : (0 : ℤ) < (n : ℤ) := by omega
    simp only [hc, ite_true] at this
    have e2 : ((n : ℤ) - 1).toNat = n - 1 := by omega
    rwa [e2] at this
  refine ⟨?_, hζe, ?_, by rw [← tauR_hatExt r hr]; exact htau⟩
  · have hs := ZwalkN_succ ζ (n - 1)
    rw [show n - 1 + 1 = n by omega, hζe, hzend] at hs
    rw [hs]
    ext <;> simp [Step.vec]; ring
  · intro j hj
    rw [← Zwalk_hatExt]
    exact hE j (by rw [htau]; exact_mod_cast hj)


theorem exists_min_after {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (n : ℕ) :
    ∃ n1, n ≤ n1 ∧ ∀ i, n ≤ i → (ZwalkN ζ n1).1 ≤ (ZwalkN ζ i).1 := by
  classical
  have hex : ∃ t, ∃ i, n ≤ i ∧ ((ZwalkN ζ i).1).toNat = t := ⟨_, n, le_rfl, rfl⟩
  obtain ⟨i0, hi0, hi0t⟩ := Nat.find_spec hex
  refine ⟨i0, hi0, fun i hi => ?_⟩
  have h1 := Nat.find_min' hex ⟨i, hi, rfl⟩
  have := hL i0
  have := hL i
  omega

/-- The event "`min_{i ≥ n} L̂(i) = s`". -/
def minEv (n s : ℕ) : Set (ℕ → Step) :=
  {ζ | (∀ i, n ≤ i → (s : ℤ) ≤ (ZwalkN ζ i).1) ∧ ∃ i, n ≤ i ∧ (ZwalkN ζ i).1 = s}

/-- The event of the pair `p`: the quadrant walk starts with the cone word of `p`'s class and the future
minimum of `L̂` after the stopping time is `ℓ - j`. -/
def hatSet (r : ℕ) (hr : 1 ≤ r) (p : MRightMarked r) : Set (ℕ → Step) :=
  fixedCyl (coneWord r hr p.2.2.1) ∩ minEv p.1 (p.2.1 - (p.2.2.2 : ℕ))

theorem hatPairIs_iff (r : ℕ) (hr : 1 ≤ r) {ζ : ℕ → Step}
    (hg : Internal.Section4.QbGood ζ) (p : MRightMarked r) :
    HatPairIs r ζ p ↔ ζ ∈ hatSet r hr p := by
  obtain ⟨n, ℓ, c, j⟩ := p
  have hL := hg.1
  have hj := j.2
  unfold HatPairIs hatSet
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨k, hk, hKR, hjeq⟩
    have hcyl := (hat_cone_iff r hr hL c).1 ⟨k, hk, hKR⟩
    obtain ⟨hz, heast, -, htau⟩ := coneWord_facts r hr c hcyl
    have hkn : k + 1 = n := by rw [htau] at hk; exact_mod_cast hk.symm
    subst hkn
    refine ⟨hcyl, ?_⟩
    obtain ⟨n1, hn1, hmin⟩ := exists_min_after hL (k + 1)
    have hsucc := ZwalkN_succ ζ k
    have hvec : (Step.east).vec = (1, -1) := rfl
    rw [Nat.add_sub_cancel] at heast
    rw [heast, hvec] at hsucc
    have hsucc1 := congrArg Prod.fst hsucc
    simp only [Prod.fst_add] at hsucc1
    have hLn : (ZwalkN ζ (k + 1)).1 = ℓ := by rw [hz]
    have hlen := (lengths_nonneg hL k).2
    have hmn1 := hL n1
    have hz1 := zHatIdx_eq hg heast (m := ((ZwalkN ζ n1).1).toNat) (n1 := n1)
      (fun i hi => by have := hmin i hi; omega) hn1 (by omega)
    rw [hz1] at hjeq
    have hle := hmin (k + 1) le_rfl
    have hulen : (stageN ζ k).UL.length = ℓ := by omega
    rw [hulen] at hjeq
    refine ⟨fun i hi => ?_, n1, hn1, ?_⟩
    · have := hmin i hi; omega
    · omega
  · rintro ⟨hcyl, hlow, n1, hn1, hn1v⟩
    obtain ⟨k, hk, hKR⟩ := (hat_cone_iff r hr hL c).2 hcyl
    obtain ⟨hz, heast, -, htau⟩ := coneWord_facts r hr c hcyl
    have hkn : k + 1 = n := by rw [htau] at hk; exact_mod_cast hk.symm
    subst hkn
    refine ⟨k, hk, hKR, ?_⟩
    have hsucc := ZwalkN_succ ζ k
    have hvec : (Step.east).vec = (1, -1) := rfl
    rw [Nat.add_sub_cancel] at heast
    rw [heast, hvec] at hsucc
    have hsucc1 := congrArg Prod.fst hsucc
    simp only [Prod.fst_add] at hsucc1
    have hLn : (ZwalkN ζ (k + 1)).1 = ℓ := by rw [hz]
    have hlen := (lengths_nonneg hL k).2
    have hz1 := zHatIdx_eq hg heast (m := ℓ - (j : ℕ)) (n1 := n1) hlow hn1 hn1v
    rw [hz1]
    have hulen : (stageN ζ k).UL.length = ℓ := by omega
    rw [hulen]
    omega

end BipolarUniversality.Section7

end
