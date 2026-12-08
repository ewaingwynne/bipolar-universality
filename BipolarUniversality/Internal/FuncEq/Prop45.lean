/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarUniversality.Frozen.Defs.EEvent
public import BipolarUniversality.Internal.FuncEq.WalkVisits

/-!
# Proposition 4.5 (proof): `P(E^k_{ij}) = ν(-i, j) / ν(1, -1)`

`paper.txt:L1719-1722`.  Proof following `paper.txt:L1723-1840`, with Steps 4-5 replaced by the
identity `ν(east) * ∑ₙ P(L_n = a, max_{j ≤ n} L_j ≤ a) = 1` of `WalkVisits.lean`:
1. `EEvent k i j` is the preimage under `ξ ↦ shiftSeq ξ 0` of the disjoint union over `n` of
   `{L_m ≥ 0 (m ≤ n), L_n = i - k, ζ n = face i j}` (`mem_EEvent_iff`);
2. independence of `ζ n` from the first `n` steps (`lawN_inter_step`);
3. time reversal (`lawN_Bset_eq_Cset`) and the skip-free upward crossing (`tsum_lawN_Cset_mul`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Walk MeasureTheory
open scoped ENNReal

/-! ### The walk `Zwalk` along natural times -/

theorem Zwalk_natCast_succ (ξ : ℤ → Step) (n : ℕ) :
    Zwalk ξ ((n + 1 : ℕ) : ℤ) = Zwalk ξ (n : ℤ) + (ξ ((n : ℤ) + 1)).vec := by
  unfold Zwalk incr
  simp only [Nat.cast_nonneg, ↓reduceIte]
  have : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Finset.Ioc 0 (n : ℤ)) := by
    ext x; simp; omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem Zwalk_fst_natCast (ξ : ℤ → Step) (n : ℕ) :
    (Zwalk ξ (n : ℤ)).1 = walkSum n (Lseq (shiftSeq ξ 0)) := by
  induction n with
  | zero => simp [Zwalk, incr]
  | succ n ih =>
    rw [Zwalk_natCast_succ, Prod.fst_add, ih, walkSum_succ]
    simp [Lseq, shiftSeq, Lstep]

/-! ### Characterisation of `tauNeg = n` -/

theorem tauNeg_eq_of (ξ : ℤ → Step) (n : ℕ) (h1 : 1 ≤ n) (h2 : (Zwalk ξ n).1 < 0)
    (h3 : ∀ m : ℕ, 1 ≤ m → m < n → 0 ≤ (Zwalk ξ m).1) : tauNeg ξ = (n : ℕ∞) := by
  unfold tauNeg
  refine le_antisymm (iInf₂_le n ⟨h1, h2⟩) (le_iInf₂ fun m hm => ?_)
  obtain ⟨hm1, hm2⟩ := hm
  by_contra hlt
  have : m < n := by exact_mod_cast not_le.1 hlt
  have := h3 m hm1 this
  omega

theorem tauNeg_eq_natCast_iff (ξ : ℤ → Step) (n : ℕ) :
    tauNeg ξ = (n : ℕ∞) ↔
      1 ≤ n ∧ (Zwalk ξ n).1 < 0 ∧ ∀ m : ℕ, 1 ≤ m → m < n → 0 ≤ (Zwalk ξ m).1 := by
  classical
  constructor
  · intro h
    have hex : ∃ m : ℕ, 1 ≤ m ∧ (Zwalk ξ m).1 < 0 := by
      by_contra hne
      push Not at hne
      have : tauNeg ξ = ⊤ := by
        unfold tauNeg
        simp only [iInf_eq_top]
        intro m hm
        exact absurd hm.2 (not_lt.2 (hne m hm.1))
      rw [this] at h
      exact ENat.top_ne_natCast n h
    have hspec := Nat.find_spec hex
    have hmin : ∀ m : ℕ, 1 ≤ m → m < Nat.find hex → 0 ≤ (Zwalk ξ m).1 := fun m hm1 hm2 => by
      have := Nat.find_min hex hm2
      push Not at this
      exact this hm1
    have e := tauNeg_eq_of ξ _ hspec.1 hspec.2 hmin
    rw [e] at h
    have : Nat.find hex = n := by exact_mod_cast h
    rw [this] at hspec hmin
    exact ⟨hspec.1, hspec.2, hmin⟩
  · rintro ⟨h1, h2, h3⟩
    exact tauNeg_eq_of ξ n h1 h2 h3

/-! ### The event as a union -/

/-- `EEvent k i j` seen from the one-sided increments:
`⋃ₙ {L_m ≥ 0 (m ≤ n), L_n = i - k, ζ n = face i j}`. -/
def EsetN (k i j : ℕ) : Set (ℕ → Step) :=
  ⋃ n : ℕ, Lseq ⁻¹' Bset (i - k) n ∩ {ζ | ζ n = Step.face i j}

theorem measurableSet_EsetN (k i j : ℕ) : MeasurableSet (EsetN k i j) :=
  MeasurableSet.iUnion fun n =>
    (measurable_Lseq (measurableSet_Bset _ n)).inter
      (measurable_pi_apply n (measurableSet_singleton _))

theorem mem_EEvent_iff (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (ξ : ℤ → Step) :
    ξ ∈ EEvent k i j ↔ shiftSeq ξ 0 ∈ EsetN k i j := by
  have hcast : (((i - k : ℕ)) : ℤ) = (i : ℤ) - k := by omega
  have hnext : ∀ n' : ℕ, shiftSeq ξ 0 n' = ξ ((n' : ℤ) + 1) := fun n' => by
    simp [shiftSeq]
  have hsub : ∀ n' : ℕ, ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := fun n' => by push_cast; omega
  have hL1 : ∀ n' : ℕ, walkSum (n' + 1) (Lseq (shiftSeq ξ 0)) =
      walkSum n' (Lseq (shiftSeq ξ 0)) + Lstep (ξ ((n' : ℤ) + 1)) := fun n' => by
    rw [walkSum_succ]; simp only [Lseq, hnext]
  constructor
  · rintro ⟨n, htau, hL, hinc⟩
    obtain ⟨h1, h2, h3⟩ := (tauNeg_eq_natCast_iff ξ n).1 htau
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hsub, Zwalk_natCast_succ] at hinc
    have hvec : (ξ ((n' : ℤ) + 1)).vec = (-(i : ℤ), (j : ℤ)) := by
      simpa using hinc
    have hstep : ξ ((n' : ℤ) + 1) = Step.face i j := by
      cases hs : ξ ((n' : ℤ) + 1) with
      | east => rw [hs] at hvec; simp [Step.vec] at hvec
      | face x y =>
        rw [hs] at hvec; simp [Step.vec] at hvec
        obtain ⟨hx, hy⟩ := hvec
        subst hx; subst hy; rfl
    refine Set.mem_iUnion.2 ⟨n', ⟨⟨fun m hm => ?_, ?_⟩, by
      change shiftSeq ξ 0 n' = _
      rw [hnext]; exact hstep⟩⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp
      · rw [← Zwalk_fst_natCast]; exact h3 m hpos (by omega)
    · have h5 := hL1 n'
      rw [← Zwalk_fst_natCast, hL, hstep] at h5
      simp only [Lstep_face] at h5
      rw [hcast]; omega
  · intro h
    obtain ⟨n', ⟨hB, hj⟩, hface⟩ := Set.mem_iUnion.1 h
    have hface' : ξ ((n' : ℤ) + 1) = Step.face i j := by
      have : shiftSeq ξ 0 n' = Step.face i j := hface
      rwa [hnext] at this
    have h5 := hL1 n'
    rw [hj, hface', hcast] at h5
    simp only [Lstep_face] at h5
    have hL : (Zwalk ξ ((n' + 1 : ℕ) : ℤ)).1 = -(k : ℤ) := by
      rw [Zwalk_fst_natCast, h5]; omega
    refine ⟨n' + 1, (tauNeg_eq_natCast_iff ξ (n' + 1)).2 ⟨by omega, by omega, fun m hm1 hm2 => ?_⟩,
      hL, ?_⟩
    · rw [Zwalk_fst_natCast]; exact hB m (by omega)
    · rw [hsub, Zwalk_natCast_succ, hface']
      simp [Step.vec]

/-! ### The probability of `EsetN` -/

theorem lawN_EsetN (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    W.lawN (EsetN k i j) = W.nuMass (Step.face i j) / W.nuMass Step.east := by
  have : IsProbabilityMeasure W.lawN := show IsProbabilityMeasure (iidLaw W.nu) from inferInstance
  set A : ℕ → Set (ℕ → Step) := fun n => Lseq ⁻¹' Bset (i - k) n ∩ {ζ | ζ n = Step.face i j}
    with hA
  have hBm : ∀ n, MeasurableSet (Lseq ⁻¹' Bset (i - k) n) := fun n =>
    measurable_Lseq (measurableSet_Bset _ n)
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (hBm n).inter (measurable_pi_apply n (measurableSet_singleton _))
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro n m hnm
    wlog hlt : n < m generalizing n m
    · exact (this hnm.symm (by omega)).symm
    refine Set.disjoint_left.2 fun ζ h1 h2 => ?_
    obtain ⟨⟨_, hn⟩, hne⟩ := h1
    obtain ⟨⟨hm, _⟩, _⟩ := h2
    have h3 := hm (n + 1) (by omega)
    have hsucc : walkSum (n + 1) (Lseq ζ) = walkSum n (Lseq ζ) + Lstep (ζ n) := by
      rw [walkSum_succ]; rfl
    have hne' : ζ n = .face i j := hne
    rw [hsucc, hn, hne'] at h3
    simp only [Lstep_face] at h3
    have : (((i - k : ℕ)) : ℤ) = (i : ℤ) - k := by omega
    omega
  have hmeas : ∀ n, W.lawN (A n) = W.lawN (Lseq ⁻¹' Cset (i - k) n) * W.nuMass (.face i j) :=
    fun n => by
      rw [hA]; dsimp only
      rw [lawN_inter_step W (depsBelow_preimage_Lseq (depsBelow_Bset _ n)) (hBm n),
        lawN_Bset_eq_Cset]
  have hS : (∑' n, W.lawN (Lseq ⁻¹' Cset (i - k) n)) = (W.nuMass .east)⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_lawN_Cset_mul W (i - k)
  have e : EsetN k i j = ⋃ n, A n := rfl
  rw [e, measure_iUnion hdisj hAm, tsum_congr hmeas, ENNReal.tsum_mul_right, hS, div_eq_mul_inv,
    mul_comm]

/-- The law of the one-sided increments `(ξ (i + 1))ᵢ` of `W.lawZ` is `W.lawN`. -/
theorem map_shiftSeq_zero (W : Weights) : W.lawZ.map (fun ξ => shiftSeq ξ 0) = W.lawN := by
  have h := (BipolarBusemann.Internal.LocalLimit.Exhaust.measurePreserving_compInj W
    (fun i : ℕ => (i : ℤ) + 1) BipolarBusemann.Internal.LocalLimit.Exhaust.injective_fwd).map_eq
  have e : (fun ξ : ℤ → Step => shiftSeq ξ 0) = fun ξ (i : ℕ) => ξ ((i : ℤ) + 1) := by
    funext ξ i; simp [shiftSeq]
  rw [e]; exact h

/-- **Proposition 4.5**: `P(E^k_{ij}) = ν(-i, j) / ν(1, -1)` for `i ≥ k ≥ 1`, `j ≥ 0`. -/
theorem prop_4_5_proof (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    W.lawZ (EEvent k i j) = W.nuMass (Step.face i j) / W.nuMass Step.east := by
  have hmeas : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have e : EEvent k i j = (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' EsetN k i j := by
    ext ξ; exact mem_EEvent_iff k i j hk hki ξ
  rw [e, ← Measure.map_apply hmeas (measurableSet_EsetN k i j), map_shiftSeq_zero,
    lawN_EsetN W k i j hk hki]

end BipolarUniversality.FuncEq
