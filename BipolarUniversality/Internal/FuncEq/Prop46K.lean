/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.Prop46Ind

/-!
# The factorisation `P(E ∩ {A ∈ S_A, B ∈ S_B, C ∈ S_C}) = P(E ∩ {A ∈ S_A}) · P(X'(j+1) ∈ S_B) · P(-Y'(1) ∈ S_C)`
(packets P5/P9, part 4)

`lawZ_K`: for all sets `S_A, S_B, S_C ⊆ ℤ`,
`lawZ (E ∩ {A ∈ S_A} ∩ {B ∈ S_B} ∩ {C ∈ S_C}) = lawZ (E ∩ {A ∈ S_A}) · lawZ {X(j+1) ∈ S_B} · lawZ {-Y(1) ∈ S_C}`
(`X = busLim`, `Y = busLimY` of `shiftSeq ξ 0`).

Route: `PieceSet n S_A S_B S_C` is the part of `{A, B, C ∈ S}` in `{τ = n + 1}`, a countable union over the first
`n + 1` steps `h` of `Aset ∩ prefixCyl h ∩ {shiftN (n+1) ζ ∈ Dset}`; the strong Markov property
(`lawN_inter_shift`, i.i.d. prefix/suffix independence) and `lawN_ind` give the product structure
(`lawN_PieceSet_factor`); `ae_decomp` identifies `{A, B, C ∈ S}` with `⋃ₙ PieceSet n` up to a null set (`lawZ_Xi`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Walk MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem phiVal_congr {X : XDPKind} {ℓ : ℕ} {c : ℕ → WithBot ℕ∞} {δ δ' : ℕ → ℤ}
    (h : ∀ s ≤ ℓ, δ s = δ' s) : phiVal X ℓ c δ = phiVal X ℓ c δ' := by
  have hoff : phiOff ℓ δ = phiOff ℓ δ' :=
    Finset.sum_congr rfl fun s hs => by rw [h s (by simpa [Nat.lt_succ_iff] using hs)]
  unfold phiVal
  rw [hoff]
  congr 4
  exact optRange_congr X ℓ fun s hs => by rw [h s hs]

/-- Extension of a window `v : Fin (ℓ+1) → ℤ` to a sequence. -/
def winExt (ℓ : ℕ) (v : Fin (ℓ + 1) → ℤ) : ℕ → ℤ := fun s => if h : s < ℓ + 1 then v ⟨s, h⟩ else 0

/-- The post-`τ` event `{A ∈ S_A, B ∈ S_B, C ∈ S_C}` in terms of `ζ' = shiftN (n+1) ζ`, with the entry data
`(ℓ, c)` fixed. -/
def Dset (X : XDPKind) (j ℓ : ℕ) (c : ℕ → WithBot ℕ∞) (SA SB SC : Set ℤ) : Set (ℕ → Step) :=
  {ζ' | (fun s : Fin (ℓ + 1) => dlt X ζ' j s) ∈ {v | phiVal X ℓ c (winExt ℓ v) ∈ SA}} ∩
    {ζ' | busLim X ζ' ((j + 1 : ℕ) : ℤ) ∈ SB} ∩ {ζ' | busLimY X ζ' 1 ∈ (fun y : ℤ => -y) ⁻¹' SC}

theorem mem_Dset {X : XDPKind} {j ℓ : ℕ} {c : ℕ → WithBot ℕ∞} {SA SB SC : Set ℤ} {ζ' : ℕ → Step} :
    ζ' ∈ Dset X j ℓ c SA SB SC ↔ phiVal X ℓ c (dlt X ζ' j) ∈ SA ∧
      busLim X ζ' ((j + 1 : ℕ) : ℤ) ∈ SB ∧ -busLimY X ζ' 1 ∈ SC := by
  have : phiVal X ℓ c (winExt ℓ (fun s : Fin (ℓ + 1) => dlt X ζ' j s)) = phiVal X ℓ c (dlt X ζ' j) :=
    phiVal_congr fun s hs => by simp [winExt, Nat.lt_succ_iff.2 hs]
  simp only [Dset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, this, and_assoc]

theorem measurableSet_Dset (X : XDPKind) (j ℓ : ℕ) (c : ℕ → WithBot ℕ∞) (SA SB SC : Set ℤ) :
    MeasurableSet (Dset X j ℓ c SA SB SC) := by
  refine ((measurable_dlt_window X j ℓ (MeasurableSet.of_discrete)).inter
    ((measurable_busLim X _) (MeasurableSet.of_discrete))).inter
    ((measurable_busLimY X 1) (MeasurableSet.of_discrete))

/-- Independence of the past and the shifted future for `W.lawN`. -/
theorem lawN_inter_shift (W : Weights) {m : ℕ} {A B : Set (ℕ → Step)} (hA : DepsBelow m A)
    (hB : MeasurableSet B) : W.lawN (A ∩ shiftN m ⁻¹' B) = W.lawN A * W.lawN B := by
  have e : W.lawN = iidLaw W.nu := rfl
  rw [e]
  exact prob_inter_shiftN W.nu hA (depsBelow_measurableSet hA) Step.east hB

theorem lawN_Dset (W : Weights) (X : XDPKind) (j ℓ : ℕ) (c : ℕ → WithBot ℕ∞) (SA SB SC : Set ℤ) :
    W.lawN (Dset X j ℓ c SA SB SC) = W.lawN (Dset X j ℓ c SA Set.univ Set.univ) *
      W.lawN {ζ | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ SB} * W.lawN {ζ | busLimY X ζ 1 ∈ (fun y : ℤ => -y) ⁻¹' SC} := by
  have hp : IsProbabilityMeasure W.lawN := show IsProbabilityMeasure (iidLaw W.nu) from inferInstance
  have h1 := lawN_ind W X j ℓ {v | phiVal X ℓ c (winExt ℓ v) ∈ SA} SB ((fun y : ℤ => -y) ⁻¹' SC)
  have hD0 : Dset X j ℓ c SA Set.univ Set.univ =
      {ζ | (fun s : Fin (ℓ + 1) => dlt X ζ j s) ∈ {v | phiVal X ℓ c (winExt ℓ v) ∈ SA}} := by
    ext ζ; simp [Dset]
  rw [hD0]
  exact h1

/-- The cylinder of sequences with prescribed first `m` steps. -/
def prefixCyl (m : ℕ) (h : Fin m → Step) : Set (ℕ → Step) := {ζ | prefixFn m ζ = h}

theorem depsBelow_prefixCyl (m : ℕ) (h : Fin m → Step) : DepsBelow m (prefixCyl m h) := by
  intro ω ω' hh
  have : prefixFn m ω = prefixFn m ω' := funext fun i => hh i i.2
  simp only [prefixCyl, Set.mem_ofPred_eq, this]

theorem prefixCyl_disjoint (m : ℕ) : Pairwise (Function.onFun Disjoint (prefixCyl m)) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)

theorem measurableSet_prefixCyl (m : ℕ) (h : Fin m → Step) : MeasurableSet (prefixCyl m h) :=
  depsBelow_measurableSet (depsBelow_prefixCyl m h)

theorem extendPrefix_prefixFn (m : ℕ) (ζ : ℕ → Step) {i : ℕ} (hi : i < m) :
    extendPrefix Step.east m (prefixFn m ζ) i = ζ i := by
  simp [extendPrefix, prefixFn, hi]

/-- The piece of `{A ∈ S_A, B ∈ S_B, C ∈ S_C}` in `{τ = n + 1}`, as a countable union over the first `n + 1`
steps `h` of the sets `Aset ∩ prefixCyl h ∩ {shiftN (n+1) ζ ∈ Dset}`. -/
def PieceSet (X : XDPKind) (k i j n : ℕ) (SA SB SC : Set ℤ) : Set (ℕ → Step) :=
  ⋃ h : Fin (n + 1) → Step, (Aset k i j n ∩ prefixCyl (n + 1) h) ∩ shiftN (n + 1) ⁻¹'
    Dset X j (entryLen (extendPrefix Step.east (n + 1) h) n)
      (entryC X (extendPrefix Step.east (n + 1) h) n) SA SB SC

theorem mem_PieceSet {X : XDPKind} {k i j n : ℕ} {SA SB SC : Set ℤ} {ζ : ℕ → Step} :
    ζ ∈ PieceSet X k i j n SA SB SC ↔
      ζ ∈ Aset k i j n ∧ shiftN (n + 1) ζ ∈ Dset X j (entryLen ζ n) (entryC X ζ n) SA SB SC := by
  have hag : ∀ h : Fin (n + 1) → Step, prefixFn (n + 1) ζ = h →
      ∀ i' < n, extendPrefix Step.east (n + 1) h i' = ζ i' := fun h hh i' hi' => by
    rw [← hh]; exact extendPrefix_prefixFn (n + 1) ζ (by omega)
  constructor
  · intro hζ
    obtain ⟨h, ⟨⟨hA, hc⟩, hD⟩⟩ := Set.mem_iUnion.1 hζ
    have hc' : prefixFn (n + 1) ζ = h := hc
    refine ⟨hA, ?_⟩
    have e1 := entryLen_congr (n := n) (hag h hc')
    have e2 : entryC X (extendPrefix Step.east (n + 1) h) n = entryC X ζ n :=
      funext fun s => entryC_congr (hag h hc') X s
    simpa only [Set.mem_preimage, e1, e2] using hD
  · rintro ⟨hA, hD⟩
    refine Set.mem_iUnion.2 ⟨prefixFn (n + 1) ζ, ⟨hA, rfl⟩, ?_⟩
    have hag' := hag _ rfl
    have e1 := entryLen_congr (n := n) hag'
    have e2 : entryC X (extendPrefix Step.east (n + 1) (prefixFn (n + 1) ζ)) n = entryC X ζ n :=
      funext fun s => entryC_congr hag' X s
    simpa only [Set.mem_preimage, e1, e2] using hD

theorem PieceSet_subset (X : XDPKind) (k i j n : ℕ) (SA SB SC : Set ℤ) : PieceSet X k i j n SA SB SC ⊆ Aset k i j n :=
  fun _ h => (mem_PieceSet.1 h).1

theorem lawN_PieceSet_tsum (W : Weights) (X : XDPKind) (k i j n : ℕ) (SA SB SC : Set ℤ) :
    W.lawN (PieceSet X k i j n SA SB SC) = ∑' h : Fin (n + 1) → Step,
      W.lawN (Aset k i j n ∩ prefixCyl (n + 1) h) *
        W.lawN (Dset X j (entryLen (extendPrefix Step.east (n + 1) h) n)
          (entryC X (extendPrefix Step.east (n + 1) h) n) SA SB SC) := by
  have hQ : ∀ h : Fin (n + 1) → Step, DepsBelow (n + 1) (Aset k i j n ∩ prefixCyl (n + 1) h) := fun h a b hab => by
    have := depsBelow_Aset k i j n a b hab
    have h2 := depsBelow_prefixCyl (n + 1) h a b hab
    simp only [Set.mem_inter_iff, this, h2]
  have hmeas : ∀ h : Fin (n + 1) → Step, MeasurableSet ((Aset k i j n ∩ prefixCyl (n + 1) h) ∩ shiftN (n + 1) ⁻¹'
      Dset X j (entryLen (extendPrefix Step.east (n + 1) h) n)
        (entryC X (extendPrefix Step.east (n + 1) h) n) SA SB SC) := fun h =>
    (depsBelow_measurableSet (hQ h)).inter ((measurable_shiftN (n + 1)) (measurableSet_Dset _ _ _ _ _ _ _))
  have hdisj : Pairwise (Function.onFun Disjoint (fun h : Fin (n + 1) → Step => (Aset k i j n ∩ prefixCyl (n + 1) h) ∩
      shiftN (n + 1) ⁻¹' Dset X j (entryLen (extendPrefix Step.east (n + 1) h) n)
        (entryC X (extendPrefix Step.east (n + 1) h) n) SA SB SC)) := fun h h' hne =>
    ((prefixCyl_disjoint (n + 1) hne).mono (fun _ hx => hx.1.2) (fun _ hx => hx.1.2))
  unfold PieceSet
  rw [measure_iUnion hdisj hmeas]
  refine tsum_congr fun h => ?_
  exact lawN_inter_shift W (hQ h) (measurableSet_Dset _ _ _ _ _ _ _)

theorem measurableSet_PieceSet (X : XDPKind) (k i j n : ℕ) (SA SB SC : Set ℤ) :
    MeasurableSet (PieceSet X k i j n SA SB SC) := by
  have hQ : ∀ h : Fin (n + 1) → Step, DepsBelow (n + 1) (Aset k i j n ∩ prefixCyl (n + 1) h) := fun h a b hab => by
    have := depsBelow_Aset k i j n a b hab
    have h2 := depsBelow_prefixCyl (n + 1) h a b hab
    simp only [Set.mem_inter_iff, this, h2]
  exact MeasurableSet.iUnion fun h =>
    (depsBelow_measurableSet (hQ h)).inter ((measurable_shiftN (n + 1)) (measurableSet_Dset _ _ _ _ _ _ _))

theorem lawN_PieceSet_factor (W : Weights) (X : XDPKind) (k i j n : ℕ) (SA SB SC : Set ℤ) :
    W.lawN (PieceSet X k i j n SA SB SC) = W.lawN (PieceSet X k i j n SA Set.univ Set.univ) *
      W.lawN {ζ | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ SB} *
        W.lawN {ζ | busLimY X ζ 1 ∈ (fun y : ℤ => -y) ⁻¹' SC} := by
  rw [lawN_PieceSet_tsum, lawN_PieceSet_tsum]
  simp only [lawN_Dset W X j _ _ SA SB SC]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun h => by ring

theorem lawZ_Xi (W : Weights) (X : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (SA SB SC : Set ℤ) :
    W.lawZ {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA ∧ Bfun X ξ (i + 1 - k) ∈ SB ∧
        Cfun X ξ ∈ SC} = ∑' n, W.lawN (PieceSet X k i j n SA SB SC) := by
  have hs0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) := measurable_shiftSeq 0
  have hae : {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA ∧ Bfun X ξ (i + 1 - k) ∈ SB ∧
        Cfun X ξ ∈ SC} =ᵐ[W.lawZ] (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' (⋃ n, PieceSet X k i j n SA SB SC) := by
    filter_upwards [ae_decomp W X] with ξ hξ
    refine propext ?_
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hE, hA, hB, hC⟩
      obtain ⟨n, hmem, e1, e2, e3⟩ := hξ k i j hk hki hE
      refine ⟨n, mem_PieceSet.2 ⟨hmem, mem_Dset.2 ⟨?_, ?_, ?_⟩⟩⟩
      · rw [← e1]; exact hA
      · rw [← e2]; exact hB
      · rw [← e3]; exact hC
    · rintro ⟨n, hn⟩
      obtain ⟨hmem, hD⟩ := mem_PieceSet.1 hn
      obtain ⟨h1, h2, h3⟩ := mem_Dset.1 hD
      have hE : ξ ∈ EEvent k i j := (mem_EEvent_iff k i j hk hki ξ).2 (Set.mem_iUnion.2 ⟨n, hmem⟩)
      obtain ⟨n', hmem', e1, e2, e3⟩ := hξ k i j hk hki hE
      have hnn : n' = n := by
        by_contra hne
        exact Set.disjoint_left.1 (aset_disjoint hk hki hne) hmem' hmem
      subst hnn
      exact ⟨hE, by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩
  rw [measure_congr hae, ← Measure.map_apply hs0 (MeasurableSet.iUnion fun n => measurableSet_PieceSet _ _ _ _ _ _ _ _),
    map_shiftSeq_zero]
  refine measure_iUnion (fun n m hnm => ?_) fun n => measurableSet_PieceSet _ _ _ _ _ _ _ _
  exact (aset_disjoint hk hki hnm).mono (PieceSet_subset _ _ _ _ _ _ _ _) (PieceSet_subset _ _ _ _ _ _ _ _)

theorem lawZ_K (W : Weights) (X : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (SA SB SC : Set ℤ) :
    W.lawZ {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA ∧ Bfun X ξ (i + 1 - k) ∈ SB ∧
        Cfun X ξ ∈ SC} =
      W.lawZ {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA} *
        W.lawZ {ξ | busLim X (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) ∈ SB} *
        W.lawZ {ξ | -busLimY X (shiftSeq ξ 0) 1 ∈ SC} := by
  have hs0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) := measurable_shiftSeq 0
  have h0 : {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA} =
      {ξ | ξ ∈ EEvent k i j ∧ Afun X ξ (i + 1 - k) ∈ SA ∧ Bfun X ξ (i + 1 - k) ∈ (Set.univ : Set ℤ) ∧
        Cfun X ξ ∈ (Set.univ : Set ℤ)} := by
    ext ξ; simp
  rw [h0, lawZ_Xi W X k i j hk hki, lawZ_Xi W X k i j hk hki]
  rw [tsum_congr fun n => lawN_PieceSet_factor W X k i j n SA SB SC, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_right]
  have hB : MeasurableSet {ζ : ℕ → Step | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ SB} :=
    measurable_busLim X _ (MeasurableSet.of_discrete)
  have hC : MeasurableSet {ζ : ℕ → Step | busLimY X ζ 1 ∈ (fun y : ℤ => -y) ⁻¹' SC} :=
    measurable_busLimY X 1 (MeasurableSet.of_discrete)
  have hlaw : ∀ {R : Set (ℕ → Step)}, MeasurableSet R →
      W.lawN R = W.lawZ ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' R) := fun {R} hR => by
    rw [← Measure.map_apply hs0 hR, map_shiftSeq_zero]
  rw [hlaw hB, hlaw hC]
  rfl

end BipolarUniversality.FuncEq

end
