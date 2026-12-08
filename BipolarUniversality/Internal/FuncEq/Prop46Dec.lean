/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryPhi
public import BipolarUniversality.Internal.FuncEq.LawA
public import BipolarUniversality.Internal.FuncEq.BCLeft

/-!
# Decomposition of `(A, B, C)` on `E^k_{ij}` along the pieces `{τ = n + 1}` (packets P5/P9, part 2)

* `Aset k i j n`: the piece `{L_m ≥ 0 (m ≤ n), L_n = i - k, ζ n = face i j}` of `EsetN`; the pieces are
  pairwise disjoint (`aset_disjoint`), depend only on the first `n + 1` steps (`depsBelow_Aset`) and
  `ζ ∈ Aset k i j n ↔ τ = n + 1` on `E^k_{ij}` (`tauNeg_of_mem_Aset`).
* `ae_decomp`: almost surely, on `E^k_{ij}` with `ζ = shiftSeq ξ 0` in the piece `n`, `ζ' = shiftN (n+1) ζ`:
  `A = phiVal X ℓ c (dlt X ζ' j)` where `(ℓ, c)` is a function of the first `n` steps,
  `B = busLim X ζ' (j+1)` and `C = -busLimY X ζ' 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Walk MeasureTheory

/-- The piece `{L_m ≥ 0 (m ≤ n), L_n = i - k, ζ n = face i j}` of `EsetN`. -/
def Aset (k i j n : ℕ) : Set (ℕ → Step) :=
  Lseq ⁻¹' Bset (i - k) n ∩ {ζ | ζ n = Step.face i j}

theorem EsetN_eq_iUnion (k i j : ℕ) : EsetN k i j = ⋃ n, Aset k i j n := rfl

theorem aset_disjoint {k i j : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) :
    Pairwise (Function.onFun Disjoint (Aset k i j)) := by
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

theorem depsBelow_Aset (k i j n : ℕ) : DepsBelow (n + 1) (Aset k i j n) := by
  intro ζ ζ' h
  have h1 : DepsBelow (n + 1) (Lseq ⁻¹' Bset (i - k) n) := fun a b hab =>
    depsBelow_preimage_Lseq (depsBelow_Bset _ n) a b (fun l hl => hab l (by omega))
  have h2 := h1 ζ ζ' h
  simp only [Set.mem_preimage] at h2
  unfold Aset
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [h2, h n (by omega)]

theorem depsBelow_measurableSet {m : ℕ} {A : Set (ℕ → Step)} (h : DepsBelow m A) :
    MeasurableSet A := by
  have : Nonempty Step := ⟨Step.east⟩
  exact h.measurableSet

theorem measurableSet_Aset (k i j n : ℕ) : MeasurableSet (Aset k i j n) :=
  depsBelow_measurableSet (depsBelow_Aset k i j n)

theorem tauNeg_of_mem_Aset {k i j n : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) (ξ : ℤ → Step)
    (h : shiftSeq ξ 0 ∈ Aset k i j n) : tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) := by
  obtain ⟨⟨hB, hj⟩, hface⟩ := h
  have hcast : (((i - k : ℕ)) : ℤ) = (i : ℤ) - k := by omega
  have hnext : ∀ n' : ℕ, shiftSeq ξ 0 n' = ξ ((n' : ℤ) + 1) := fun n' => by simp [shiftSeq]
  have hL1 : ∀ n' : ℕ, walkSum (n' + 1) (Lseq (shiftSeq ξ 0)) =
      walkSum n' (Lseq (shiftSeq ξ 0)) + Lstep (ξ ((n' : ℤ) + 1)) := fun n' => by
    rw [walkSum_succ]; simp only [Lseq, hnext]
  have hface' : ξ ((n : ℤ) + 1) = Step.face i j := by
    have : shiftSeq ξ 0 n = Step.face i j := hface
    rwa [hnext] at this
  have h5 := hL1 n
  rw [hj, hface', hcast] at h5
  simp only [Lstep_face] at h5
  refine (tauNeg_eq_natCast_iff ξ (n + 1)).2 ⟨by omega, ?_, fun m hm1 hm2 => ?_⟩
  · have : (Zwalk ξ ((n + 1 : ℕ) : ℤ)).1 = -(k : ℤ) := by
      rw [Zwalk_fst_natCast, h5]; omega
    rw [this]; omega
  · rw [Zwalk_fst_natCast]; exact hB m (by omega)


/-- The increments `δ_s = X'(j+1+s) - X'(j+1)` of a Busemann function `X'`. -/
def dlt (X : XDPKind) (ζ' : ℕ → Step) (j : ℕ) (s : ℕ) : ℤ :=
  busLim X ζ' ((j + 1 + s : ℕ) : ℤ) - busLim X ζ' ((j + 1 : ℕ) : ℤ)

/-- **Decomposition of `(A, B, C)` on `E^k_{ij}`.**  Almost surely, on `E^k_{ij}` there is a unique `n` with
`shiftSeq ξ 0 ∈ Aset k i j n` (`τ = n + 1`), and with `ζ = shiftSeq ξ 0`, `ζ' = shiftN (n+1) ζ`:
`A = phiVal X ℓ c (dlt X ζ' j)` (`ℓ`, `c` functions of the first `n` steps), `B = X'(j+1)`, `C = -Y'(1)`. -/
theorem ae_decomp (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ EEvent k i j →
      ∃ n : ℕ, shiftSeq ξ 0 ∈ Aset k i j n ∧
        Afun X ξ (i + 1 - k) = phiVal X (entryLen (shiftSeq ξ 0) n) (entryC X (shiftSeq ξ 0) n)
          (dlt X (shiftN (n + 1) (shiftSeq ξ 0)) j) ∧
        Bfun X ξ (i + 1 - k) = busLim X (shiftN (n + 1) (shiftSeq ξ 0)) ((j + 1 : ℕ) : ℤ) ∧
        Cfun X ξ = - busLimY X (shiftN (n + 1) (shiftSeq ξ 0)) 1 := by
  filter_upwards [ae_Afun_entry W X, ae_Bfun_eq W X, ae_Cfun_eq W X] with ξ hA hB hC k i j hk hki hξ
  obtain ⟨n, ht, -, u, hidx, -, hev⟩ := hA k i j hk hki hξ
  have htn : tauN ξ = n + 1 := tauN_eq ht
  have hsh : shiftSeq ξ (tauN ξ : ℤ) = shiftN (n + 1) (shiftSeq ξ 0) := by
    rw [htn, shiftSeq_natCast]
  have hXp : ∀ m : ℤ, Xp X ξ m = busLim X (shiftN (n + 1) (shiftSeq ξ 0)) m := fun m => by
    unfold Xp; rw [hsh]
  have hYp : Yp X ξ 1 = busLimY X (shiftN (n + 1) (shiftSeq ξ 0)) 1 := by
    unfold Yp; rw [hsh]
  have hmem : shiftSeq ξ 0 ∈ Aset k i j n := by
    have h1 := (mem_EEvent_iff k i j hk hki ξ).1 hξ
    obtain ⟨n', hn'⟩ := Set.mem_iUnion.1 h1
    have := (tauNeg_of_mem_Aset hk hki ξ hn').symm.trans ht
    have h' : n' + 1 = n + 1 := by exact_mod_cast this
    have : n' = n := by omega
    subst this; exact hn'
  refine ⟨n, hmem, ?_, ?_, ?_⟩
  · obtain ⟨T, N, p, -, hp, hpN, hnn, hform⟩ := hev.exists
    rw [← hpN]
    refine phiVal_eq (N := N) (p := p) (fun s hs => ?_) ?_
    · have := hnn s hs
      simpa only [dlt, hXp] using this
    · rw [← hp, hform]
      refine optRange_congr X _ fun s hs => ?_
      have hu : (entryVtx (shiftSeq ξ 0) n)[s]?.getD 0 = u s := by rw [hidx s hs]; rfl
      simp only [entryC, hu, dlt, hXp]
  · rw [hB k i j hk hki hξ, hXp]
  · rw [hC k i j hk hki hξ, hYp]

end BipolarUniversality.FuncEq

end
