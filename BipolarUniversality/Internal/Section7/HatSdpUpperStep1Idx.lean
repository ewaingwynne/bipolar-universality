module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairUL
public import BipolarUniversality.Internal.Section7.HatLdpLowerSink
public import BipolarUniversality.Internal.Section7.CellSdpExitPath

/-!
# The tail of a future arrow of the hat cell lies in `J_r` (Lemma 7.8, Step 1, packet S7-L8a)

For a good quadrant walk `ζ` and a time `k` with `ζ k = east` and empty upper-right boundary of `stageN ζ k`, every
vertex `v` of the stage `k` that is the tail of a future arrow (`SdpFutureTail ζ k v`) is the `b`-th vertex of
the upper-left boundary with `zHatIdx ζ (stageN ζ k) ≤ b ≤ |UL|` (`hat_futureTail_idx`).  The arrow `λ_{j'}`,
`j' > k`, is the last upper-left edge of the stage `j'`, hence its tail is the vertex of index `L(j')`, while the
vertices of index `< min_{j > k} L(j)` do not move (`UL_range_eq`) and `ulVtx` is injective (`ulVtx_inj`).
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4

/-- A good quadrant walk attains its minimum after the time `k`. -/
theorem exists_min_val_after {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) :
    ∃ m n1 : ℕ, k + 1 ≤ n1 ∧ (ZwalkN ζ n1).1 = m ∧ ∀ j, k + 1 ≤ j → (m : ℤ) ≤ (ZwalkN ζ j).1 := by
  classical
  have hex : ∃ v : ℕ, ∃ j, k + 1 ≤ j ∧ ((ZwalkN ζ j).1).toNat = v := ⟨_, k + 1, le_rfl, rfl⟩
  obtain ⟨n1, hn1, hn1v⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, n1, hn1, ?_, fun j hj => ?_⟩
  · have := hL n1
    omega
  · have h1 : Nat.find hex ≤ ((ZwalkN ζ j).1).toNat := Nat.find_min' hex ⟨j, hj, rfl⟩
    have := hL j
    omega

theorem UL_last_entry (ζ : ℕ → Step) (n : ℕ) :
    (stageN ζ n).UL[(stageN ζ n).UL.length - 1]? = some (lamId ζ n) := by
  have hne := (inv_stageN ζ n).wf.ne
  have hpos : 0 < (stageN ζ n).UL.length := List.length_pos_iff.mpr hne
  have h1 : (stageN ζ n).UL[(stageN ζ n).UL.length - 1]? =
      some (stageN ζ n).UL[(stageN ζ n).UL.length - 1] := List.getElem?_eq_getElem (by omega)
  rw [h1]
  congr 1
  unfold lamId KState.active
  rw [List.getLast?_eq_getElem?, h1]
  rfl

/-- The upper boundary vertex `v` of `stageN ζ k` (empty `UR`) that is the tail of a future arrow is on `UL`. -/
theorem futureTail_ul_vertex {ζ : ℕ → Step} {k : ℕ} (hUR : (stageN ζ k).UR = []) {v : ℕ}
    (hv : v < (stageN ζ k).nv) (hT : SdpFutureTail ζ k v) :
    ∃ b, b ≤ (stageN ζ k).UL.length ∧ ulVtx (stageN ζ k) b = some v := by
  obtain ⟨k', hk', hkv⟩ := hT
  have hw := (KState.good_stageN ζ k').inv.wf
  have h1 : OnUpper (stageN ζ k') v := by
    refine Or.inl ⟨lamId ζ k', hw.active_mem, Or.inl ?_⟩
    rw [← hkv, endId_eq_edge_ends ζ le_rfl false]; simp
  have h2 := onUpper_stageN hk'.le h1 hv
  have hwk := (KState.good_stageN ζ k).inv.wf
  obtain ⟨e, he, hev⟩ : ∃ e ∈ (stageN ζ k).UL, ((stageN ζ k).edge e).tail = v ∨ ((stageN ζ k).edge e).head = v := by
    rcases h2 with h | h
    · exact h
    · refine ⟨(stageN ζ k).active, hwk.active_mem, Or.inr ?_⟩
      simp only [KState.urV, hUR, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.symm
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.1 he
  have hae' : (stageN ζ k).UL[a]? = some e := by rw [List.getElem?_eq_getElem ha, hae]
  rcases hev with h | h
  · exact ⟨a, by omega, by rw [ulVtx_eq_tail k hae', h]⟩
  · refine ⟨a + 1, by omega, ?_⟩
    unfold ulVtx
    simp [hae', h]

/-- **Claim X.**  The tail of a future arrow of the stage `k` lies in `J_r`: its index in `UL` is at least
`zHatIdx`. -/
theorem hat_futureTail_idx {ζ : ℕ → Step} (hg : QbGood ζ) {k : ℕ} (hk : ζ k = Step.east)
    (hUR : (stageN ζ k).UR = []) {v : ℕ} (hv : v < (stageN ζ k).nv) (hT : SdpFutureTail ζ k v) :
    ∃ b, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧ ulVtx (stageN ζ k) b = some v := by
  have hL := hg.1
  obtain ⟨b, hb, hbv⟩ := futureTail_ul_vertex hUR hv hT
  obtain ⟨m, n1, hn1, hn1m, hm⟩ := exists_min_val_after hL k
  have hz := zHatIdx_eq hg hk hm hn1 hn1m
  refine ⟨b, ?_, hb, hbv⟩
  rw [hz]
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨j', hj', hjv⟩ := hT
  have hlen := (lengths_nonneg hL j').2
  set c : ℕ := ((ZwalkN ζ j').1).toNat with hc
  have hmj : (m : ℤ) ≤ (ZwalkN ζ j').1 := hm j' (by omega)
  have hbc : b < c := by have := hL j'; omega
  have hULlen : (stageN ζ j').UL.length = c + 1 := by have := hL j'; omega
  have hEc : (stageN ζ j').UL[c]? = some (lamId ζ j') := by
    have := UL_last_entry ζ j'
    rwa [hULlen, Nat.add_sub_cancel] at this
  have hvc : ulVtx (stageN ζ j') c = some v := by
    rw [ulVtx_eq_tail j' hEc, ← hjv, endId_eq_edge_ends ζ le_rfl false]
    simp
  have hvb : ulVtx (stageN ζ j') b = some v := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · subst h0
      rw [ulVtx_zero hL] at hbv ⊢
      exact hbv
    · have hUL : (stageN ζ j').UL[b - 1]? = (stageN ζ k).UL[b - 1]? :=
        UL_range_eq hL hj'.le (fun j hj1 _ => by have := hm j (by omega); omega)
      rw [ulVtx_eq_of_UL hj'.le hpos hUL]
      exact hbv
  have hEb : (stageN ζ j').UL[b]? = some (stageN ζ j').UL[b] := List.getElem?_eq_getElem (by omega)
  have := ulVtx_inj j' hEb hEc hvb hvc
  omega

end BipolarUniversality.Section7
