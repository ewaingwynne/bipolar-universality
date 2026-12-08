module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpDictUL
public import BipolarUniversality.Internal.Section7.CellLdpUpperBdy
public import BipolarUniversality.Internal.Section7.CellLdpUpperLower
public import BipolarUniversality.Internal.FuncEq.Locality
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarBusemann.Internal.Section4.Lemma43Final

/-!
# The boundary dictionary of the SDP upper bound of Corollary 1.13, bullet 1 (packet S7-G2)

`sdpDict_of_boundaries`: a vertex of the cell `M_{0,n}` that is the tail of an arrow `λ_t`, `t > n`, is, in the
whole-plane map, a boundary vertex `x^n_m`, `-|UL| ≤ m ≤ 1 + |UR|`, of `M_{n,∞}`.  Upper-right and top
vertices are the heads of future arrows, identified literally with the end ids of `M_{n,∞}`
(`head_ur_eq_endId`).  A vertex of the upper-left chain that is not on the upper-right list is, by
`sdpDict_ul_record`, the tail of an arrow `λ_{n+t'}` with `t'` a strict record time of the left walk seen
from time `n`, i.e. `t' = T_k` for the ladder of `M_{n,∞}`.  `ae_sdpDict` is the almost sure version.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Internal.LocalLimit.Exhaust MeasureTheory BipolarUniversality.FuncEq

theorem sdpDict_plane_eq (ξ : ℤ → Step) (n j : ℕ) (σ : Bool) {v a : ℕ}
    (hv : endId (shiftSeq ξ 0) (n + j) σ = v) (ha : endId (shiftSeq ξ (n : ℤ)) j σ = a) :
    planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
      planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v)) := by
  subst hv ha
  change planeVtxOf ξ (n : ℤ) (endId (shiftSeq ξ (n : ℤ)) j σ) =
    planeVtxOf ξ 0 (endId (shiftSeq ξ 0) (n + j) σ)
  rw [planeVtxOf_endId, planeVtxOf_endId]
  congr 2
  push_cast
  ring

/-- **The boundary dictionary** (deterministic form). -/
theorem sdpDict_of_boundaries {ξ : ℤ → Step} (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (n : ℕ) :
    ∀ v t : ℕ, n < t → v < (stage ξ 0 n).nv → endId (shiftSeq ξ 0) t false = v →
      ∃ m : ℤ, -((stage ξ 0 n).UL.length : ℤ) ≤ m ∧ m ≤ 1 + ((stage ξ 0 n).UR.length : ℤ) ∧
        ∃ a : ℕ, xk (shiftSeq ξ (n : ℤ)) m = some a ∧
          planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
            planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t}
              (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v)) := by
  intro v t hnt hv hvt
  unfold stage at hv ⊢
  set ζ := shiftSeq ξ 0 with hζ
  have hshift : shiftSeq ξ (n : ℤ) = stepShift ζ n := stepShift_shiftSeq ξ n
  have hRn : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ (n : ℤ)) m ≤ c := by
    rw [hshift]; exact hR_stepShift hR n
  have hLn : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ (n : ℤ)) m ≤ c := by
    rw [hshift]; exact hL_stepShift hL n
  -- `v` is on the upper boundary
  have hOn : OnUpper (stageN ζ n) v := by
    have hw := (KState.good_stageN ζ t).inv.wf
    have h1 : OnUpper (stageN ζ t) v := by
      refine Or.inl ⟨lamId ζ t, hw.active_mem, Or.inl ?_⟩
      rw [← hvt, endId_eq_edge_ends ζ le_rfl false]; simp
    exact onUpper_stageN hnt.le h1 hv
  by_cases hvur : v ∈ KState.urV (stageN ζ n)
  · -- upper-right side
    simp only [KState.urV, List.mem_cons, List.mem_map] at hvur
    rcases hvur with hft | ⟨e, he, hev⟩
    · -- the terminal vertex of the active edge: `x^n_1`
      have hft' : endId ζ (n + eta (stepShift ζ n) 0) true = v := by
        rw [eta_zero]; simpa [endId] using hft.symm
      refine ⟨((0 + 1 : ℕ) : ℤ), by omega, by omega, endId (shiftSeq ξ (n : ℤ)) (eta (shiftSeq ξ (n : ℤ)) 0) true,
        xk_pos_head hRn 0, ?_⟩
      refine sdpDict_plane_eq ξ n _ true ?_ rfl
      rw [hshift]; exact hft'
    · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 he
      have hplt : p < (stageN ζ n).UR.length := (List.getElem?_eq_some_iff.1 hp).1
      have hh := head_ur_eq_endId hR n p e hp
      refine ⟨((p + 1 + 1 : ℕ) : ℤ), by omega, by omega,
        endId (shiftSeq ξ (n : ℤ)) (eta (shiftSeq ξ (n : ℤ)) (p + 1)) true, xk_pos_head hRn (p + 1), ?_⟩
      refine sdpDict_plane_eq ξ n _ true ?_ rfl
      rw [hshift]; rw [← hev]; exact hh.symm
  · -- upper-left side: `v` is the tail of an edge of `UL`
    have hUL : ∃ (q e : ℕ), (stageN ζ n).UL[q]? = some e ∧ ((stageN ζ n).edge e).tail = v := by
      rcases hOn with ⟨e, he, hev⟩ | hurv
      · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 he
        rcases hev with h | h
        · exact ⟨q, e, hq, h⟩
        · by_cases hql : q + 1 < (stageN ζ n).UL.length
          · obtain ⟨e2, he2⟩ : ∃ e2, (stageN ζ n).UL[q + 1]? = some e2 :=
              ⟨_, List.getElem?_eq_getElem hql⟩
            exact ⟨q + 1, e2, he2, by rw [← (qinv_stageN ζ n).ulchain q e e2 hq he2]; exact h⟩
          · exfalso
            have hlen : (stageN ζ n).UL.length = q + 1 := by
              have := (List.getElem?_eq_some_iff.1 hq).1; omega
            have hact : (stageN ζ n).active = e := by
              apply active_eq
              rw [List.getLast?_eq_getElem?, hlen]; simpa using hq
            apply hvur
            rw [← h, ← hact]; simp [KState.urV]
      · exact absurd hurv hvur
    obtain ⟨q, e0, hq, hqv⟩ := hUL
    have hqlt : q < (stageN ζ n).UL.length := (List.getElem?_eq_some_iff.1 hq).1
    by_cases hqL : q + 1 < (stageN ζ n).UL.length
    · -- the first future arrow out of `v`
      have hex : ∃ t', 0 < t' ∧ endId ζ (n + t') false = v :=
        ⟨t - n, by omega, by rw [show n + (t - n) = t by omega]; exact hvt⟩
      classical
      set t' := Nat.find hex with ht'
      have hmin : 0 < t' ∧ endId ζ (n + t') false = v := Nat.find_spec hex
      have hfirst : ∀ i, 0 < i → i < t' → endId ζ (n + i) false ≠ v := by
        intro i hi hit heq
        exact Nat.find_min hex hit ⟨hi, heq⟩
      obtain ⟨hrec, hwm⟩ := sdpDict_ul_record ζ n v q e0 t' hv hvur hq hqL hqv hmin.1 hmin.2 hfirst
      have hL' := hL_stepShift hL n
      have hIsRec : IsRec (Lw1 (stepShift ζ n)) t' := by
        intro i hi
        rw [Lw1_stepShift, Lw1_stepShift]
        have := hrec i hi
        omega
      obtain ⟨k, hk⟩ := exists_Tk_of_isRec hL' hIsRec
      have hkle : k ≤ LLn (stepShift ζ n) (Tk (stepShift ζ n) k) := (LLn_Tk_strictMono hL').id_le k
      have hcast := LLn_Tk hL' k
      rw [hk] at hkle hcast
      have hULl := UL_length_eq ζ n
      rw [Lw1_stepShift] at hcast
      refine ⟨-(k : ℤ), by omega, by omega, endId (shiftSeq ξ (n : ℤ)) (Tk (shiftSeq ξ (n : ℤ)) k) false,
        xk_neg hLn k, ?_⟩
      refine sdpDict_plane_eq ξ n t' false ?_ ?_
      · exact hmin.2
      · rw [hshift, hk]
    · -- `v` is the tail of the active edge, i.e. `x^n_0`
      have hlen : (stageN ζ n).UL.length = q + 1 := by omega
      have hact : (stageN ζ n).active = e0 := by
        apply active_eq
        rw [List.getLast?_eq_getElem?, hlen]; simpa using hq
      have hv0 : endId ζ (n + 0) false = v := by
        rw [Nat.add_zero, endId_false_eq', hact]; exact hqv
      refine ⟨-((0 : ℕ) : ℤ), by omega, by omega, endId (shiftSeq ξ (n : ℤ)) (Tk (shiftSeq ξ (n : ℤ)) 0) false,
        xk_neg hLn 0, ?_⟩
      refine sdpDict_plane_eq ξ n 0 false hv0 ?_
      rw [Tk_zero]

/-- Almost surely, the boundary dictionary holds for all `n`. -/
theorem ae_sdpDict (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, ∀ v t : ℕ, n < t → v < (stage ξ 0 n).nv →
      endId (shiftSeq ξ 0) t false = v →
      ∃ m : ℤ, -((stage ξ 0 n).UL.length : ℤ) ≤ m ∧ m ≤ 1 + ((stage ξ 0 n).UR.length : ℤ) ∧
        ∃ a : ℕ, xk (shiftSeq ξ (n : ℤ)) m = some a ∧
          planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
            planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t}
              (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v)) := by
  filter_upwards [ae_oscZ W] with ξ hO n
  exact sdpDict_of_boundaries (hL_of_oscZ hO) (hR_of_oscZ hO) n

end BipolarUniversality.Section7
