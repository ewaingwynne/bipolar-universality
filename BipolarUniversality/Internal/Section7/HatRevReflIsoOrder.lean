module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflIsoCorr
public import BipolarUniversality.Internal.Section7.HatRevReflBdy

/-!
# Section 7: the upper-left chain under an orientation-preserving correspondence

For an `IsoBdyCorr s s'` the edge bijection carries `UL` onto `UL'`, `|UL s| = |UL s'|`, and the vertex
bijection `ψ` preserves the chain: `ψ (ulVtx s k) = ulVtx s' k` (`IsoBdyCorr.ulVtx_corr`); hence distances between
chain vertices agree (`IsoBdyCorr.dist_ul`).
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

namespace IsoBdyCorr

variable {s s' : KState}

theorem mem_UL_iff (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    e.1 ∈ s.UL ↔ (C.edgeFun e).1 ∈ s'.UL := by
  have hUR := UR_nil hs C.present
  have hUR' := UR_nil hs' C.present'
  have h := C.outer (RevDartCorr.fwd e)
  rw [← C.edgeFun_fwd] at h
  exact (RevBdyCorr.fwd_mem_outer hUR e.1).symm.trans (h.trans (RevBdyCorr.fwd_mem_outer hUR' _))

theorem UL_length_eq (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') :
    s.UL.length = s'.UL.length := by
  classical
  rw [← List.toFinset_card_of_nodup (UL_nodup hs.inv.wf),
    ← List.toFinset_card_of_nodup (UL_nodup hs'.inv.wf)]
  let F : ℕ → ℕ := fun e => if h : e < s.E.length then (C.edgeFun ⟨e, h⟩).1 else 0
  let G : ℕ → ℕ := fun e => if h : e < s'.E.length then (C.edgeEquiv.symm ⟨e, h⟩).1 else 0
  refine Finset.card_nbij' F G ?_ ?_ ?_ ?_
  · intro e he
    have he' : e ∈ s.UL := by simpa using he
    have hlt := UL_lt hs he'
    simp only [F, hlt, ↓reduceDIte]
    simpa using (C.mem_UL_iff hs hs' ⟨e, hlt⟩).mp he'
  · intro e he
    have he' : e ∈ s'.UL := by simpa using he
    have hlt := UL_lt hs' he'
    simp only [G, hlt, ↓reduceDIte]
    have h2 := (C.mem_UL_iff hs hs' (C.edgeEquiv.symm ⟨e, hlt⟩)).mpr (by
      have := C.edgeEquiv.apply_symm_apply ⟨e, hlt⟩
      rw [C.edgeEquiv_apply] at this
      rw [this]; exact he')
    simpa using h2
  · intro e he
    have he' : e ∈ s.UL := by simpa using he
    have hlt := UL_lt hs he'
    have h2 : (C.edgeFun ⟨e, hlt⟩).1 < s'.E.length := (C.edgeFun ⟨e, hlt⟩).2
    simp only [F, G, hlt, h2, ↓reduceDIte]
    have := C.edgeEquiv.symm_apply_apply ⟨e, hlt⟩
    exact congrArg Fin.val this
  · intro e he
    have he' : e ∈ s'.UL := by simpa using he
    have hlt := UL_lt hs' he'
    have h2 : (C.edgeEquiv.symm ⟨e, hlt⟩).1 < s.E.length := (C.edgeEquiv.symm ⟨e, hlt⟩).2
    simp only [F, G, hlt, h2, ↓reduceDIte]
    have := C.edgeEquiv.apply_symm_apply ⟨e, hlt⟩
    exact congrArg Fin.val this

theorem edge_idx (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') {m : ℕ} (hm : m < s.UL.length) :
    ∃ (j : ℕ) (hj : j < s'.UL.length),
      s'.UL[j] = (C.edgeFun ⟨s.UL[m], UL_lt hs (List.getElem_mem hm)⟩).1 := by
  have h := (C.mem_UL_iff hs hs' ⟨s.UL[m], UL_lt hs (List.getElem_mem hm)⟩).mp (List.getElem_mem hm)
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp h
  exact ⟨j, hj, hj'⟩

theorem ulVtx_corr_aux (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') :
    ∀ i, i ≤ s.UL.length → ∀ v v' (hv : ulVtx s i = some v), ulVtx s' i = some v' →
      (C.toDartCorr.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 = v' := by
  have hLL := LL_nil hs C.present
  have hn := C.UL_length_eq hs hs'
  have hne := hs.inv.wf.ne
  have hpos : 0 < s.UL.length := List.length_pos_iff.mpr hne
  intro i
  induction i with
  | zero =>
    intro _ v v' hv hv'
    obtain ⟨j, hj, hjeq⟩ := C.edge_idx hs hs' hpos
    set e : Fin s.E.length := ⟨s.UL[0], UL_lt hs (List.getElem_mem hpos)⟩ with he
    have hvtail : v = (s.edge e.1).tail := by
      have h1 := ulVtx_zero' (s := s) hne
      rw [hv] at h1
      exact Option.some.inj h1
    have hT := C.edge_tail hs hs' e
    have h3 : (s'.edge s'.UL[j]).tail = (C.toDartCorr.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 := by
      rw [hjeq, hT]
      exact C.toDartCorr.vtxEquiv_congr hs hs' _ _ hvtail.symm
    have hj0 : j = 0 := by
      by_contra hj0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj'lt : j' < s'.UL.length := by omega
      have hf : s'.UL[j'] ∈ s'.UL := List.getElem_mem hj'lt
      have hflt := UL_lt hs' hf
      set g := C.edgeEquiv.symm ⟨s'.UL[j'], hflt⟩ with hg
      have hgeq : C.edgeFun g = ⟨s'.UL[j'], hflt⟩ := by
        have := C.edgeEquiv.apply_symm_apply ⟨s'.UL[j'], hflt⟩
        rwa [C.edgeEquiv_apply] at this
      have hH := C.edge_head hs hs' g
      rw [hgeq] at hH
      have hchain := UL_chain hs' j' hj
      have h4 : (s'.edge s'.UL[j']).head = (C.toDartCorr.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 := by
        rw [hchain]; exact h3
      simp only at hH
      rw [h4] at hH
      have := (C.toDartCorr.vtxEquiv hs hs').injective (Subtype.ext hH)
      have h5 : (s.edge g.1).head = v := (congrArg Subtype.val this).symm
      exact not_head_source hs hLL g.2 (C.present _ g.2) hv h5
    subst hj0
    rw [← h3]
    have := ulVtx_zero' (s := s') (hs'.inv.wf.ne)
    rw [this] at hv'
    exact Option.some.inj hv'
  | succ i ih =>
    intro hi v v' hv hv'
    have hmlt : i < s.UL.length := by omega
    obtain ⟨j, hj, hjeq⟩ := C.edge_idx hs hs' hmlt
    set e : Fin s.E.length := ⟨s.UL[i], UL_lt hs (List.getElem_mem hmlt)⟩ with he
    have hi' : i < s'.UL.length := by omega
    have hw : ulVtx s i = some (s.edge e.1).tail := ulVtx_tail hs hmlt
    have hw' : ulVtx s' i = some (s'.edge s'.UL[i]).tail := ulVtx_tail hs' hi'
    have hih := ih (by omega) _ _ hw hw'
    have hT := C.edge_tail hs hs' e
    have h3 : (s'.edge s'.UL[j]).tail = (s'.edge s'.UL[i]).tail := by
      rw [hjeq, hT, ← hih]
    have hji : j = i := by
      refine ulVtx_inj' hs' C.present' (by omega) (by omega) (v := (s'.edge s'.UL[j]).tail)
        (ulVtx_tail hs' hj) ?_
      rw [h3]; exact hw'
    subst hji
    have hH := C.edge_head hs hs' e
    rw [← hjeq] at hH
    have hv'' : ulVtx s' (j + 1) = some (s'.edge s'.UL[j]).head := ulVtx_succ j hj
    rw [hv'] at hv''
    have hv2 : ulVtx s (j + 1) = some (s.edge e.1).head := ulVtx_succ j hmlt
    rw [hv] at hv2
    rw [Option.some.inj hv'', hH]
    exact C.toDartCorr.vtxEquiv_congr hs hs' _ _ (Option.some.inj hv2)

/-- The vertex bijection preserves the upper-left chain. -/
theorem ulVtx_corr (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') {k v v' : ℕ}
    (hk : k ≤ s.UL.length) (hv : ulVtx s k = some v) (hv' : ulVtx s' k = some v') :
    (C.toDartCorr.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 = v' :=
  C.ulVtx_corr_aux hs hs' k hk v v' hv hv'

/-- Distances between chain vertices agree. -/
theorem dist_ul (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (X : XDPKind) {a b u v u' v' : ℕ}
    (ha : a ≤ s.UL.length) (hb : b ≤ s.UL.length)
    (hu : ulVtx s a = some u) (hv : ulVtx s b = some v)
    (hu' : ulVtx s' a = some u') (hv' : ulVtx s' b = some v') :
    X.dist (stageV s' u' (ulVtx_lt hs' hu')) (stageV s' v' (ulVtx_lt hs' hv')) =
      X.dist (stageV s u (ulVtx_lt hs hu)) (stageV s v (ulVtx_lt hs hv)) := by
  have h := C.dist_eq hs hs' X ⟨u, ulVtx_lt hs hu⟩ ⟨v, ulVtx_lt hs hv⟩
  have e1 : C.toDartCorr.vtxEquiv hs hs' ⟨u, ulVtx_lt hs hu⟩ = ⟨u', ulVtx_lt hs' hu'⟩ :=
    Subtype.ext (C.ulVtx_corr hs hs' ha hu hu')
  have e2 : C.toDartCorr.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩ = ⟨v', ulVtx_lt hs' hv'⟩ :=
    Subtype.ext (C.ulVtx_corr hs hs' hb hv hv')
  rw [e1, e2] at h
  exact h

end IsoBdyCorr

end BipolarUniversality.Section7

end
