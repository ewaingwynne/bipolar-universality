module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflCorr
public import BipolarUniversality.Internal.Section7.HatRevReflBdy

/-!
# Section 7: reversal of the upper-left chain under a reversing dart correspondence (Lemma 7.8, Step 2)

A `RevBdyCorr s s'` is a `RevDartCorr` which also matches the external face: `x` lies on the outer cycle of `s`
iff `δ x ^^^ 1` lies on the outer cycle of `s'`.  Then `UL` is carried bijectively to `UL'` by the edge bijection,
`|UL s| = |UL s'|`, and the vertex bijection `ψ` reverses the chain: `ψ (ulVtx s k) = ulVtx s' (|UL| - k)`
(`RevBdyCorr.ulVtx_corr`).
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

/-- A reversing dart correspondence matching the external faces. -/
structure RevBdyCorr (s s' : KState) extends RevDartCorr s s' where
  outer : ∀ x, x.1 ∈ s.outerCycle ↔ (alphaPerm s'.E.length (δ x)).1 ∈ s'.outerCycle

/-- The vertex `v < nv` of the stage quiver. -/
def stageV (s : KState) (v : ℕ) (h : v < s.nv) : StageVtx s := ⟨v, h⟩

namespace RevBdyCorr

variable {s s' : KState}

theorem fwd_mem_outer (hUR : s.UR = []) (e : ℕ) : 2 * e ∈ s.outerCycle ↔ e ∈ s.UL := by
  rw [mem_outerCycle_iff]
  simp only [hUR, List.not_mem_nil, false_and, exists_false]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · have : a = e := by omega
      exact this ▸ ha
    · omega
  · intro he
    exact Or.inl ⟨e, he, rfl⟩

theorem mem_UL_iff (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    e.1 ∈ s.UL ↔ (C.edgeFun e).1 ∈ s'.UL := by
  have hUR := UR_nil hs C.present
  have hUR' := UR_nil hs' C.present'
  have h := C.outer (RevDartCorr.fwd e)
  have h1 : alphaPerm s'.E.length (C.δ (RevDartCorr.fwd e)) = RevDartCorr.fwd (C.edgeFun e) := by
    rw [← C.alpha, ← C.edgeFun_fwd]
  rw [h1] at h
  exact (fwd_mem_outer hUR e.1).symm.trans (h.trans (fwd_mem_outer hUR' _))

theorem UL_length_eq (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') :
    s.UL.length = s'.UL.length := by
  classical
  rw [← List.toFinset_card_of_nodup (UL_nodup hs.inv.wf), ← List.toFinset_card_of_nodup (UL_nodup hs'.inv.wf)]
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

theorem psi_congr (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') {a b : ℕ} (pa : a < s.nv)
    (pb : b < s.nv) (h : a = b) :
    (C.vtxEquiv hs hs' ⟨a, pa⟩).1 = (C.vtxEquiv hs hs' ⟨b, pb⟩).1 := by
  subst h; rfl

/-- The image under `Θ` of the `m`-th edge of `UL` is the `j`-th edge of `UL'` for some `j`. -/
theorem edge_idx (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') {m : ℕ} (hm : m < s.UL.length) :
    ∃ (j : ℕ) (hj : j < s'.UL.length),
      s'.UL[j] = (C.edgeFun ⟨s.UL[m], UL_lt hs (List.getElem_mem hm)⟩).1 := by
  have h := (C.mem_UL_iff hs hs' ⟨s.UL[m], UL_lt hs (List.getElem_mem hm)⟩).mp (List.getElem_mem hm)
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp h
  exact ⟨j, hj, hj'⟩

theorem ulVtx_corr_aux (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') :
    ∀ i, i ≤ s.UL.length → ∀ v v' (hv : ulVtx s (s.UL.length - i) = some v),
      ulVtx s' i = some v' → (C.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 = v' := by
  have hUR := UR_nil hs C.present
  have hn := C.UL_length_eq hs hs'
  have hne := hs.inv.wf.ne
  have hpos : 0 < s.UL.length := List.length_pos_iff.mpr hne
  intro i
  induction i with
  | zero =>
    intro _ v v' hv hv'
    obtain ⟨m, hm⟩ : ∃ m, s.UL.length = m + 1 := ⟨s.UL.length - 1, by omega⟩
    have hmlt : m < s.UL.length := by omega
    obtain ⟨j, hj, hjeq⟩ := C.edge_idx hs hs' hmlt
    set e : Fin s.E.length := ⟨s.UL[m], UL_lt hs (List.getElem_mem hmlt)⟩ with he
    have hvhead : v = (s.edge e.1).head := by
      have h1 : ulVtx s s.UL.length = some (s.edge s.UL[m]).head := by
        rw [hm]; exact ulVtx_succ m (by omega)
      rw [Nat.sub_zero] at hv
      rw [hv] at h1
      exact Option.some.inj h1
    have hT := C.edge_tail hs hs' e
    have h3 : (s'.edge s'.UL[j]).tail = (C.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 := by
      rw [hjeq, hT]
      exact psi_congr C.toRevDartCorr hs hs' _ _ hvhead.symm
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
      have hgUL : g.1 ∈ s.UL := (C.mem_UL_iff hs hs' g).mpr (by rw [hgeq]; exact hf)
      have hH := C.edge_head hs hs' g
      rw [hgeq] at hH
      have hchain := UL_chain hs' j' hj
      have h4 : (s'.edge s'.UL[j']).head = (C.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 := by
        rw [hchain]; exact h3
      simp only at hH
      rw [h4] at hH
      have := (C.vtxEquiv hs hs').injective (Subtype.ext hH)
      have h5 : (s.edge g.1).tail = v := (congrArg Subtype.val this).symm
      have h6 : ulVtx s s.UL.length = some (s.edge s.active).head := ulVtx_last hs
      rw [Nat.sub_zero] at hv
      rw [hv] at h6
      exact not_tail_sink hs hUR g.2 (C.present _ g.2) (h5.trans (Option.some.inj h6))
    subst hj0
    rw [← h3]
    have := ulVtx_zero' (s := s') (hs'.inv.wf.ne)
    rw [this] at hv'
    exact Option.some.inj hv'
  | succ i ih =>
    intro hi v v' hv hv'
    obtain ⟨m, hm⟩ : ∃ m, m = s.UL.length - (i + 1) := ⟨_, rfl⟩
    have hmlt : m < s.UL.length := by omega
    have hnm : s.UL.length - i = m + 1 := by omega
    obtain ⟨j, hj, hjeq⟩ := C.edge_idx hs hs' hmlt
    set e : Fin s.E.length := ⟨s.UL[m], UL_lt hs (List.getElem_mem hmlt)⟩ with he
    have hi' : i < s'.UL.length := by omega
    have hw : ulVtx s (s.UL.length - i) = some (s.edge e.1).head := by
      rw [hnm]; exact ulVtx_succ m hmlt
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
    have hv2 : ulVtx s (s.UL.length - (j + 1)) = some (s.edge e.1).tail := by
      rw [← hm]; exact ulVtx_tail hs hmlt
    rw [hv] at hv2
    rw [Option.some.inj hv'', hH]
    exact psi_congr C.toRevDartCorr hs hs' _ _ (Option.some.inj hv2)

/-- The vertex bijection reverses the upper-left chain: `ψ (ulVtx s k) = ulVtx s' (|UL| - k)`. -/
theorem ulVtx_corr (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') {k v v' : ℕ}
    (hk : k ≤ s.UL.length) (hv : ulVtx s k = some v) (hv' : ulVtx s' (s.UL.length - k) = some v') :
    (C.vtxEquiv hs hs' ⟨v, ulVtx_lt hs hv⟩).1 = v' := by
  have h := C.ulVtx_corr_aux hs hs' (s.UL.length - k) (by omega) v v'
    (by rwa [Nat.sub_sub_self hk]) hv'
  exact h

/-- Distances between chain vertices of `s'` equal the distances between the reflected chain vertices of
`s`, with the two ends exchanged. -/
theorem dist_ul (C : RevBdyCorr s s') (hs : Good s) (hs' : Good s') (X : XDPKind) {a b u v u' v' : ℕ}
    (ha : a ≤ s.UL.length) (hb : b ≤ s.UL.length)
    (hu : ulVtx s' a = some u) (hv : ulVtx s' b = some v)
    (hu' : ulVtx s (s.UL.length - a) = some u') (hv' : ulVtx s (s.UL.length - b) = some v') :
    X.dist (stageV s' u (ulVtx_lt hs' hu)) (stageV s' v (ulVtx_lt hs' hv)) =
      X.dist (stageV s v' (ulVtx_lt hs hv')) (stageV s u' (ulVtx_lt hs hu')) := by
  have h := C.dist_eq hs hs' X ⟨v', ulVtx_lt hs hv'⟩ ⟨u', ulVtx_lt hs hu'⟩
  have e1 : C.vtxEquiv hs hs' ⟨u', ulVtx_lt hs hu'⟩ = ⟨u, ulVtx_lt hs' hu⟩ := by
    apply Subtype.ext
    refine C.ulVtx_corr hs hs' (by omega) hu' ?_
    rwa [Nat.sub_sub_self ha]
  have e2 : C.vtxEquiv hs hs' ⟨v', ulVtx_lt hs hv'⟩ = ⟨v, ulVtx_lt hs' hv⟩ := by
    apply Subtype.ext
    refine C.ulVtx_corr hs hs' (by omega) hv' ?_
    rwa [Nat.sub_sub_self hb]
  rw [e1, e2] at h
  exact h

end RevBdyCorr

end BipolarUniversality.Section7

end
