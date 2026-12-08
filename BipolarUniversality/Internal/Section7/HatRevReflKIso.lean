module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflOrder
public import BipolarUniversality.Internal.Section7.HatRevReflClass
public import BipolarBusemann.Internal.KMSW.Thm25Iso
public import BipolarBusemann.Internal.KMSW.QBridge
public import BipolarBusemann.Internal.KMSW.KMapPlanar

/-!
# Section 7: `KIso` transfer for reversal + reflection (Lemma 7.8, Step 2)

Two `KIso`s `K : KIso s M` and `K' : KIso s' M'` with `M' ≅ revReflMap M` give a `RevBdyCorr s s'` whenever
`s`, `s'` are good and `M`, `M'` have no missing edges.  The dart bijection is
`kisoEh K ≫ (D.e)⁻¹ ≫ kisoEh K'`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

section KIsoFacts

variable {N : ℕ} {s : KState} {M : DirectedMapWithMissing (Fin N)}

/-- The vertex id of a dart of a good state determines the rotation cycle of the corresponding dart of `M`. -/
theorem kiso_vt_eq_iff (K : KIso s M) (hs : Good s) (x y : Fin (2 * s.E.length)) :
    s.vt x.1 = s.vt y.1 ↔
      M.toCombinatorialMap.rot.SameCycle ((Thm25.kisoEh K).symm x) ((Thm25.kisoEh K).symm y) := by
  rw [Good.vt_eq_iff hs]
  have hcomm : ∀ d, Thm25.kisoEh K (M.toCombinatorialMap.rot d) = (kmapCM s hs).rot (Thm25.kisoEh K d) := by
    intro d
    rw [Thm25.rot_eq M.toCombinatorialMap d]
    have h1 := Thm25.kisoEh_alpha K (M.toCombinatorialMap.faceSucc.symm d)
    have h2 := Thm25.kisoEh_phi K hs (M.toCombinatorialMap.faceSucc.symm d)
    rw [Equiv.apply_symm_apply] at h2
    show _ = (alphaPerm s.E.length * (phiOf hs)⁻¹) _
    rw [h1, Equiv.Perm.mul_apply]
    congr 1
    rw [h2]
    simp
  have := Thm25.sameCycle_transport (Thm25.kisoEh K) M.toCombinatorialMap.rot (kmapCM s hs).rot hcomm
    ((Thm25.kisoEh K).symm x) ((Thm25.kisoEh K).symm y)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact this.symm

theorem kiso_present (K : KIso s M) (hM : ∀ d, ¬ M.missing d) :
    ∀ e < s.E.length, (s.edge e).missing = false := by
  intro e he
  obtain ⟨d, hd⟩ := (Thm25.kisoEh K).surjective ⟨2 * e, by omega⟩
  have h1 := K.missing d
  have h2 : ¬ ((s.E[(K.e d).1 / 2]?).map ERec.missing = some true) := fun h => hM d (h1.mpr h)
  have h3 : (Thm25.kisoEh K d).1 = 2 * e := congrArg Fin.val hd
  have h4 : (K.e d).1 = 2 * e := h3
  rw [h4, show 2 * e / 2 = e by omega] at h2
  rw [edge_of_lt s he]
  by_contra h
  apply h2
  have h5 : (s.E[e]).missing = true := by simpa using h
  simp [List.getElem?_eq_getElem he, h5]

theorem kiso_tail_iff (K : KIso s M) (hM : ∀ d, ¬ M.missing d) (d : Fin N) :
    M.tail d ↔ (Thm25.kisoEh K d).1 % 2 = 0 := by
  have hd : (K.e d).1 < 2 * s.E.length := (K.e d).2
  rw [K.tail d, KState.presentFwd_iff hd]
  have := kiso_present K hM (e := (K.e d).1 / 2) (by omega)
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, this⟩

/-- `|UL|` is the left boundary length of the represented map. -/
theorem UL_length_eq_leftLen (K : KIso s M) (hM : ∀ d, ¬ M.missing d) (hs : Good s) :
    s.UL.length = leftLen M := by
  classical
  have hUR := UR_nil hs (kiso_present K hM)
  unfold leftLen
  have h1 : Nat.card {d : Fin N // M.IsOuter d ∧ ¬ M.missing d ∧ M.tail d} =
      Nat.card {x : Fin (2 * s.E.length) // x.1 ∈ s.outerCycle ∧ x.1 % 2 = 0} := by
    refine Nat.card_congr ((Thm25.kisoEh K).subtypeEquiv fun d => ?_)
    rw [Thm25.kisoEh_outer K hs d, kiso_tail_iff K hM d]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hM d, h.2⟩⟩
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← List.toFinset_card_of_nodup (UL_nodup hs.inv.wf)]
  refine Finset.card_bij (fun e he => (⟨2 * e, ?_⟩ : Fin (2 * s.E.length))) ?_ ?_ ?_
  · have := UL_lt hs (List.mem_toFinset.mp he)
    omega
  · intro e he
    have := UL_lt hs (List.mem_toFinset.mp he)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(RevBdyCorr.fwd_mem_outer hUR e).mpr (List.mem_toFinset.mp he), by omega⟩
  · intro a ha b hb h
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.1 / 2, ?_, Fin.ext (by simp only; omega)⟩
    have h2 := (RevBdyCorr.fwd_mem_outer hUR (x.1 / 2)).mp (by
      rw [show 2 * (x.1 / 2) = x.1 by omega]; exact hx.1)
    exact List.mem_toFinset.mpr h2

end KIsoFacts

section Corr

variable {N N' : ℕ} {s s' : KState} {M : DirectedMapWithMissing (Fin N)}
  {M' : DirectedMapWithMissing (Fin N')}

/-- The dart bijection `kisoEh K ≫ (D.e)⁻¹ ≫ kisoEh K'`. -/
noncomputable def kisoRevDelta (K : KIso s M) (K' : KIso s' M') (D : DIso M' (revReflMap M)) :
    Fin (2 * s.E.length) ≃ Fin (2 * s'.E.length) :=
  ((Thm25.kisoEh K).symm.trans D.e.symm).trans (Thm25.kisoEh K')

theorem kisoRevDelta_apply (K : KIso s M) (K' : KIso s' M') (D : DIso M' (revReflMap M))
    (x : Fin (2 * s.E.length)) :
    kisoRevDelta K K' D x = Thm25.kisoEh K' (D.e.symm ((Thm25.kisoEh K).symm x)) := rfl

theorem kisoRevDelta_alpha (K : KIso s M) (K' : KIso s' M') (D : DIso M' (revReflMap M))
    (x : Fin (2 * s.E.length)) :
    kisoRevDelta K K' D (alphaPerm s.E.length x) =
      alphaPerm s'.E.length (kisoRevDelta K K' D x) := by
  rw [kisoRevDelta_apply, kisoRevDelta_apply]
  have h1 : (Thm25.kisoEh K).symm (alphaPerm s.E.length x) =
      M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x) := by
    rw [Equiv.symm_apply_eq, Thm25.kisoEh_alpha, Equiv.apply_symm_apply]
  have h2 : D.e.symm (M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x)) =
      M'.toCombinatorialMap.edgeInv (D.e.symm ((Thm25.kisoEh K).symm x)) := by
    rw [Equiv.symm_apply_eq, D.edgeInv, Equiv.apply_symm_apply]
    rfl
  rw [h1, h2, Thm25.kisoEh_alpha K']

/-- The `RevBdyCorr` of two representing states of `M` and of its reversal-reflection. -/
noncomputable def kisoRevBdyCorr (hs : Good s) (hs' : Good s') (hM : ∀ d, ¬ M.missing d)
    (hM' : ∀ d, ¬ M'.missing d) (K : KIso s M) (K' : KIso s' M') (D : DIso M' (revReflMap M)) :
    RevBdyCorr s s' where
  δ := kisoRevDelta K K' D
  alpha := kisoRevDelta_alpha K K' D
  vt := fun x y => by
    rw [kiso_vt_eq_iff K hs, kiso_vt_eq_iff K' hs']
    have hcomm : ∀ d, D.e (M'.toCombinatorialMap.rot d) = (revReflMap M).toCombinatorialMap.rot (D.e d) :=
      D.rot
    have h1 := Thm25.sameCycle_transport D.e M'.toCombinatorialMap.rot
      (revReflMap M).toCombinatorialMap.rot hcomm (D.e.symm ((Thm25.kisoEh K).symm x))
      (D.e.symm ((Thm25.kisoEh K).symm y))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [kisoRevDelta_apply, kisoRevDelta_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h1]
    exact (Equiv.Perm.sameCycle_inv (f := M.toCombinatorialMap.rot)).symm
  par := fun x => by
    have h1 := (kiso_tail_iff K' hM' (D.e.symm ((Thm25.kisoEh K).symm x)))
    have h2 := D.tail (D.e.symm ((Thm25.kisoEh K).symm x))
    rw [Equiv.apply_symm_apply] at h2
    have h3 := kiso_tail_iff K hM (M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x))
    rw [Thm25.kisoEh_alpha, Equiv.apply_symm_apply, alphaPerm_val] at h3
    have h4 : (revReflMap M).tail ((Thm25.kisoEh K).symm x) ↔
        M.tail (M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x)) := Iff.rfl
    have h5 := RevDartCorr.xor1_mod x.1
    rw [kisoRevDelta_apply]
    have := h1.symm.trans (h2.trans (h4.trans h3))
    omega
  present := kiso_present K hM
  present' := kiso_present K' hM'
  outer := fun x => by
    rw [← kisoRevDelta_alpha K K' D x, kisoRevDelta_apply]
    have h1 := Thm25.kisoEh_outer K hs ((Thm25.kisoEh K).symm x)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    have h2 := Thm25.kisoEh_outer K' hs'
      (D.e.symm ((Thm25.kisoEh K).symm (alphaPerm s.E.length x)))
    rw [← h2]
    have h3 := D.outer (D.e.symm ((Thm25.kisoEh K).symm (alphaPerm s.E.length x)))
    rw [Equiv.apply_symm_apply] at h3
    rw [h3, revReflMap.isOuter_iff]
    have h4 : (Thm25.kisoEh K).symm (alphaPerm s.E.length x) =
      M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x) := by
      rw [Equiv.symm_apply_eq, Thm25.kisoEh_alpha, Equiv.apply_symm_apply]
    rw [h4]
    change _ ↔ M.IsOuter (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.edgeInv _))
    rw [M.toCombinatorialMap.edgeInv_invol]

end Corr


end BipolarUniversality.Section7

end
