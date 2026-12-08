module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflIsoOrder
public import BipolarUniversality.Internal.Section7.HatRevReflKIso
public import BipolarUniversality.Internal.Section7.HatRevReflTransfer

/-!
# Section 7: class invariance of distances between upper-left boundary vertices

If two good states `s`, `s'` represent the same class `c ∈ M_{n,ℓ,r}` then `|UL s| = |UL s'| = ℓ` and for
`a, b ≤ ℓ` the distance (LDP or SDP) between the `a`-th and `b`-th upper-left vertices is the same in the stage
quivers of `s` and `s'` (`ulDist_eq_of_KReps`).  This is the isomorphism-invariance used for Cor 7.3.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

section Corr

variable {N N' : ℕ} {s s' : KState} {M : DirectedMapWithMissing (Fin N)}
  {M' : DirectedMapWithMissing (Fin N')}

/-- The dart bijection `kisoEh K ≫ D.e ≫ kisoEh K'`. -/
noncomputable def kisoIsoDelta (K : KIso s M) (K' : KIso s' M') (D : DIso M M') :
    Fin (2 * s.E.length) ≃ Fin (2 * s'.E.length) :=
  ((Thm25.kisoEh K).symm.trans D.e).trans (Thm25.kisoEh K')

theorem kisoIsoDelta_apply (K : KIso s M) (K' : KIso s' M') (D : DIso M M')
    (x : Fin (2 * s.E.length)) :
    kisoIsoDelta K K' D x = Thm25.kisoEh K' (D.e ((Thm25.kisoEh K).symm x)) := rfl

theorem kisoIsoDelta_alpha (K : KIso s M) (K' : KIso s' M') (D : DIso M M')
    (x : Fin (2 * s.E.length)) :
    kisoIsoDelta K K' D (alphaPerm s.E.length x) =
      alphaPerm s'.E.length (kisoIsoDelta K K' D x) := by
  rw [kisoIsoDelta_apply, kisoIsoDelta_apply]
  have h1 : (Thm25.kisoEh K).symm (alphaPerm s.E.length x) =
      M.toCombinatorialMap.edgeInv ((Thm25.kisoEh K).symm x) := by
    rw [Equiv.symm_apply_eq, Thm25.kisoEh_alpha, Equiv.apply_symm_apply]
  rw [h1, D.edgeInv, Thm25.kisoEh_alpha K']

/-- The `IsoBdyCorr` of two representing states of isomorphic maps. -/
noncomputable def kisoIsoBdyCorr (hs : Good s) (hs' : Good s') (hM : ∀ d, ¬ M.missing d)
    (hM' : ∀ d, ¬ M'.missing d) (K : KIso s M) (K' : KIso s' M') (D : DIso M M') :
    IsoBdyCorr s s' where
  δ := kisoIsoDelta K K' D
  alpha := kisoIsoDelta_alpha K K' D
  vt := fun x y => by
    rw [kiso_vt_eq_iff K hs, kiso_vt_eq_iff K' hs']
    have h1 := Thm25.sameCycle_transport D.e M.toCombinatorialMap.rot M'.toCombinatorialMap.rot D.rot
      ((Thm25.kisoEh K).symm x) ((Thm25.kisoEh K).symm y)
    rw [kisoIsoDelta_apply, kisoIsoDelta_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h1
  par := fun x => by
    have h1 := kiso_tail_iff K' hM' (D.e ((Thm25.kisoEh K).symm x))
    have h2 := D.tail ((Thm25.kisoEh K).symm x)
    have h3 := kiso_tail_iff K hM ((Thm25.kisoEh K).symm x)
    rw [Equiv.apply_symm_apply] at h3
    rw [kisoIsoDelta_apply]
    have := h3.symm.trans (h2.trans h1)
    omega
  present := kiso_present K hM
  present' := kiso_present K' hM'
  outer := fun x => by
    rw [kisoIsoDelta_apply]
    have h1 := Thm25.kisoEh_outer K hs ((Thm25.kisoEh K).symm x)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, ← Thm25.kisoEh_outer K' hs']
    exact D.outer _

end Corr

theorem ulDist_eq_of_KReps {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s s' : KState} (hs : Good s) (hs' : Good s')
    (h : KReps s c) (h' : KReps s' c) (X : XDPKind) {a b u v u' v' : ℕ} (ha : a ≤ ℓ) (hb : b ≤ ℓ)
    (hu : ulVtx s a = some u) (hv : ulVtx s b = some v)
    (hu' : ulVtx s' a = some u') (hv' : ulVtx s' b = some v') :
    X.dist (stageV s' u' (ulVtx_lt hs' hu')) (stageV s' v' (ulVtx_lt hs' hv')) =
      X.dist (stageV s u (ulVtx_lt hs hu)) (stageV s v (ulVtx_lt hs hv)) := by
  obtain ⟨M0, rfl, ⟨K⟩⟩ := h
  obtain ⟨M1, hM1, ⟨K'⟩⟩ := h'
  obtain ⟨D⟩ := Quotient.exact hM1.symm
  have C := kisoIsoBdyCorr hs hs' M0.2.1.noMissing M1.2.1.noMissing K K' D
  have hℓ : s.UL.length = ℓ := by
    rw [UL_length_eq_leftLen K M0.2.1.noMissing hs]; exact M0.2.2.1
  exact C.dist_ul hs hs' X (by omega) (by omega) hu hv hu' hv'

/-- `|UL|` of a representing good state is `ℓ`; both boundaries of the reversed-reflected pair as well. -/
theorem UL_length_eq_of_KReps {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s s' : KState} (hs : Good s) (hs' : Good s')
    (h : KReps s c) (h' : KReps s' c) : s.UL.length = s'.UL.length := by
  rw [UL_length_of_KReps hs h, UL_length_of_KReps hs' h']

end BipolarUniversality.Section7

end
