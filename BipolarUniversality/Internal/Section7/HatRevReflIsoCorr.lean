module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflOrder
public import BipolarUniversality.Internal.Section7.HatRevReflIsoDist

/-!
# Section 7: orientation-preserving dart correspondences between two KMSW states

The covariant companion of `RevBdyCorr`: an `IsoBdyCorr s s'` is a dart bijection preserving the edge
involution, the partition by vertex id, forward darts and the external face (all edges present).  It induces a
quiver isomorphism of the stage quivers carrying `ulVtx s k` to `ulVtx s' k`; hence distances between boundary
vertices depend only on the isomorphism class (`IsoBdyCorr.dist_ul`).
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

/-- An orientation-preserving dart correspondence matching the external faces; all edges are present. -/
structure IsoBdyCorr (s s' : KState) extends DartCorr s s' where
  par : ∀ x, x.1 % 2 = (δ x).1 % 2
  present : ∀ e < s.E.length, (s.edge e).missing = false
  present' : ∀ e < s'.E.length, (s'.edge e).missing = false
  outer : ∀ x, x.1 ∈ s.outerCycle ↔ (δ x).1 ∈ s'.outerCycle

namespace IsoBdyCorr

variable {s s' : KState}

/-- The edge corresponding to `e`: the one whose forward dart is `δ (fwd e)`. -/
def edgeFun (C : IsoBdyCorr s s') (e : Fin s.E.length) : Fin s'.E.length :=
  ⟨(C.δ (RevDartCorr.fwd e)).1 / 2, by
    have := (C.δ (RevDartCorr.fwd e)).2
    omega⟩

theorem edgeFun_fwd (C : IsoBdyCorr s s') (e : Fin s.E.length) :
    RevDartCorr.fwd (C.edgeFun e) = C.δ (RevDartCorr.fwd e) := by
  apply Fin.ext
  have h1 : (RevDartCorr.fwd e).1 % 2 = 0 := by simp [RevDartCorr.fwd]
  have h2 : (C.δ (RevDartCorr.fwd e)).1 % 2 = 0 := by rw [← C.par]; exact h1
  show 2 * ((C.δ (RevDartCorr.fwd e)).1 / 2) = (C.δ (RevDartCorr.fwd e)).1
  omega

theorem edgeFun_bijective (C : IsoBdyCorr s s') : Function.Bijective C.edgeFun := by
  constructor
  · intro e1 e2 h
    have h1 := C.edgeFun_fwd e1
    have h2 := C.edgeFun_fwd e2
    rw [h, h2] at h1
    exact RevDartCorr.fwd_injective (C.δ.injective h1.symm)
  · intro e'
    obtain ⟨y, hy⟩ : ∃ y, y = C.δ.symm (RevDartCorr.fwd e') := ⟨_, rfl⟩
    have hev : y.1 % 2 = 0 := by
      have := C.par y
      rw [hy, Equiv.apply_symm_apply] at this
      have h0 : (RevDartCorr.fwd e').1 % 2 = 0 := by simp [RevDartCorr.fwd]
      rw [hy]
      omega
    have hylt : y.1 / 2 < s.E.length := by have := y.2; omega
    refine ⟨⟨y.1 / 2, hylt⟩, ?_⟩
    apply RevDartCorr.fwd_injective
    rw [C.edgeFun_fwd]
    have : RevDartCorr.fwd (⟨y.1 / 2, hylt⟩ : Fin s.E.length) = y := by
      apply Fin.ext; simp only [RevDartCorr.fwd]; omega
    rw [this, hy, Equiv.apply_symm_apply]

/-- The edge bijection. -/
noncomputable def edgeEquiv (C : IsoBdyCorr s s') : Fin s.E.length ≃ Fin s'.E.length :=
  Equiv.ofBijective _ C.edgeFun_bijective

theorem edgeEquiv_apply (C : IsoBdyCorr s s') (e : Fin s.E.length) : C.edgeEquiv e = C.edgeFun e :=
  rfl

theorem edge_tail (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    (s'.edge (C.edgeFun e).1).tail =
      (C.toDartCorr.vtxEquiv hs hs' ⟨(s.edge e.1).tail, (hs.inv.wf.edge_lt e.2).1⟩).1 := by
  have h1 : (s'.edge (C.edgeFun e).1).tail = s'.vt (RevDartCorr.fwd (C.edgeFun e)).1 := by
    simp [RevDartCorr.fwd, vt_fwd]
  have h2 : (s.edge e.1).tail = s.vt (RevDartCorr.fwd e).1 := by simp [RevDartCorr.fwd, vt_fwd]
  rw [h1, C.edgeFun_fwd]
  have := C.toDartCorr.vtxEquiv_apply hs hs' (RevDartCorr.fwd e)
  rw [← this]
  congr 2
  exact Subtype.ext h2.symm

theorem edge_head (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    (s'.edge (C.edgeFun e).1).head =
      (C.toDartCorr.vtxEquiv hs hs' ⟨(s.edge e.1).head, (hs.inv.wf.edge_lt e.2).2⟩).1 := by
  have h1 : (s'.edge (C.edgeFun e).1).head =
      s'.vt (alphaPerm s'.E.length (RevDartCorr.fwd (C.edgeFun e))).1 := by
    rw [RevDartCorr.alpha_fwd, vt_bwd]
  have h2 : (s.edge e.1).head = s.vt (alphaPerm s.E.length (RevDartCorr.fwd e)).1 := by
    rw [RevDartCorr.alpha_fwd, vt_bwd]
  rw [h1, C.edgeFun_fwd, ← C.alpha]
  have := C.toDartCorr.vtxEquiv_apply hs hs' (alphaPerm s.E.length (RevDartCorr.fwd e))
  rw [← this]
  congr 2
  exact Subtype.ext h2.symm

theorem head_eq (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length)
    (y : StageVtx s) (h : (s'.edge (C.edgeFun e).1).head = (C.toDartCorr.vtxEquiv hs hs' y).1) :
    (s.edge e.1).head = y.1 := by
  rw [edge_head C hs hs'] at h
  have := (C.toDartCorr.vtxEquiv hs hs').injective (Subtype.ext h)
  exact congrArg Subtype.val this

theorem tail_eq (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length)
    (x : StageVtx s) (h : (s'.edge (C.edgeFun e).1).tail = (C.toDartCorr.vtxEquiv hs hs' x).1) :
    (s.edge e.1).tail = x.1 := by
  rw [edge_tail C hs hs'] at h
  have := (C.toDartCorr.vtxEquiv hs hs').injective (Subtype.ext h)
  exact congrArg Subtype.val this

/-- Arrows `x ⟶ y` of the stage quiver correspond to arrows `ψ x ⟶ ψ y`. -/
noncomputable def homEquiv (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (x y : StageVtx s) :
    (x ⟶ y) ≃ (C.toDartCorr.vtxEquiv hs hs' x ⟶ C.toDartCorr.vtxEquiv hs hs' y) where
  toFun f := ⟨(C.edgeFun ⟨f.1, f.2.1⟩).1, (C.edgeFun ⟨f.1, f.2.1⟩).2,
    C.present' _ (C.edgeFun _).2, by
      rw [edge_tail C hs hs']
      congr 2
      exact Subtype.ext f.2.2.2.1, by
      rw [edge_head C hs hs']
      congr 2
      exact Subtype.ext f.2.2.2.2⟩
  invFun g :=
    ⟨(C.edgeEquiv.symm ⟨g.1, g.2.1⟩).1, (C.edgeEquiv.symm _).2, C.present _ (C.edgeEquiv.symm _).2,
      C.tail_eq hs hs' _ x (by
        have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
        rw [edgeEquiv_apply] at this
        rw [this]; exact g.2.2.2.1),
      C.head_eq hs hs' _ y (by
        have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
        rw [edgeEquiv_apply] at this
        rw [this]; exact g.2.2.2.2)⟩
  left_inv f := by
    apply Subtype.ext
    have := C.edgeEquiv.symm_apply_apply ⟨f.1, f.2.1⟩
    exact congrArg Fin.val this
  right_inv g := by
    apply Subtype.ext
    have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
    exact congrArg Fin.val this

/-- Directed distances in the isomorphic stage quiver. -/
theorem dist_eq (C : IsoBdyCorr s s') (hs : Good s) (hs' : Good s') (X : XDPKind)
    (a b : StageVtx s) :
    X.dist (C.toDartCorr.vtxEquiv hs hs' a) (C.toDartCorr.vtxEquiv hs hs' b) = X.dist a b :=
  dist_iso X (C.toDartCorr.vtxEquiv hs hs') (fun x y => ⟨C.homEquiv hs hs' x y⟩) a b

end IsoBdyCorr

end BipolarUniversality.Section7

end
