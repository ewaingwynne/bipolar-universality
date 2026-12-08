module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.KMapPlanar
public import BipolarBusemann.Internal.KMSW.Walk
public import BipolarUniversality.Frozen.Defs.StageVtx
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Internal.Section7.ReversalDist

/-!
# Section 7: abstract dart correspondences between two KMSW states (Lemma 7.8, Step 2)

A `DartCorr s s'` is a bijection of the darts of two states commuting with the edge involution and respecting
the partition of darts by start vertex id.  For good states it induces a bijection `vtxEquiv` of the vertex
sets with `vtxEquiv (vt x) = vt (δ x)`.  `RevDartCorr` additionally exchanges forward and backward darts; it
yields an edge bijection `edgeEquiv` with `tail' (Θ e) = ψ (head e)` and `head' (Θ e) = ψ (tail e)`, hence
`Hom x y ≃ Hom (ψ y) (ψ x)`, and so `dist (ψ y) (ψ x) = dist x y` (`RevDartCorr.dist_eq`).
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

/-- A dart bijection commuting with the edge involution and with the partition by start vertex. -/
structure DartCorr (s s' : KState) where
  /-- The dart bijection. -/
  δ : Fin (2 * s.E.length) ≃ Fin (2 * s'.E.length)
  alpha : ∀ x, δ (alphaPerm s.E.length x) = alphaPerm s'.E.length (δ x)
  vt : ∀ x y, s.vt x.1 = s.vt y.1 ↔ s'.vt (δ x).1 = s'.vt (δ y).1

namespace DartCorr

variable {s s' : KState}

theorem vt_lt (hs : Good s) (x : Fin (2 * s.E.length)) : s.vt x.1 < s.nv := by
  have hx : x.1 / 2 < s.E.length := by omega
  have := hs.inv.wf.edge_lt hx
  unfold KState.vt
  split_ifs
  · exact this.1
  · exact this.2

theorem exists_dart (hs : Good s) (v : StageVtx s) : ∃ x : Fin (2 * s.E.length), s.vt x.1 = v.1 := by
  obtain ⟨e, he, hev⟩ := hs.geo.surj v.1 v.2
  rcases hev with hev | hev
  · exact ⟨⟨2 * e, by omega⟩, by simp [vt_fwd, hev]⟩
  · exact ⟨⟨2 * e + 1, by omega⟩, by simp [vt_bwd, hev]⟩

/-- The induced map of vertex ids. -/
noncomputable def vtxFun (C : DartCorr s s') (hs : Good s) (hs' : Good s') : StageVtx s → StageVtx s' :=
  fun v => ⟨s'.vt (C.δ (Classical.choose (exists_dart hs v))).1, vt_lt hs' _⟩

theorem vtxFun_apply (C : DartCorr s s') (hs : Good s) (hs' : Good s') (x : Fin (2 * s.E.length)) :
    (C.vtxFun hs hs' ⟨s.vt x.1, vt_lt hs x⟩).1 = s'.vt (C.δ x).1 := by
  unfold vtxFun
  have h := Classical.choose_spec (exists_dart hs ⟨s.vt x.1, vt_lt hs x⟩)
  exact (C.vt _ _).mp h

theorem vtxFun_bijective (C : DartCorr s s') (hs : Good s) (hs' : Good s') :
    Function.Bijective (C.vtxFun hs hs') := by
  constructor
  · intro v w h
    obtain ⟨x, hx⟩ := exists_dart hs v
    obtain ⟨y, hy⟩ := exists_dart hs w
    have h1 : v = ⟨s.vt x.1, vt_lt hs x⟩ := Subtype.ext hx.symm
    have h2 : w = ⟨s.vt y.1, vt_lt hs y⟩ := Subtype.ext hy.symm
    have := congrArg Subtype.val h
    rw [h1, h2, vtxFun_apply, vtxFun_apply] at this
    rw [h1, h2]
    exact Subtype.ext ((C.vt x y).mpr this)
  · intro w
    obtain ⟨y, hy⟩ := exists_dart hs' w
    refine ⟨⟨s.vt (C.δ.symm y).1, vt_lt hs _⟩, Subtype.ext ?_⟩
    rw [vtxFun_apply]
    simp [hy]

/-- The vertex bijection induced by a dart correspondence. -/
noncomputable def vtxEquiv (C : DartCorr s s') (hs : Good s) (hs' : Good s') : StageVtx s ≃ StageVtx s' :=
  Equiv.ofBijective _ (C.vtxFun_bijective hs hs')

theorem vtxEquiv_apply (C : DartCorr s s') (hs : Good s) (hs' : Good s') (x : Fin (2 * s.E.length)) :
    (C.vtxEquiv hs hs' ⟨s.vt x.1, vt_lt hs x⟩).1 = s'.vt (C.δ x).1 :=
  C.vtxFun_apply hs hs' x

theorem vtxEquiv_congr (C : DartCorr s s') (hs : Good s) (hs' : Good s') {a b : ℕ} (pa : a < s.nv)
    (pb : b < s.nv) (h : a = b) :
    (C.vtxEquiv hs hs' ⟨a, pa⟩).1 = (C.vtxEquiv hs hs' ⟨b, pb⟩).1 := by
  subst h; rfl

end DartCorr

/-- A dart correspondence exchanging forward and backward darts; all edges are present. -/
structure RevDartCorr (s s' : KState) extends DartCorr s s' where
  par : ∀ x, x.1 % 2 = 0 ↔ (δ x).1 % 2 = 1
  present : ∀ e < s.E.length, (s.edge e).missing = false
  present' : ∀ e < s'.E.length, (s'.edge e).missing = false

namespace RevDartCorr

variable {s s' : KState}

theorem xor1_mod (x : ℕ) : (x ^^^ 1) % 2 = (x + 1) % 2 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [xor1_even]
  · rw [xor1_odd]; omega

theorem par' (C : RevDartCorr s s') (x : Fin (2 * s.E.length)) :
    x.1 % 2 = 1 ↔ (C.δ x).1 % 2 = 0 := by
  have := C.par x
  omega

/-- The forward dart of an edge. -/
def fwd {n : ℕ} (e : Fin n) : Fin (2 * n) := ⟨2 * e.1, by omega⟩

theorem fwd_injective {n : ℕ} : Function.Injective (fwd : Fin n → Fin (2 * n)) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [fwd] at this
  exact Fin.ext (by omega)

theorem alpha_alpha {n : ℕ} (x : Fin (2 * n)) : alphaPerm n (alphaPerm n x) = x := by
  have := congrArg (fun f => f x) (alphaPerm_mul_self n)
  simpa using this

theorem alpha_fwd {n : ℕ} (e : Fin n) : (alphaPerm n (fwd e)).1 = 2 * e.1 + 1 := by
  simp [alphaPerm_val, fwd]

/-- The edge corresponding to `e`: the one whose forward dart is `δ (opp (fwd e))`. -/
def edgeFun (C : RevDartCorr s s') (e : Fin s.E.length) : Fin s'.E.length :=
  ⟨(C.δ (alphaPerm s.E.length (fwd e))).1 / 2, by
    have := (C.δ (alphaPerm s.E.length (fwd e))).2
    omega⟩

theorem edgeFun_fwd (C : RevDartCorr s s') (e : Fin s.E.length) :
    fwd (C.edgeFun e) = C.δ (alphaPerm s.E.length (fwd e)) := by
  apply Fin.ext
  have h1 : (alphaPerm s.E.length (fwd e)).1 % 2 = 1 := by rw [alpha_fwd]; omega
  have h2 : (C.δ (alphaPerm s.E.length (fwd e))).1 % 2 = 0 := (C.par' _).mp h1
  show 2 * ((C.δ (alphaPerm s.E.length (fwd e))).1 / 2) = (C.δ (alphaPerm s.E.length (fwd e))).1
  omega

theorem edgeFun_bijective (C : RevDartCorr s s') : Function.Bijective C.edgeFun := by
  constructor
  · intro e1 e2 h
    have h1 := C.edgeFun_fwd e1
    have h2 := C.edgeFun_fwd e2
    rw [h, h2] at h1
    have h3 := C.δ.injective h1
    have h4 := congrArg Fin.val h3
    simp only [alphaPerm_val, fwd, xor1_even] at h4
    apply Fin.ext
    omega
  · intro e'
    let y : Fin (2 * s.E.length) := alphaPerm s.E.length (C.δ.symm (fwd e'))
    have hodd : (C.δ.symm (fwd e')).1 % 2 = 1 := by
      rw [C.par' (C.δ.symm (fwd e'))]
      simp [fwd]
    have hy : y.1 % 2 = 0 := by
      simp only [y, alphaPerm_val, xor1_mod]; omega
    refine ⟨⟨y.1 / 2, by have := y.2; omega⟩, ?_⟩
    have hfy : fwd (⟨y.1 / 2, by have := y.2; omega⟩ : Fin s.E.length) = y := by
      apply Fin.ext; simp only [fwd]; omega
    apply fwd_injective
    rw [C.edgeFun_fwd, hfy]
    simp only [y]
    rw [alpha_alpha, Equiv.apply_symm_apply]

/-- The edge bijection. -/
noncomputable def edgeEquiv (C : RevDartCorr s s') : Fin s.E.length ≃ Fin s'.E.length :=
  Equiv.ofBijective _ C.edgeFun_bijective

theorem edgeEquiv_apply (C : RevDartCorr s s') (e : Fin s.E.length) : C.edgeEquiv e = C.edgeFun e :=
  rfl

theorem edge_tail (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    (s'.edge (C.edgeFun e).1).tail =
      (C.vtxEquiv hs hs' ⟨(s.edge e.1).head, (hs.inv.wf.edge_lt e.2).2⟩).1 := by
  have h1 : (s'.edge (C.edgeFun e).1).tail = s'.vt (fwd (C.edgeFun e)).1 := by
    simp [fwd, vt_fwd]
  have h2 : (s.edge e.1).head = s.vt (alphaPerm s.E.length (fwd e)).1 := by
    rw [alpha_fwd, vt_bwd]
  rw [h1, C.edgeFun_fwd]
  have := C.vtxEquiv_apply hs hs' (alphaPerm s.E.length (fwd e))
  rw [← this]
  congr 2
  exact Subtype.ext h2.symm

theorem edge_head (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length) :
    (s'.edge (C.edgeFun e).1).head =
      (C.vtxEquiv hs hs' ⟨(s.edge e.1).tail, (hs.inv.wf.edge_lt e.2).1⟩).1 := by
  have h1 : (s'.edge (C.edgeFun e).1).head =
      s'.vt (alphaPerm s'.E.length (fwd (C.edgeFun e))).1 := by
    rw [alpha_fwd, vt_bwd]
  have h2 : (s.edge e.1).tail = s.vt (fwd e).1 := by simp [fwd, vt_fwd]
  rw [h1, C.edgeFun_fwd, ← C.alpha, alpha_alpha, ← C.vtxEquiv_apply hs hs' (fwd e)]
  congr 2
  exact Subtype.ext h2.symm

theorem head_eq (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length)
    (y : StageVtx s) (h : (s'.edge (C.edgeFun e).1).tail = (C.vtxEquiv hs hs' y).1) :
    (s.edge e.1).head = y.1 := by
  rw [edge_tail C hs hs'] at h
  have := (C.vtxEquiv hs hs').injective (Subtype.ext h)
  exact congrArg Subtype.val this

theorem tail_eq (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (e : Fin s.E.length)
    (x : StageVtx s) (h : (s'.edge (C.edgeFun e).1).head = (C.vtxEquiv hs hs' x).1) :
    (s.edge e.1).tail = x.1 := by
  rw [edge_head C hs hs'] at h
  have := (C.vtxEquiv hs hs').injective (Subtype.ext h)
  exact congrArg Subtype.val this

/-- All edges are present, so arrows `x ⟶ y` of the stage quiver correspond to arrows `ψ y ⟶ ψ x`. -/
noncomputable def homEquiv (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (x y : StageVtx s) :
    (x ⟶ y) ≃ (C.vtxEquiv hs hs' y ⟶ C.vtxEquiv hs hs' x) where
  toFun f := ⟨(C.edgeFun ⟨f.1, f.2.1⟩).1, (C.edgeFun ⟨f.1, f.2.1⟩).2,
    C.present' _ (C.edgeFun _).2, by
      rw [edge_tail C hs hs']
      congr 2
      exact Subtype.ext f.2.2.2.2, by
      rw [edge_head C hs hs']
      congr 2
      exact Subtype.ext f.2.2.2.1⟩
  invFun g :=
    ⟨(C.edgeEquiv.symm ⟨g.1, g.2.1⟩).1, (C.edgeEquiv.symm _).2, C.present _ (C.edgeEquiv.symm _).2,
      C.tail_eq hs hs' _ x (by
        have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
        rw [edgeEquiv_apply] at this
        rw [this]; exact g.2.2.2.2),
      C.head_eq hs hs' _ y (by
        have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
        rw [edgeEquiv_apply] at this
        rw [this]; exact g.2.2.2.1)⟩
  left_inv f := by
    apply Subtype.ext
    have := C.edgeEquiv.symm_apply_apply ⟨f.1, f.2.1⟩
    exact congrArg Fin.val this
  right_inv g := by
    apply Subtype.ext
    have := C.edgeEquiv.apply_symm_apply ⟨g.1, g.2.1⟩
    exact congrArg Fin.val this

/-- Directed distances in the reversed stage quiver. -/
theorem dist_eq (C : RevDartCorr s s') (hs : Good s) (hs' : Good s') (X : XDPKind)
    (a b : StageVtx s) :
    X.dist (C.vtxEquiv hs hs' b) (C.vtxEquiv hs hs' a) = X.dist a b :=
  Reversal.dist_rev X (C.vtxEquiv hs hs') (fun x y => ⟨C.homEquiv hs hs' x y⟩) a b

end RevDartCorr

end BipolarUniversality.Section7

end
