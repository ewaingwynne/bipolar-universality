module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflIsoCorr
public import BipolarUniversality.Internal.Section7.HatRevReflKIso
public import BipolarUniversality.Frozen.Defs.IsRightBdyVtx
public import BipolarUniversality.Frozen.Defs.IsLRHeadVtx
public import BipolarBusemann.Internal.CutGlue.IsoBasic
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.IsSinkV

/-!
# Section 7: the stage quiver of a state versus the quiver of a represented map

If `K : KIso s M` for a good state `s` and a map `M` without missing edges, vertex ids of `s` correspond to
vertices of `M` (`cor73Vtx`), arrows of the stage quiver to arrows of the map quiver, and so
`XDPKind.dist` is preserved (`cor73Vtx_dist`).  Vertices with no incoming (outgoing) edge correspond to sources
(sinks), `LR` heads to right boundary vertices, and `KIso` is transported along `DIso` (`kiso_of_diso`).
This is the translation between hat-stage statements and class-level statements (`geodLen?`, `Rep`) of Cor 7.3.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState Quiver

section Iso

variable {N : ℕ} {s : KState} {M : DirectedMapWithMissing (Fin N)}

/-- `KIso` is transported along an isomorphism of maps. -/
noncomputable def kiso_of_diso (hs : Good s) {N' : ℕ} {M' : DirectedMapWithMissing (Fin N')}
    (K : KIso s M) (D : DIso M M') : KIso s M' where
  e := D.e.symm.trans K.e
  edgeInv := fun d => by
    have h1 : D.e.symm (M'.toCombinatorialMap.edgeInv d) =
        M.toCombinatorialMap.edgeInv (D.e.symm d) := by
      apply D.e.injective
      rw [D.edgeInv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    show (K.e (D.e.symm (M'.toCombinatorialMap.edgeInv d))).1 = (K.e (D.e.symm d)).1 ^^^ 1
    rw [h1]; exact K.edgeInv _
  phi := fun d => by
    have h1 : D.e.symm (M'.toCombinatorialMap.faceSucc d) =
        M.toCombinatorialMap.faceSucc (D.e.symm d) := by
      apply D.e.injective
      rw [CutGlue.e_faceSucc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    show s.phi? (K.e (D.e.symm d)).1 = some (K.e (D.e.symm (M'.toCombinatorialMap.faceSucc d))).1
    rw [h1]; exact K.phi _
  missing := fun d => by
    have := D.missing (D.e.symm d)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm.trans (K.missing _)
  tail := fun d => by
    have := D.tail (D.e.symm d)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm.trans (K.tail _)
  outer := by
    have h1 : M.IsOuter (D.e.symm M'.outer) := by
      have := D.outer (D.e.symm M'.outer)
      rw [Equiv.apply_symm_apply] at this
      exact this.mpr (by exact Equiv.Perm.SameCycle.refl _ _)
    exact (Thm25.kisoEh_outer K hs _).mp h1

variable (hs : Good s) (hM : ∀ d, ¬ M.missing d) (K : KIso s M)

include hs hM in
theorem cor73_vtx_eq_iff (a b : Fin N) :
    dartTailVertex M a = dartTailVertex M b ↔
      s.vt (Thm25.kisoEh K a).1 = s.vt (Thm25.kisoEh K b).1 := by
  rw [kiso_vt_eq_iff K hs, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- The vertex of `M` carrying the vertex id `v` of `s`. -/
noncomputable def cor73VtxFun (v : StageVtx s) : MapVertex M :=
  dartTailVertex M ((Thm25.kisoEh K).symm (Classical.choose (DartCorr.exists_dart hs v)))

include hs hM in
theorem cor73VtxFun_eq (v : StageVtx s) (d : Fin N) (hd : s.vt (Thm25.kisoEh K d).1 = v.1) :
    cor73VtxFun hs K v = dartTailVertex M d := by
  unfold cor73VtxFun
  rw [cor73_vtx_eq_iff hs hM K]
  rw [Equiv.apply_symm_apply, hd]
  exact Classical.choose_spec (DartCorr.exists_dart hs v)

include hs hM in
theorem cor73VtxFun_bijective : Function.Bijective (cor73VtxFun (M := M) hs K) := by
  constructor
  · intro v w h
    obtain ⟨x, hx⟩ := DartCorr.exists_dart hs v
    obtain ⟨y, hy⟩ := DartCorr.exists_dart hs w
    have h1 := cor73VtxFun_eq hs hM K v ((Thm25.kisoEh K).symm x) (by rw [Equiv.apply_symm_apply]; exact hx)
    have h2 := cor73VtxFun_eq hs hM K w ((Thm25.kisoEh K).symm y) (by rw [Equiv.apply_symm_apply]; exact hy)
    rw [h1, h2] at h
    have := (cor73_vtx_eq_iff hs hM K _ _).mp h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact Subtype.ext (hx.symm.trans (this.trans hy))
  · intro u
    induction u using Quotient.inductionOn with
    | _ d =>
      refine ⟨⟨s.vt (Thm25.kisoEh K d).1, DartCorr.vt_lt hs _⟩, ?_⟩
      exact cor73VtxFun_eq hs hM K _ d rfl

/-- The vertex bijection `StageVtx s ≃ MapVertex M`. -/
noncomputable def cor73Vtx : StageVtx s ≃ MapVertex M :=
  Equiv.ofBijective _ (cor73VtxFun_bijective hs hM K)

include hs hM in
theorem cor73Vtx_apply (v : StageVtx s) (d : Fin N) (hd : s.vt (Thm25.kisoEh K d).1 = v.1) :
    cor73Vtx hs hM K v = dartTailVertex M d := cor73VtxFun_eq hs hM K v d hd

/-- The map dart carrying the edge `e` (forward). -/
noncomputable def cor73Dart (e : ℕ) (he : e < s.E.length) : Fin N :=
  (Thm25.kisoEh K).symm ⟨2 * e, by omega⟩

include hs hM in
theorem cor73Dart_val (e : ℕ) (he : e < s.E.length) :
    (Thm25.kisoEh K (cor73Dart K e he)).1 = 2 * e := by
  unfold cor73Dart; rw [Equiv.apply_symm_apply]

include hs hM in
theorem cor73Dart_tail (e : ℕ) (he : e < s.E.length) : M.tail (cor73Dart K e he) := by
  rw [kiso_tail_iff K hM, cor73Dart_val hs hM K]; omega

include hs hM in
theorem cor73Dart_tailVertex (e : ℕ) (he : e < s.E.length) :
    dartTailVertex M (cor73Dart K e he) =
      cor73Vtx hs hM K ⟨(s.edge e).tail, (hs.inv.wf.edge_lt he).1⟩ := by
  symm
  apply cor73Vtx_apply hs hM K
  rw [cor73Dart_val hs hM K, vt_fwd]

include hs hM in
theorem cor73Dart_headVertex (e : ℕ) (he : e < s.E.length) :
    dartHeadVertex M (cor73Dart K e he) =
      cor73Vtx hs hM K ⟨(s.edge e).head, (hs.inv.wf.edge_lt he).2⟩ := by
  symm
  apply cor73Vtx_apply hs hM K (d := M.toCombinatorialMap.edgeInv (cor73Dart K e he))
  rw [Thm25.kisoEh_alpha, alphaPerm_val, cor73Dart_val hs hM K, xor1_even, vt_bwd]

include hs hM in
theorem cor73_vt_of_eq (x : StageVtx s) (d : Fin N) (h : dartTailVertex M d = cor73Vtx hs hM K x) :
    s.vt (Thm25.kisoEh K d).1 = x.1 := by
  have h2 : cor73Vtx hs hM K ⟨s.vt (Thm25.kisoEh K d).1, DartCorr.vt_lt hs _⟩ = dartTailVertex M d :=
    cor73Vtx_apply hs hM K _ d rfl
  have := (cor73Vtx hs hM K).injective (h2.trans h)
  exact congrArg Subtype.val this

include hs hM in
theorem cor73_edge_of_dart (d : Fin N) (hd : M.tail d) :
    (Thm25.kisoEh K d).1 = 2 * ((Thm25.kisoEh K d).1 / 2) := by
  have := (kiso_tail_iff K hM d).mp hd
  omega

/-- Arrows of the stage quiver correspond to arrows of the map quiver. -/
noncomputable def cor73Hom (x y : StageVtx s) :
    (x ⟶ y) ≃ (cor73Vtx hs hM K x ⟶ cor73Vtx hs hM K y) where
  toFun f :=
    ⟨⟨cor73Dart K f.1 f.2.1, hM _, cor73Dart_tail hs hM K _ f.2.1⟩, by
      refine ⟨?_, ?_⟩
      · rw [show dartTailVertex M (cor73Dart K f.1 f.2.1) = _ from cor73Dart_tailVertex hs hM K _ f.2.1]
        congr 1; exact Subtype.ext f.2.2.2.1
      · rw [cor73Dart_headVertex hs hM K _ f.2.1]
        congr 1; exact Subtype.ext f.2.2.2.2⟩
  invFun g :=
    ⟨(Thm25.kisoEh K g.1.1).1 / 2, by have := (Thm25.kisoEh K g.1.1).2; omega,
      kiso_present K hM _ (by have := (Thm25.kisoEh K g.1.1).2; omega),
      by
        have h1 := cor73_vt_of_eq hs hM K x g.1.1 g.2.1
        obtain ⟨e, he⟩ : ∃ e, (Thm25.kisoEh K g.1.1).1 = 2 * e :=
          ⟨_, cor73_edge_of_dart hs hM K g.1.1 g.1.2.2⟩
        rw [he, vt_fwd] at h1
        rw [he, show 2 * e / 2 = e by omega]; exact h1,
      by
        have h1 := cor73_vt_of_eq hs hM K y (M.toCombinatorialMap.edgeInv g.1.1) g.2.2
        obtain ⟨e, he⟩ : ∃ e, (Thm25.kisoEh K g.1.1).1 = 2 * e :=
          ⟨_, cor73_edge_of_dart hs hM K g.1.1 g.1.2.2⟩
        rw [Thm25.kisoEh_alpha, alphaPerm_val, he, xor1_even, vt_bwd] at h1
        rw [he, show 2 * e / 2 = e by omega]; exact h1⟩
  left_inv f := by
    apply Subtype.ext
    show (Thm25.kisoEh K (cor73Dart K f.1 f.2.1)).1 / 2 = f.1
    rw [cor73Dart_val hs hM K]; omega
  right_inv g := by
    apply Subtype.ext; apply Subtype.ext
    have h2 := (kiso_tail_iff K hM g.1.1).mp g.1.2.2
    have hlt : (Thm25.kisoEh K g.1.1).1 / 2 < s.E.length := by
      have := (Thm25.kisoEh K g.1.1).2; omega
    show cor73Dart K ((Thm25.kisoEh K g.1.1).1 / 2) hlt = g.1.1
    apply (Thm25.kisoEh K).injective
    apply Fin.ext
    rw [cor73Dart_val hs hM K]; omega

include hs hM in
theorem cor73Vtx_dist (X : XDPKind) (a b : StageVtx s) :
    X.dist (cor73Vtx hs hM K a) (cor73Vtx hs hM K b) = X.dist a b :=
  dist_iso X (cor73Vtx hs hM K) (fun x y => ⟨cor73Hom hs hM K x y⟩) a b

include hs hM in
theorem cor73_isSourceV (x : StageVtx s) (h : ∀ e < s.E.length, (s.edge e).head ≠ x.1) :
    IsSourceV M (cor73Vtx hs hM K x) := by
  rintro ⟨u, d, hm, ht, hu, hv⟩
  obtain ⟨u', rfl⟩ := (cor73Vtx hs hM K).surjective u
  let f : cor73Vtx hs hM K u' ⟶ cor73Vtx hs hM K x := ⟨⟨d, hm, ht⟩, hu, hv⟩
  have g := (cor73Hom hs hM K u' x).symm f
  exact h g.1 g.2.1 g.2.2.2.2

include hs hM in
theorem cor73_isSinkV (x : StageVtx s) (h : ∀ e < s.E.length, (s.edge e).tail ≠ x.1) :
    IsSinkV M (cor73Vtx hs hM K x) := by
  rintro ⟨u, d, hm, ht, hu, hv⟩
  obtain ⟨u', rfl⟩ := (cor73Vtx hs hM K).surjective u
  let f : cor73Vtx hs hM K x ⟶ cor73Vtx hs hM K u' := ⟨⟨d, hm, ht⟩, hu, hv⟩
  have g := (cor73Hom hs hM K x u').symm f
  exact h g.1 g.2.1 g.2.2.2.1

include hs hM in
theorem cor73_isRightBdyVtx (y : StageVtx s) (hy : IsLRHeadVtx s y.1) :
    IsRightBdyVtx M (cor73Vtx hs hM K y) := by
  obtain ⟨e, he, hhe⟩ := hy
  have hlt : e < s.E.length := hs.inv.wf.lr_lt e he
  refine ⟨(Thm25.kisoEh K).symm ⟨2 * e + 1, by omega⟩, ?_, hM _, ?_, Or.inl ?_⟩
  · rw [Thm25.kisoEh_outer K hs, Equiv.apply_symm_apply]
    simp only [KState.outerCycle, List.mem_append, List.mem_map, List.mem_reverse]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  · rw [kiso_tail_iff K hM, Equiv.apply_symm_apply]; simp
  · symm
    apply cor73Vtx_apply hs hM K
    rw [Equiv.apply_symm_apply, vt_bwd]; exact hhe

end Iso

end BipolarUniversality.Section7
