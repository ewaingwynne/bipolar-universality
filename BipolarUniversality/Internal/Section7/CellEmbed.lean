module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.StageVtx
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.HalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverHalfPlane
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge
public import BipolarBusemann.Internal.Quadrant.Persist
public import BipolarBusemann.Internal.Quadrant.Forward
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Internal.LocalLimit.ExhaustRun
public import BipolarBusemann.Internal.Infinite.GlueMono
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge

/-!
# Sub-map embeddings of the cell `M_{0,n}` (packet S7-Z1)

The cell `M_{0,n}` is the quiver `StageVtx (stageN ζ n)` (`stage ξ 0 n = stageN (shiftSeq ξ 0) n`
by definition).  Vertex ids and edge ids are persistent along the KMSW procedure, so the identity on
ids is a quiver homomorphism into later cells, into the half-plane map `HalfPlane ζ` and (for
`ζ = shiftSeq ξ 0`) into the plane quivers.

API.

* `distLdp_le_of_prefunctor`, `distSdp_ge_of_prefunctor`: for any quiver homomorphism `F`,
  `LDP a b ≤ LDP (F a) (F b)` and `SDP (F a) (F b) ≤ SDP a b` (in `XDPKind.dist`).
* `stageEmb ζ h : StageVtx (stageN ζ n) ⥤q StageVtx (stageN ζ n')` (`h : n ≤ n'`), `stageEmb_obj_val`
  (`v ↦ v` on ids), `stageEmb_obj_injective`, `stageEmb_map_injective`,
  `stageEmb_ldp_le`, `stageEmb_sdp_ge`.
* `halfEmb ζ n : StageVtx (stageN ζ n) ⥤q HalfPlane ζ` (identity on ids), injective on vertices and
  arrows, with `halfEmb_ldp_le`, `halfEmb_sdp_ge`.
* `planeEmb ξ n : StageVtx (stage ξ 0 n) ⥤q PlaneSubV ξ {t | 0 ≤ t}` (the cell inside `M_{0,∞}`),
  `planeInclEmb ξ n` into the full plane quiver `Vtx ξ`; injective on vertices that carry an arrow
  (`planeEmb_injOn_live`), with `planeEmb_ldp_le`, `planeEmb_sdp_ge`, `planeInclEmb_ldp_le`, `planeInclEmb_sdp_ge`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann

/-! ### Monotonicity of `XDPKind.dist` along quiver homomorphisms -/

section Dist

variable {V W : Type*} [Quiver V] [Quiver W]

theorem mapPath_length (F : V ⥤q W) {a b : V} (p : Path a b) : (F.mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Prefunctor.mapPath_cons, Quiver.Path.length_cons, ih]

/-- Longest directed path is monotone along a quiver homomorphism. -/
theorem distLdp_le_of_prefunctor (F : V ⥤q W) (a b : V) :
    XDPKind.dist XDPKind.ldp a b ≤ XDPKind.dist XDPKind.ldp (F.obj a) (F.obj b) := by
  simp only [XDPKind.dist, DirectedDistances.ldp]
  refine iSup_le fun p => ?_
  exact le_iSup_of_le (F.mapPath p) (by rw [mapPath_length])

/-- Shortest directed path can only decrease along a quiver homomorphism. -/
theorem distSdp_ge_of_prefunctor (F : V ⥤q W) (a b : V) :
    XDPKind.dist XDPKind.sdp (F.obj a) (F.obj b) ≤ XDPKind.dist XDPKind.sdp a b := by
  simp only [XDPKind.dist, DirectedDistances.sdp]
  refine WithBot.coe_le_coe.mpr (le_iInf fun p => ?_)
  exact iInf_le_of_le (F.mapPath p) (by rw [mapPath_length])

end Dist

/-! ### The cell inside a later cell -/

section Stage

variable (ζ : ℕ → Step) {n n' : ℕ}

/-- The identity-on-ids homomorphism from `M_{0,n}` into `M_{0,n'}`, `n ≤ n'`. -/
def stageEmb (h : n ≤ n') : StageVtx (stageN ζ n) ⥤q StageVtx (stageN ζ n') where
  obj v := ⟨v.1, lt_of_lt_of_le v.2 (Internal.LocalLimit.Exhaust.stageN_nv_mono ζ h)⟩
  map {x y} e :=
    ⟨e.1, by
      obtain ⟨he, htail, hhead, -⟩ := Internal.Quadrant.stageN_edge_old ζ h e.2.1
      exact he,
     by
      obtain ⟨he, -, -, hp⟩ := Internal.Quadrant.stageN_edge_old ζ h e.2.1
      exact hp e.2.2.1,
     by
      obtain ⟨he, htail, -, -⟩ := Internal.Quadrant.stageN_edge_old ζ h e.2.1
      exact htail.trans e.2.2.2.1,
     by
      obtain ⟨he, -, hhead, -⟩ := Internal.Quadrant.stageN_edge_old ζ h e.2.1
      exact hhead.trans e.2.2.2.2⟩

@[simp] theorem stageEmb_obj_val (h : n ≤ n') (v : StageVtx (stageN ζ n)) :
    ((stageEmb ζ h).obj v).1 = v.1 := rfl

@[simp] theorem stageEmb_map_val (h : n ≤ n') {x y : StageVtx (stageN ζ n)} (e : x ⟶ y) :
    ((stageEmb ζ h).map e).1 = e.1 := rfl

theorem stageEmb_obj_injective (h : n ≤ n') : Function.Injective (stageEmb ζ h).obj :=
  fun x y hxy => Subtype.ext (show x.1 = y.1 from
    congrArg (fun z : StageVtx (stageN ζ n') => z.1) hxy)

theorem stageEmb_map_injective (h : n ≤ n') {x y : StageVtx (stageN ζ n)} :
    Function.Injective (fun e : x ⟶ y => (stageEmb ζ h).map e) :=
  fun e e' hxy => Subtype.ext (show e.1 = e'.1 from
    congrArg (fun z : (stageEmb ζ h).obj x ⟶ (stageEmb ζ h).obj y => z.1) hxy)

theorem stageEmb_ldp_le (h : n ≤ n') (a b : StageVtx (stageN ζ n)) :
    XDPKind.dist XDPKind.ldp a b ≤
      XDPKind.dist XDPKind.ldp ((stageEmb ζ h).obj a) ((stageEmb ζ h).obj b) :=
  distLdp_le_of_prefunctor _ a b

theorem stageEmb_sdp_ge (h : n ≤ n') (a b : StageVtx (stageN ζ n)) :
    XDPKind.dist XDPKind.sdp ((stageEmb ζ h).obj a) ((stageEmb ζ h).obj b) ≤
      XDPKind.dist XDPKind.sdp a b :=
  distSdp_ge_of_prefunctor _ a b

end Stage

/-! ### The cell inside the half-plane map -/

section Half

variable (ζ : ℕ → Step) (n : ℕ)

/-- The identity-on-ids homomorphism from `M_{0,n}` into the half-plane map `M_{0,∞}` built from `ζ`. -/
def halfEmb : StageVtx (stageN ζ n) ⥤q HalfPlane ζ where
  obj v := (v.1 : ℕ)
  map {x y} e := ⟨e.1, by
      obtain ⟨i, -, hi⟩ := KState.present_is_lam ζ n e.1 e.2.1 e.2.2.1
      exact ⟨i, hi⟩,
    by
      rw [Internal.Quadrant.edgeEnd_eq ζ e.2.1 false]
      simp only [Bool.false_eq_true, ite_false, e.2.2.2.1]
      rfl,
    by
      rw [Internal.Quadrant.edgeEnd_eq ζ e.2.1 true]
      simp only [ite_true, e.2.2.2.2]
      rfl⟩

@[simp] theorem halfEmb_obj (v : StageVtx (stageN ζ n)) : (halfEmb ζ n).obj v = (v.1 : ℕ) := rfl

@[simp] theorem halfEmb_map_val {x y : StageVtx (stageN ζ n)} (e : x ⟶ y) :
    ((halfEmb ζ n).map e).1 = e.1 := rfl

theorem halfEmb_obj_injective : Function.Injective (halfEmb ζ n).obj :=
  fun x y hxy => Subtype.ext (show x.1 = y.1 from hxy)

theorem halfEmb_map_injective {x y : StageVtx (stageN ζ n)} :
    Function.Injective (fun e : x ⟶ y => (halfEmb ζ n).map e) :=
  fun e e' hxy => Subtype.ext (show e.1 = e'.1 from
    congrArg (fun z : (halfEmb ζ n).obj x ⟶ (halfEmb ζ n).obj y => z.1) hxy)

theorem halfEmb_ldp_le (a b : StageVtx (stageN ζ n)) :
    XDPKind.dist XDPKind.ldp a b ≤
      XDPKind.dist XDPKind.ldp ((halfEmb ζ n).obj a) ((halfEmb ζ n).obj b) :=
  distLdp_le_of_prefunctor _ a b

theorem halfEmb_sdp_ge (a b : StageVtx (stageN ζ n)) :
    XDPKind.dist XDPKind.sdp ((halfEmb ζ n).obj a) ((halfEmb ζ n).obj b) ≤
      XDPKind.dist XDPKind.sdp a b :=
  distSdp_ge_of_prefunctor _ a b

/-- The embeddings are compatible: `M_{0,n} ⊂ M_{0,n'} ⊂ M_{0,∞}` is `M_{0,n} ⊂ M_{0,∞}` on ids. -/
theorem halfEmb_stageEmb_obj {n' : ℕ} (h : n ≤ n') (v : StageVtx (stageN ζ n)) :
    (halfEmb ζ n').obj ((stageEmb ζ h).obj v) = (halfEmb ζ n).obj v := rfl

/-- A vertex with a present incident edge is an endpoint of some `λ_k` (a used id). -/
theorem isUsedId_of_live {s : ℕ} {v : ℕ} (hv : HasOutEdge (stageN ζ s) v ∨ HasInEdge (stageN ζ s) v) :
    IsUsedId ζ v := by
  rcases hv with ⟨e, he, hm, ht⟩ | ⟨e, he, hm, ht⟩
  · obtain ⟨i, hi, rfl⟩ := KState.present_is_lam ζ s e he hm
    exact ⟨i, false, by rw [endId_eq_edge_ends ζ hi false]; simpa using ht⟩
  · obtain ⟨i, hi, rfl⟩ := KState.present_is_lam ζ s e he hm
    exact ⟨i, true, by rw [endId_eq_edge_ends ζ hi true]; simpa using ht⟩

end Half

/-! ### The cell inside the plane maps -/

section Plane

variable (ξ : ℤ → Step) (n : ℕ)

/-- The cell `M_{0,n}` inside `M_{0,∞}` (the plane quiver restricted to the times `≥ 0`). -/
def planeEmb : StageVtx (stage ξ 0 n) ⥤q PlaneSubV ξ {t : ℤ | 0 ≤ t} where
  obj v := planeVtxOf ξ 0 (v.1 : HalfPlane (shiftSeq ξ 0))
  map e := halfArrowFwd ξ 0 ((halfEmb (shiftSeq ξ 0) n).map e)

/-- The inclusion of the time-restricted plane quiver into the full plane quiver `Vtx ξ`. -/
def planeSubIncl (E : Set ℤ) : PlaneSubV ξ E ⥤q Vtx ξ where
  obj v := v
  map j := ⟨j.1, j.2.2⟩

/-- The cell `M_{0,n}` inside the whole-plane map `M_{-∞,∞}`. -/
def planeInclEmb : StageVtx (stage ξ 0 n) ⥤q Vtx ξ :=
  (planeEmb ξ n).comp (planeSubIncl ξ {t : ℤ | 0 ≤ t})

theorem planeEmb_obj (v : StageVtx (stage ξ 0 n)) :
    (planeEmb ξ n).obj v = planeVtxOf ξ 0 (v.1 : HalfPlane (shiftSeq ξ 0)) := rfl

theorem planeEmb_map_time {x y : StageVtx (stage ξ 0 n)} (e : x ⟶ y) :
    ((planeEmb ξ n).map e).1 = 0 + (((arrow_data ((halfEmb (shiftSeq ξ 0) n).map e)).choose : ℕ) : ℤ) :=
  rfl

/-- Vertices carrying a present edge are mapped injectively into the plane. -/
theorem planeEmb_injOn_live :
    Set.InjOn (planeEmb ξ n).obj
      {v : StageVtx (stage ξ 0 n) | HasOutEdge (stage ξ 0 n) v.1 ∨ HasInEdge (stage ξ 0 n) v.1} := by
  intro x hx y hy hxy
  have hxy' : planeVtxOf ξ 0 (x.1 : HalfPlane (shiftSeq ξ 0)) = planeVtxOf ξ 0 (y.1 : HalfPlane (shiftSeq ξ 0)) :=
    hxy
  have := planeVtxOf_injOn ξ 0 (isUsedId_of_live (shiftSeq ξ 0) hx)
    (isUsedId_of_live (shiftSeq ξ 0) hy) hxy'
  exact Subtype.ext this

theorem planeEmb_ldp_le (a b : StageVtx (stage ξ 0 n)) :
    XDPKind.dist XDPKind.ldp a b ≤
      XDPKind.dist XDPKind.ldp ((planeEmb ξ n).obj a) ((planeEmb ξ n).obj b) :=
  distLdp_le_of_prefunctor _ a b

theorem planeEmb_sdp_ge (a b : StageVtx (stage ξ 0 n)) :
    XDPKind.dist XDPKind.sdp ((planeEmb ξ n).obj a) ((planeEmb ξ n).obj b) ≤
      XDPKind.dist XDPKind.sdp a b :=
  distSdp_ge_of_prefunctor _ a b

theorem planeInclEmb_ldp_le (a b : StageVtx (stage ξ 0 n)) :
    XDPKind.dist XDPKind.ldp a b ≤
      XDPKind.dist XDPKind.ldp ((planeInclEmb ξ n).obj a) ((planeInclEmb ξ n).obj b) :=
  distLdp_le_of_prefunctor _ a b

theorem planeInclEmb_sdp_ge (a b : StageVtx (stage ξ 0 n)) :
    XDPKind.dist XDPKind.sdp ((planeInclEmb ξ n).obj a) ((planeInclEmb ξ n).obj b) ≤
      XDPKind.dist XDPKind.sdp a b :=
  distSdp_ge_of_prefunctor _ a b

end Plane

end BipolarUniversality.Section7
