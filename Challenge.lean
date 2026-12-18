/-
Portions adapted from DLQG1, copyright (c) 2026 DirectedDistances contributors.
All rights reserved. Apache License 2.0. See ATTRIBUTION.md for files and changes.
Other definitions are from bipolar-busemann and bipolar-universality.
-/
module

public import Mathlib

/-!
# Universality of directed distances in bipolar-oriented planar maps
Borga, Gwynne and Wang, arXiv:2612.18916v1.
The encoding walk determines distance exponents, stable boundary limits and finite-map bounds.
With diagonal weights, both diameters have the same Brownian drawup limit.
See Palomar for tails and finite maps, Palomar16 for Theorem 1.6 and Palomar114 for Proposition 1.14.
-/
@[expose] public section

namespace DirectedDistances
open Quiver
universe u v
variable {V : Type u} [Quiver.{v} V]
/-- The infimum of directed path lengths, with infinity for unreachable endpoints. -/
noncomputable def sdp (a b : V) : ℕ∞ := ⨅ p : Path a b, (p.length : ℕ∞)
/-- The supremum of directed path lengths, with bottom for unreachable endpoints. -/
noncomputable def ldp (a b : V) : WithBot ℕ∞ :=
  @iSup (WithBot ℕ∞) (Path a b)
    (@WithBot.instSupSet ℕ∞ _ (@ConditionallyCompletePartialOrderSup.toSupSet ℕ∞ _))
    (fun p => (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞))
end DirectedDistances

namespace DirectedDistances.PlanarMap
open Equiv
/-- Darts paired into edges and rotated around vertices. -/
structure CombinatorialMap (D : Type*) [Fintype D] [DecidableEq D] where
  edgeInv : Equiv.Perm D
  edgeInv_invol : ∀ d, edgeInv (edgeInv d) = d
  edgeInv_ne : ∀ d, edgeInv d ≠ d
  rot : Equiv.Perm D

namespace CombinatorialMap
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- Face successor obtained by crossing an edge and rotating clockwise. -/
def faceSucc (M : CombinatorialMap D) : Equiv.Perm D := M.rot⁻¹ * M.edgeInv
/-- Membership in the marked face cycle. -/
def IsOuter (M : CombinatorialMap D) (outer d : D) : Prop := Equiv.Perm.SameCycle M.faceSucc outer d
/-- Vertices are rotation cycles. -/
abbrev VertexQuotient (M : CombinatorialMap D) := Quotient (Equiv.Perm.SameCycle.setoid M.rot)
/-- Edges are pairs of opposite darts. -/
abbrev EdgeQuotient (M : CombinatorialMap D) := Quotient (Equiv.Perm.SameCycle.setoid M.edgeInv)
/-- Faces are face-successor cycles. -/
abbrev FaceQuotient (M : CombinatorialMap D) := Quotient (Equiv.Perm.SameCycle.setoid M.faceSucc)
/-- Number of rotation cycles. -/
noncomputable def numVertices (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (VertexQuotient M)
/-- Number of edges, counting parallel edges separately. -/
noncomputable def numEdges (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (EdgeQuotient M)
/-- Number of faces including the outer face. -/
noncomputable def numFaces (M : CombinatorialMap D) : ℕ := by
  classical
  exact Fintype.card (FaceQuotient M)
/-- Every dart can reach every other by rotations and edge flips. -/
def IsConnected (M : CombinatorialMap D) : Prop :=
  ∀ d e, Relation.ReflTransGen
    (fun x y : D => y = M.rot x ∨ y = M.rot.symm x ∨
      y = M.edgeInv x ∨ y = M.edgeInv.symm x) d e
/-- Number of vertices minus edges plus faces. -/
noncomputable def eulerChar (M : CombinatorialMap D) : ℤ := (M.numVertices : ℤ) - M.numEdges + M.numFaces
/-- Connectedness and Euler characteristic two. -/
def IsPlanar (M : CombinatorialMap D) : Prop := M.IsConnected ∧ M.eulerChar = 2
end CombinatorialMap
/-- A map with a marked outer face, oriented present edges and missing boundary edges. -/
structure DirectedMapWithMissing (D : Type*) [Fintype D] [DecidableEq D]
    extends CombinatorialMap D where
  missing : D → Prop
  missing_edgeInv : ∀ d, missing d ↔ missing (edgeInv d)
  tail : D → Prop
  tail_iff : ∀ d, ¬ missing d → (tail d ↔ ¬ tail (edgeInv d))
  tail_missing : ∀ d, missing d → ¬ tail d
  outer : D
  missing_outer : ∀ d, missing d →
    CombinatorialMap.IsOuter toCombinatorialMap outer d ∨
      CombinatorialMap.IsOuter toCombinatorialMap outer (edgeInv d)

namespace DirectedMapWithMissing
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- Darts of the external face. -/
def IsOuter (M : DirectedMapWithMissing D) (d : D) : Prop := CombinatorialMap.IsOuter M.toCombinatorialMap M.outer d
/-- One present edge from the initial vertex to the terminal vertex. -/
def directedStep (M : DirectedMapWithMissing D)
    (v w : CombinatorialMap.VertexQuotient M.toCombinatorialMap) : Prop :=
  ∃ d, ¬ M.missing d ∧ M.tail d ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d = v ∧
    Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) (M.edgeInv d) = w
/-- Absence of a nonempty directed path from a vertex to itself. -/
def IsAcyclic (M : DirectedMapWithMissing D) : Prop :=
  ∀ v : CombinatorialMap.VertexQuotient M.toCombinatorialMap,
    ¬ Relation.TransGen (directedStep M) v v
end DirectedMapWithMissing
variable {D : Type*} [Fintype D] [DecidableEq D]
/-- Rotation-cycle vertex of an oriented map. -/
abbrev MapVertex (M : DirectedMapWithMissing D) := CombinatorialMap.VertexQuotient M.toCombinatorialMap
/-- Initial vertex of a dart. -/
def dartTailVertex (M : DirectedMapWithMissing D) (d : D) : MapVertex M :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot) d
/-- Initial vertex of the opposite dart. -/
def dartHeadVertex (M : DirectedMapWithMissing D) (d : D) : MapVertex M :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.toCombinatorialMap.rot)
    (M.toCombinatorialMap.edgeInv d)
/-- Present dart following its edge orientation. -/
abbrev MapDart (M : DirectedMapWithMissing D) := {d : D // ¬ M.missing d ∧ M.tail d}
/-- One arrow per oriented present edge, retaining its dart identity. -/
instance mapQuiver (M : DirectedMapWithMissing D) : Quiver (MapVertex M) where
  Hom x y :=
    {d : MapDart M // dartTailVertex M d.1 = x ∧ dartHeadVertex M d.1 = y}
end DirectedDistances.PlanarMap
noncomputable section
namespace BipolarBusemann
open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

/-! ## Weights, random walk and directed distances -/
/-- An east step or a face step with two nonnegative integer parameters. -/
inductive Step
  | east
  | face (x y : ℕ)
  deriving DecidableEq, Repr
/-- The two integer coordinate increments of a step. -/
def Step.vec : Step → ℤ × ℤ
  | .east => (1, -1)
  | .face x y => (-(x : ℤ), (y : ℤ))
/-- All sets of steps are measurable. -/
instance instMeasurableSpaceStep : MeasurableSpace Step := ⊤
/-- Non-diagonal face weights satisfying the two balance identities and a finite moment of order above two. -/
structure Weights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  nonDiag : ∃ a b, a ≠ b ∧ ω a b ≠ 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤
/-- Normalizing constant for one step. -/
def Weights.c (W : Weights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (W.ω p.1 p.2 : ℝ≥0∞))⁻¹
/-- Case distinction on a step, as generated in the original separate module. -/
abbrev Weights.nuMass.match_1.{u_1} (motive : Step → Sort u_1) (x : Step)
    (h₁ : Unit → motive Step.east) (h₂ : ∀ x y, motive (Step.face x y)) : motive x :=
  @Step.casesOn (fun x => motive x) x (h₁ ()) (fun x y => h₂ x y)
/-- East has mass c. Face (x,y) has mass c times the weight indexed by (y+1,x+1). -/
def Weights.nuMass (W : Weights) : Step → ℝ≥0∞ :=
  fun x => Weights.nuMass.match_1 (fun _ => ℝ≥0∞) x (fun _ => W.c)
    (fun x y => W.c * (W.ω y.succPNat x.succPNat : ℝ≥0∞))
/-- The one-step law as a sum of point masses. -/
def Weights.nu (W : Weights) : Measure Step := Measure.sum fun s => W.nuMass s • Measure.dirac s
/-- The product law of the two-sided sequence of independent steps. -/
def Weights.lawZ (W : Weights) : Measure (ℤ → Step) := Measure.infinitePi fun _ => W.nu
/-- Standard deviation of the first step coordinate. -/
def Weights.sigmaL (W : Weights) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) W.nu)
/-- Standard deviation of the second step coordinate. -/
def Weights.sigmaR (W : Weights) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (fun s : Step => ((s.vec.2 : ℤ) : ℝ)) W.nu)
/-- Correlation of the two step coordinates. -/
def Weights.rho (W : Weights) : ℝ :=
  ProbabilityTheory.covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) (fun s : Step => ((s.vec.2 : ℤ) : ℝ)) W.nu /
    (W.sigmaL * W.sigmaR)
/-- Choice of longest or shortest directed path. -/
inductive XDPKind
  | ldp
  | sdp
  deriving DecidableEq, Repr
/-- The selected distance, taking values in the extended natural numbers with a bottom element. -/
def XDPKind.dist (X : XDPKind) {V : Type*} [Quiver V] (a b : V) : WithBot ℕ∞ :=
  match X with
  | .ldp => DirectedDistances.ldp a b
  | .sdp => ((DirectedDistances.sdp a b : ℕ∞) : WithBot ℕ∞)

/-! ## Sewing a finite cell -/
/-- An oriented edge record with a flag for a missing edge. -/
structure ERec where
  tail : ℕ
  head : ℕ
  missing : Bool
  deriving DecidableEq, Repr
/-- Edge records, vertex count, four boundary chains and face boundaries in a sewing state. -/
structure KState where
  E : List ERec
  nv : ℕ
  UL : List ℕ
  UR : List ℕ
  LR : List ℕ
  LL : List ℕ
  faces : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr
/-- Indexed edge record, with a default outside the list. -/
def KState.edge (s : KState) (e : ℕ) : ERec := s.E.getD e ⟨0, 0, false⟩
/-- The active edge is the last upper-left edge. -/
def KState.active (s : KState) : ℕ := s.UL.getLast?.getD 0
/-- Initial state consisting of the root edge from vertex 0 to vertex 1. -/
def KState.init : KState where
  E := [⟨0, 1, false⟩]
  nv := 2
  UL := [0]
  UR := []
  LR := [0]
  LL := []
  faces := []
/-- Expose the next upper-right edge, adding a vertex if that chain is empty. -/
def KState.stepEast (s : KState) : KState :=
  match s.UR with
  | e :: UR' =>
    { s with E := s.E.set e { s.edge e with missing := false }, UL := s.UL ++ [e], UR := UR' }
  | [] =>
    let e := s.E.length
    { s with E := s.E ++ [⟨(s.edge s.active).head, s.nv, false⟩], nv := s.nv + 1,
             UL := s.UL ++ [e], LR := s.LR ++ [e] }
/-- Sew in a face of type (y+1,x+1) at the active edge, creating missing edges where needed. -/
def KState.stepFace (s : KState) (x y : ℕ) : KState :=
  let k := s.UL.length
  let sU := min (k - 1) x
  let m := x - sU
  let consumed := s.UL.drop (k - 1 - sU)
  let told := (s.edge s.active).head
  let uOld := (s.edge (consumed.headD 0)).tail
  let chain : List ℕ := (List.range m).map (s.nv + ·) ++ [uOld]
  let nE := s.E.length
  let nEdges : List ℕ := (List.range m).map (nE + ·)
  let nRecs : List ERec := (List.range m).map fun i => ⟨chain.getD i 0, chain.getD (i + 1) 0, true⟩
  let sf := chain.headD 0
  let nv1 := s.nv + m
  let ls : List ℕ := [sf] ++ (List.range y).map (nv1 + ·) ++ [told]
  let lam := nE + m
  let lamRec : ERec := ⟨ls.getD 0 0, ls.getD 1 0, false⟩
  let mEdges : List ℕ := (List.range y).map (lam + 1 + ·)
  let mRecs : List ERec := (List.range y).map fun i => ⟨ls.getD (i + 1) 0, ls.getD (i + 2) 0, true⟩
  { E := s.E ++ nRecs ++ [lamRec] ++ mRecs
    nv := nv1 + y
    UL := s.UL.take (k - 1 - sU) ++ [lam]
    UR := mEdges ++ s.UR
    LR := s.LR
    LL := nEdges ++ s.LL
    faces := s.faces ++ [(nEdges ++ consumed, lam :: mEdges)] }
/-- Case distinction on a step, as generated in the original separate module. -/
abbrev KState.step.match_1.{u_1} (motive : Step → Sort u_1) (x : Step)
    (h₁ : Unit → motive Step.east) (h₂ : ∀ x y, motive (Step.face x y)) : motive x :=
  @Step.casesOn (fun x => motive x) x (h₁ ()) (fun x y => h₂ x y)
/-- Advance the sewing process by one walk step. -/
def KState.step (s : KState) : Step → KState :=
  fun x => KState.step.match_1 (fun _ => KState) x (fun _ => s.stepEast)
    (fun x y => s.stepFace x y)
/-- Steps strictly after the integer time a, indexed from zero. -/
def shiftSeq (ξ : ℤ → Step) (a : ℤ) : ℕ → Step := fun i => ξ (a + i + 1)
/-- The state obtained by applying the first k steps to the initial state. -/
def stageN (ζ : ℕ → Step) : ℕ → KState
  | 0 => KState.init
  | k + 1 => (stageN ζ k).step (ζ k)
/-- The finite cell built from k consecutive steps after time a. -/
def stage (ξ : ℤ → Step) (a : ℤ) (k : ℕ) : KState := stageN (shiftSeq ξ a) k

/-! ## The half-plane and its Busemann functions -/
/-- Vertex identifiers for the infinite map obtained from a one-sided walk. -/
def HalfPlane (_ζ : ℕ → Step) : Type := ℕ
/-- The eventual constant present value of an optional sequence, if one exists. -/
def evLim {α : Type*} (f : ℕ → Option α) : Option α := by
  classical
  exact if h : ∃ c, ∀ᶠ k in Filter.atTop, f k = some c then some h.choose else none
/-- The limiting tail or head of an edge record. -/
def edgeEnd (ζ : ℕ → Step) (e : ℕ) (σ : Bool) : Option ℕ :=
  evLim fun k => (stageN ζ k).E[e]?.map fun r => if σ then r.head else r.tail
/-- The index of the active edge after k steps. -/
def lamId (ζ : ℕ → Step) (k : ℕ) : ℕ := (stageN ζ k).active
/-- The tail or head of the active edge after k steps. -/
def endId (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : ℕ :=
  let s := stageN ζ k
  if σ then (s.edge s.active).head else (s.edge s.active).tail
/-- An edge that is active at some stage. -/
def IsActiveEdge (ζ : ℕ → Step) (e : ℕ) : Prop := ∃ k, lamId ζ k = e
/-- One arrow for each active edge with the indicated limiting endpoints. -/
instance instQuiverHalfPlane (ζ : ℕ → Step) : Quiver (HalfPlane ζ) where
  Hom v w := {e : ℕ // IsActiveEdge ζ e ∧ edgeEnd ζ e false = some v ∧ edgeEnd ζ e true = some w}
/-- Limiting lower-left boundary edge, counted from the root. -/
def llEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LL.reverse[m]?
/-- Limiting lower-right boundary edge, counted from the root. -/
def lrEntry (ζ : ℕ → Step) (m : ℕ) : Option ℕ := evLim fun k => (stageN ζ k).LR[m]?
/-- A vertex that is the tail of an active edge. -/
def HasOut (ζ : ℕ → Step) (v : ℕ) : Prop := ∃ k, endId ζ k false = v
/-- Case distinction on the boundary index, as generated in its own module. -/
abbrev westVtx.match_1.{u_1} (motive : ℕ → Sort u_1) (x : ℕ)
    (h₁ : Unit → motive 0) (h₂ : ∀ i : ℕ, motive i.succ) : motive x :=
  @Nat.casesOn (fun x => motive x) x (h₁ ()) (fun n => h₂ n)
/-- Boundary vertex reached by moving west from the initial tail. -/
def westVtx (ζ : ℕ → Step) : ℕ → Option ℕ :=
  fun x => westVtx.match_1 (fun _ => Option ℕ) x (fun _ => some (endId ζ 0 false))
    (fun i => (llEntry ζ i).bind fun e => edgeEnd ζ e false)
/-- Case distinction on the boundary index, as generated in its own module. -/
abbrev eastVtx.match_1.{u_1} (motive : ℕ → Sort u_1) (x : ℕ)
    (h₁ : Unit → motive 0) (h₂ : ∀ i : ℕ, motive i.succ) : motive x :=
  @Nat.casesOn (fun x => motive x) x (h₁ ()) (fun n => h₂ n)
/-- Boundary vertex reached by moving east from the initial tail. -/
def eastVtx (ζ : ℕ → Step) : ℕ → Option ℕ :=
  fun x => eastVtx.match_1 (fun _ => Option ℕ) x (fun _ => some (endId ζ 0 false))
    (fun i => (lrEntry ζ i).bind fun e => edgeEnd ζ e true)
/-- The indexed western vertex exists and has an outgoing edge. -/
def WestOut (ζ : ℕ → Step) (t : ℕ) : Prop := ∃ v, westVtx ζ t = some v ∧ HasOut ζ v
/-- The indexed vertex strictly east of the initial tail exists and has an outgoing edge. -/
def EastOut (ζ : ℕ → Step) (t : ℕ) : Prop := 1 ≤ t ∧ ∃ v, eastVtx ζ t = some v ∧ HasOut ζ v
/-- Western boundary enumeration restricted to vertices with outgoing edges. -/
def xWest (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, WestOut ζ t ∧ Nat.count (WestOut ζ) t = i then westVtx ζ h.choose else none
/-- Eastern boundary enumeration restricted to vertices with outgoing edges. -/
def xEast (ζ : ℕ → Step) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, EastOut ζ t ∧ Nat.count (EastOut ζ) t = i then eastVtx ζ h.choose else none
/-- Two-sided enumeration of outgoing boundary vertices, starting at the root tail. -/
def xk (ζ : ℕ → Step) (k : ℤ) : Option ℕ := if 0 < k then xEast ζ (k - 1).toNat else xWest ζ (-k).toNat
/-- An injective sequence eventually reachable from each marked vertex. -/
def Admissible {V : Type*} [Quiver V] (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in Filter.atTop, Nonempty (Quiver.Path (u k) (w j))
/-- The finite value of the chosen directed distance, if finite. -/
def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, X.dist a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) then some h.choose else none
/-- Normalized potential whose differences eventually equal path-length differences on admissible sequences. -/
def IsBusemann {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible K u w → ∀ k k' : K, ∀ᶠ j in Filter.atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧ U k' - U k = (m : ℤ) - n
/-- The specified vertices exist and their values form a Busemann function on the half-plane. -/
def BusemannAlong (xdp : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (ζ : ℕ → Step) (v : ℤ → Option ℕ)
    (U : K → ℤ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ IsBusemann xdp K h0 u U
/-- There is an admissible sequence and a unique normalized Busemann function. -/
def BusemannExists {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) : Prop :=
  (∃ w, Admissible K u w) ∧ ∃! U : K → ℤ, IsBusemann X K h0 u U
/-- Existence and uniqueness along the specified half-plane vertices, including existence of the vertices. -/
def BusemannExistsAlong (xdp : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (ζ : ℕ → Step) (v : ℤ → Option ℕ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ BusemannExists xdp K h0 u

/-! ## Finite bipolar maps up to isomorphism -/
/-- A vertex without incoming edges. -/
def IsSourceV {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop := ¬ ∃ u, M.directedStep u v
/-- A vertex without outgoing edges. -/
def IsSinkV {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop := ¬ ∃ u, M.directedStep v u
/-- A planar acyclic map without missing edges, with a unique source and sink on the outer face. -/
structure IsBipolar {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : Prop where
  noMissing : ∀ d, ¬ M.missing d
  planar : M.toCombinatorialMap.IsPlanar
  acyclic : M.IsAcyclic
  exists_source : ∃ v, IsSourceV M v ∧ ∀ w, IsSourceV M w → w = v
  exists_sink : ∃ v, IsSinkV M v ∧ ∀ w, IsSinkV M w → w = v
  source_outer : ∀ v, IsSourceV M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v
  sink_outer : ∀ v, IsSinkV M v → ∃ d, M.IsOuter d ∧ dartTailVertex M d = v
/-- Number of forward outer darts. -/
def leftLen {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ M.tail e}
/-- Number of backward outer darts. -/
def rightLen {N : ℕ} (M : DirectedMapWithMissing (Fin N)) : ℕ :=
  Nat.card {e : Fin N // M.IsOuter e ∧ ¬ M.missing e ∧ ¬ M.tail e}
/-- Bipolar maps on 2n darts with given left and right boundary lengths. -/
def IsMnLR (n ℓ r : ℕ) (M : DirectedMapWithMissing (Fin (2 * n))) : Prop :=
  IsBipolar M ∧ leftLen M = ℓ ∧ rightLen M = r
/-- A labelled representative of a bipolar map of fixed size and boundary lengths. -/
def Rep (n ℓ r : ℕ) : Type := {M : DirectedMapWithMissing (Fin (2 * n)) // IsMnLR n ℓ r M}
/-- A dart bijection preserving edge pairing, rotation, missing edges, orientation and outer face. -/
structure DIso {N N' : ℕ} (M : DirectedMapWithMissing (Fin N)) (M' : DirectedMapWithMissing (Fin N')) where
  e : Fin N ≃ Fin N'
  edgeInv : ∀ d, e (M.edgeInv d) = M'.edgeInv (e d)
  rot : ∀ d, e (M.rot d) = M'.rot (e d)
  missing : ∀ d, M.missing d ↔ M'.missing (e d)
  tail : ∀ d, M.tail d ↔ M'.tail (e d)
  outer : ∀ d, M.IsOuter d ↔ M'.IsOuter (e d)
/-- Isomorphism of directed maps as an equivalence relation. -/
def dmapSetoid : Setoid (Σ N : ℕ, DirectedMapWithMissing (Fin N)) where
  r M M' := Nonempty (DIso M.2 M'.2)
  iseqv :=
    { refl := fun M => ⟨{ e := Equiv.refl _, edgeInv := fun d => rfl, rot := fun d => rfl, missing := fun d => Iff.rfl, tail := fun d => Iff.rfl, outer := fun d => Iff.rfl }⟩,
      symm := fun {M M'} ⟨h⟩ => ⟨{
        e := h.e.symm,
        edgeInv := fun d => by rw [Equiv.symm_apply_eq, h.edgeInv, Equiv.apply_symm_apply],
        rot := fun d => by rw [Equiv.symm_apply_eq, h.rot, Equiv.apply_symm_apply],
        missing := fun d => by simpa using (h.missing (h.e.symm d)).symm,
        tail := fun d => by simpa using (h.tail (h.e.symm d)).symm,
        outer := fun d => by simpa using (h.outer (h.e.symm d)).symm }⟩,
      trans := fun {M M' M''} ⟨h⟩ ⟨h'⟩ => ⟨{
        e := h.e.trans h'.e,
        edgeInv := fun d => by simp [h.edgeInv, h'.edgeInv],
        rot := fun d => by simp [h.rot, h'.rot],
        missing := fun d => (h.missing d).trans (h'.missing (h.e d)),
        tail := fun d => (h.tail d).trans (h'.tail (h.e d)),
        outer := fun d => (h.outer d).trans (h'.outer (h.e d)) }⟩ }
/-- Restriction of map isomorphism to representatives of the prescribed size and boundary lengths. -/
def isoSetoid (n ℓ r : ℕ) : Setoid (Rep n ℓ r) :=
  Setoid.comap (fun M : Rep n ℓ r => (⟨2 * n, M.1⟩ : Σ N : ℕ, DirectedMapWithMissing (Fin N))) dmapSetoid
/-- Isomorphism classes of these representatives. -/
def Mnlr (n ℓ r : ℕ) : Type := Quotient (isoSetoid n ℓ r)
/-- Numbers of backward and forward darts around a face. -/
def faceType {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (_hM : ∀ d, ¬ M.missing d) (d : Fin N) : ℕ × ℕ :=
  (Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ ¬ M.tail e},
   Nat.card {e : Fin N // M.toCombinatorialMap.faceSucc.SameCycle d e ∧ M.tail e})
/-- Number of inner faces of the specified type. -/
def faceCount {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (hM : ∀ d, ¬ M.missing d) (a b : ℕ) : ℕ :=
  Nat.card {q : CombinatorialMap.FaceQuotient M.toCombinatorialMap //
    ∃ d, Quotient.mk _ d = q ∧ ¬ M.IsOuter d ∧ faceType M hM d = (a, b)}
/-- Product of face weights with multiplicities over the inner faces of a representative. -/
def weightRep (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} (M : Rep n ℓ r) : ℝ≥0 :=
  ∏ᶠ p : ℕ+ × ℕ+, ω p.1 p.2 ^ faceCount M.1 M.2.1.noMissing p.1 p.2
/-- Face weights do not depend on the chosen representative of an isomorphism class. -/
theorem weight._proof_3 (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} :
    ∀ a b : Rep n ℓ r, @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (isoSetoid n ℓ r)) a b →
      weightRep ω a = weightRep ω b := by
    intro M M' hh
    obtain ⟨h⟩ := hh
    change DIso M.1 M'.1 at h
    have hc : ∀ x, h.e (M.1.toCombinatorialMap.faceSucc x) = M'.1.toCombinatorialMap.faceSucc (h.e x) := by
      intro x
      simp only [CombinatorialMap.faceSucc, Equiv.Perm.mul_apply]
      rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
      simp [h.edgeInv]
    have key : ∀ x y : Fin (2 * n), M.1.toCombinatorialMap.faceSucc.SameCycle x y ↔
        M'.1.toCombinatorialMap.faceSucc.SameCycle (h.e x) (h.e y) := by
      have hg : M'.1.toCombinatorialMap.faceSucc = h.e.permCongrHom M.1.toCombinatorialMap.faceSucc := by
        ext z
        have := hc (h.e.symm z)
        simp only [Equiv.apply_symm_apply] at this
        simp [Equiv.permCongrHom, this]
      intro x y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [hg, ← map_zpow]
        simp [Equiv.permCongrHom]
      · rintro ⟨i, hi⟩
        refine ⟨i, h.e.injective ?_⟩
        rw [← hi, hg, ← map_zpow]
        simp [Equiv.permCongrHom]
    have hty : ∀ d, faceType M.1 M.2.1.noMissing d = faceType M'.1 M'.2.1.noMissing (h.e d) := by
      intro d
      unfold faceType
      congr 1
      · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
        rw [key, h.tail]
      · refine Nat.card_congr (h.e.subtypeEquiv fun x => ?_)
        rw [key, h.tail]
    have hcnt : ∀ a b, faceCount M.1 M.2.1.noMissing a b = faceCount M'.1 M'.2.1.noMissing a b := by
      intro a b
      unfold faceCount
      let eq : CombinatorialMap.FaceQuotient M.1.toCombinatorialMap ≃ CombinatorialMap.FaceQuotient M'.1.toCombinatorialMap :=
        Quotient.congr h.e fun x y => key x y
      refine Nat.card_congr (eq.subtypeEquiv fun q => ?_)
      induction q using Quotient.inductionOn with
      | _ d0 =>
        constructor
        · rintro ⟨d, hd, ho, ht⟩
          refine ⟨h.e d, ?_, fun ho' => ho ((h.outer d).2 ho'), by rw [← hty d]; exact ht⟩
          have hd' : Quotient.mk _ d = Quotient.mk _ d0 := hd
          have := Quotient.exact hd'
          exact Quotient.sound ((key d d0).1 this)
        · rintro ⟨d', hd', ho', ht'⟩
          refine ⟨h.e.symm d', ?_, fun ho => ho' (by simpa using (h.outer (h.e.symm d')).1 ho), ?_⟩
          · have := Quotient.exact hd'
            refine Quotient.sound ((key _ _).2 ?_)
            rw [Equiv.apply_symm_apply]
            exact this
          · rw [hty]; simpa using ht'
    unfold weightRep
    exact finprod_congr fun p => by rw [hcnt]
/-- The product of face weights descended to isomorphism classes. -/
def weight (ω : ℕ+ → ℕ+ → ℝ≥0) {n ℓ r : ℕ} : Mnlr n ℓ r → ℝ≥0 :=
  Quotient.lift (fun M : Rep n ℓ r => weightRep ω M) (weight._proof_3 ω)
/-- A chain of oriented present darts. -/
def IsDartPath {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (P : List (Fin N)) : Prop :=
  (∀ d ∈ P, ¬ M.missing d ∧ M.tail d) ∧ P.IsChain (fun d d' => M.rot.SameCycle (M.edgeInv d) d')
/-- A dart path with the given initial and final vertices. -/
def IsDartPathFromTo {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (s t : MapVertex M)
    (P : List (Fin N)) : Prop :=
  IsDartPath M P ∧ (∀ d ∈ P.head?, dartTailVertex M d = s) ∧ (∀ d ∈ P.getLast?, dartHeadVertex M d = t) ∧
    (P = [] → s = t)
/-- A source-to-sink path whose length realizes the chosen directed distance. -/
def IsXDPGeodesic {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (X : XDPKind) (P : List (Fin N)) : Prop :=
  ∃ s t : MapVertex M, IsSourceV M s ∧ IsSinkV M t ∧ IsDartPathFromTo M s t P ∧
    X.dist s t = (((P.length : ℕ) : ℕ∞) : WithBot ℕ∞)
/-- The common length of the selected source-to-sink geodesics, when uniquely determined. -/
def geodLen? (X : XDPKind) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Option ℕ := by
  classical
  exact if h : ∃! m : ℕ, ∃ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c ∧
      ∃ P, IsXDPGeodesic M.1 X P ∧ P.length = m
    then some h.choose else none

/-! ## The two-sided walk and continuous paths -/
/-- Sum of the walk increments for indices strictly after m and at most n. -/
def incr (ξ : ℤ → Step) (m n : ℤ) : ℤ × ℤ := ∑ k ∈ Finset.Ioc m n, (ξ k).vec
/-- Two-sided walk based at the origin. -/
def Zwalk (ξ : ℤ → Step) (n : ℤ) : ℤ × ℤ := if 0 ≤ n then incr ξ 0 n else -incr ξ n 0

namespace Infrastructure.Brownian
/-- Continuous real paths with the σ-algebra induced from the product. -/
abbrev ContPath : Type := {ω : ℝ≥0 → ℝ // Continuous ω}
end Infrastructure.Brownian
end BipolarBusemann
end

namespace BipolarUniversality
open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology
open DirectedDistances.PlanarMap (DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

/-! ## Exponents, tilted law and finite-cell boundaries -/
/-- Numeral instance for the factor four in the walk parameter. -/
theorem gammaOf._proof_1 : Nat.AtLeastTwo (3 + 1) := @Nat.instAtLeastTwoHAddOfNat 3 (@Nat.instNeZeroSucc 2)
local notation "fourΓ" => @OfNat.ofNat ℝ (nat_lit 4) (@instOfNatAtLeastTwo ℝ (nat_lit 4) Real.instNatCast gammaOf._proof_1)
/-- Numeral instance for the long-path exponent. -/
theorem dL._proof_1 : Nat.AtLeastTwo (1 + 1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
local notation "twoL" => @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast dL._proof_1)
/-- The parameter γ determined by the correlation of the two walk coordinates in (1.10). -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (fourΓ / Real.pi * Real.arccos (-W.rho))
/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := twoL - γ ^ 2 / twoL
/-- Numeral instance for the short-path exponent. -/
theorem dS._proof_1 : Nat.AtLeastTwo (1 + 1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
local notation "twoS" => @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast dS._proof_1)
/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := twoS + γ ^ 2 / twoS
/-- Definition 1.10. Isomorphism classes with right boundary length r, indexed by size and left length. -/
def MRight (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r
/-- `M_r` carries the discrete σ-algebra. -/
instance instMeasurableSpaceMRight (r : ℕ) : MeasurableSpace (MRight r) := ⊤
/-- The unnormalized mass `(ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (1.22). -/
noncomputable def leftTiltedMass (W : Weights) {r : ℕ} (m : MRight r) : ℝ≥0∞ :=
  ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)
/-- `C̃_r = ∑_{m ∈ M_r} (ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}`. -/
noncomputable def leftTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' m : MRight r, leftTiltedMass W m
/-- The scalar action on measures uses the usual multiplication on extended nonnegative reals. -/
theorem leftTiltedLaw._proof_1 : @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring (@CommSemiring.toSemiring _ ENNReal.instCommSemiring)
      (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring))
    (@instSMulOfMul ℝ≥0∞ (@Distrib.toMul _ (@instDistribOfSemiring _ (@CommSemiring.toSemiring _ ENNReal.instCommSemiring))))
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring (@CommSemiring.toSemiring _ ENNReal.instCommSemiring)
      (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring)) :=
  @IsScalarTower.right ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring
    (@CommSemiring.toSemiring _ ENNReal.instCommSemiring) (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring)
section
attribute [local instance high] leftTiltedLaw._proof_1
/-- Definition 1.10. The left-tilted law (1.22) for fixed right boundary length r. -/
noncomputable def leftTiltedLaw (W : Weights) (r : ℕ) : Measure (MRight r) :=
  (leftTiltedTotal W r)⁻¹ • Measure.sum fun m => leftTiltedMass W m • Measure.dirac m
end
/-- `v` is an endpoint of a right boundary edge of `M` (a present backward dart on the external face). -/
def IsRightBdyVtx {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop :=
  ∃ d : Fin N, M.IsOuter d ∧ ¬ M.missing d ∧ ¬ M.tail d ∧
    (dartTailVertex M d = v ∨ dartHeadVertex M d = v)
/-- The vertices `V(M)` of the map encoded by a KMSW state `s`: the ids `v < s.nv`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}
/-- The quiver of present (non-missing) directed edges of a KMSW state (`tail → head`). -/
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}
/-- `v` is an endpoint of an edge of the lower boundary chains `LL ∪ LR` of the state `s`. -/
def IsLowerBdyVtx (s : KState) (v : ℕ) : Prop := ∃ e ∈ s.LL ++ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v
/-- `v` is an endpoint of an edge of the upper boundary chains `UL ∪ UR` of the state `s`. -/
def IsUpperBdyVtx (s : KState) (v : ℕ) : Prop := ∃ e ∈ s.UL ++ s.UR, (s.edge e).tail = v ∨ (s.edge e).head = v
/-- `v` is the tail of a present (non-missing) edge of `s`. -/
def HasOutEdge (s : KState) (v : ℕ) : Prop := ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = v
/-- `v` is the head of a present (non-missing) edge of `s`. -/
def HasInEdge (s : KState) (v : ℕ) : Prop := ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).head = v
/-- `v` is the head of an edge of the lower-right boundary chain `LR` of `s`. -/
def IsLRHeadVtx (s : KState) (v : ℕ) : Prop := ∃ e ∈ s.LR, (s.edge e).head = v

/-! ## Weight families, boundary increments and finite maps -/
namespace Palomar
/-- Section 1.4. Uniform triangulations witness that the weight conditions can be met. -/
theorem example_triangulation :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0) ∧
      W.nuMass Step.east = 1 / 3 ∧ W.nuMass (Step.face 1 0) = 1 / 3 ∧ W.nuMass (Step.face 0 1) = 1 / 3 ∧
      (∀ x y : ℕ, (x, y) ≠ (1, 0) → (x, y) ≠ (0, 1) → W.nuMass (Step.face x y) = 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by sorry
/-- Section 1.4. Weights and parameters for bipolar-oriented k-angulations, k at least three. -/
theorem example_kangulation (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if (a : ℕ) + (b : ℕ) = k then 2 / (((k - 1 : ℕ) : ℝ≥0) * ((k - 2 : ℕ) : ℝ≥0)) else 0) ∧
      W.nuMass Step.east = ((k - 2 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if x + y = k - 2 then 2 / ((k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) else 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by sorry
/-- Section 1.4. The uniform bipolar map weights associated with Baxter permutations. -/
theorem example_baxter :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = (1 / 2 : ℝ≥0) ^ ((a : ℕ) + (b : ℕ))) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = (1 / 2 : ℝ≥0∞) ^ (x + y + 3)) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by sorry
/-- Section 1.4. The weights associated with Schnyder-wood decorated maps. -/
theorem example_schnyder :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 := by sorry
/-- Section 1.4. Plane bipolar poset weights for enumeration by edges, including uniqueness of the parameter. -/
theorem example_poset_edges :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 4 = (1 - q) ^ 3) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 4 = (1 - q) ^ 3 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal (1 / (2 - q)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (1 / (2 - q) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((2 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((2 - q) / 2)) := by sorry
/-- Section 1.4. Plane bipolar poset weights for enumeration by vertices. -/
theorem example_poset_vertices :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then
          Real.toNNReal ((3 - Real.sqrt 5) / 2) ^ ((a : ℕ) + (b : ℕ) - 2) / Real.toNNReal (1 - (3 - Real.sqrt 5) / 2)
        else 0) ∧
      W.nuMass Step.east = ENNReal.ofReal (1 - (3 - Real.sqrt 5) / 2) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (((3 - Real.sqrt 5) / 2) ^ (x + y)) else 0) ∧
      W.rho = -((2 - (3 - Real.sqrt 5) / 2) / 2) ∧ W.rho = -((1 + Real.sqrt 5) / 4) ∧
      W.rho = -Real.cos (Real.pi / 5) ∧ gammaOf W = 2 / Real.sqrt 5 := by sorry
/-- Section 1.4. Strong Baxter weights, including uniqueness of the parameter. -/
theorem example_strong_baxter :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 3 = (1 - q) ^ 2 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) := by sorry

/-- Proposition 1.5. Almost sure existence and a measurable Busemann version for either distance, from the companion theorem. -/
theorem prop_1_5 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) := by sorry

/-- Theorem 1.9 (va). Three longest-path increment tails share one positive scale, with the ratios in (1.17). -/
theorem thm_1_9_va (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cL : ℝ, 0 < cL ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) := by sorry

/-- Theorem 1.9 (vb). Three shortest-path increment tails share one positive scale, with the ratios in (1.21). -/
theorem thm_1_9_vb (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cS : ℝ, 0 < cS ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
          cS * k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) := by sorry

/-- Theorem 1.9 (vb). Both shortest-path increments are integrable and centered. -/
theorem thm_1_9_vb_centered (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 := by sorry
/-- Definition 1.10. The tilted law has a positive finite normalizing constant for each positive right length. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ := by sorry
/-- Definition 1.10. The normalized left-tilted law is a probability measure. -/
theorem def_1_10_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) := by sorry

/-- Corollary 1.11. Joint high-probability distance bounds in a left-tilted map of right length r. -/
theorem cor_1_11 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (leftTiltedLaw W r).real {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by sorry

/-- Corollary 1.12. Two-sided high-probability bounds for the longest-path diameter of an n-step cell. -/
theorem cor_1_12 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} := by sorry

/-- Corollary 1.13. Joint shortest-path crossing estimates and a lower bound along the lower-right boundary. -/
theorem cor_1_13 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} := by sorry
end Palomar
end BipolarUniversality

/-! ## Scaling limits on the real line -/
namespace BipolarUniversality.Palomar16
open BipolarBusemann MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace PalomarJ1
/-- Increasing bijections of the closed time interval compare two windowed paths. -/
noncomputable def windowDistance (T : ℝ) (x y : Set.Icc (0 : ℝ) T → ℝ) : ℝ :=
  ⨅ φ : OrderIso (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T),
    max (⨆ t : Set.Icc (0 : ℝ) T, |(φ t : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) T, |x (φ t) - y t|)
/-- The half-line cutoff decreases linearly from one at n to zero at n + 1. -/
noncomputable def halfWindow (n : ℕ) (x : Set.Ici (0 : ℝ) → ℝ)
    (t : Set.Icc (0 : ℝ) ((n : ℝ) + 1)) : ℝ :=
  x ⟨t.1, t.2.1⟩ * max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))
/-- Local J₁ distance on càdlàg paths on the positive half-line. -/
noncomputable def halfDistance (x y : Set.Ici (0 : ℝ) → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    min 1 (windowDistance ((n : ℝ) + 1) (halfWindow n x) (halfWindow n y))
/-- The centered window is parameterized from its left endpoint −(n + 1). -/
noncomputable def wholeWindow (n : ℕ) (x : ℝ → ℝ)
    (u : Set.Icc (0 : ℝ) (2 * ((n : ℝ) + 1))) : ℝ :=
  let t := (u : ℝ) - ((n : ℝ) + 1)
  max 0 (min 1 ((n : ℝ) + 1 - |t|)) * x t
/-- Local J₁ distance on càdlàg paths on the real line. -/
noncomputable def wholeDistance (x y : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    min 1 (windowDistance (2 * ((n : ℝ) + 1)) (wholeWindow n x) (wholeWindow n y))
end PalomarJ1

/-! ## Path spaces with the local J₁ metric and its Borel sets -/
/-- The four properties required to construct the corresponding metric space. -/
def MetricLaws {A : Type} (d : A → A → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ {x y}, d x y = 0 → x = y)
/-- Real-valued càdlàg paths on the positive half-line including zero. -/
abbrev CadlagLocal := {x : Set.Ici (0 : ℝ) → ℝ // IsCadlag x}
/-- The explicit local distance on this space. -/
noncomputable def halfDist (x y : CadlagLocal) := PalomarJ1.halfDistance x.1 y.1
/-- The window formula gives an actual metric on these paths. -/
theorem halfMetricLaws : MetricLaws halfDist := by sorry
/-- The metric induced by the window formula on this path space. -/
@[instance_reducible] noncomputable def halfMetric : MetricSpace CadlagLocal where
  dist := halfDist
  dist_self := halfMetricLaws.1
  dist_comm := halfMetricLaws.2.1
  dist_triangle := halfMetricLaws.2.2.1
  eq_of_dist_eq_zero := fun h => halfMetricLaws.2.2.2 h
attribute [local instance high] halfMetric
/-- The local Skorokhod topology induced by this metric. -/
@[instance_reducible] noncomputable def halfTopology : TopologicalSpace CadlagLocal :=
  halfMetric.toUniformSpace.toTopologicalSpace
attribute [local instance high] halfTopology
/-- The σ-algebra generated by open sets in this local topology. -/
@[instance_reducible] noncomputable def halfBorel : MeasurableSpace CadlagLocal := borel CadlagLocal
attribute [local instance high] halfBorel
/-- The chosen measurable space is precisely the Borel space. -/
theorem halfBorelSpace : BorelSpace CadlagLocal := ⟨rfl⟩
attribute [local instance high] halfBorelSpace
/-- Real-valued càdlàg paths on the real line. -/
abbrev WholeLineCadlag := {x : ℝ → ℝ // IsCadlag x}
/-- The explicit local distance on this space. -/
noncomputable def wholeDist (x y : WholeLineCadlag) := PalomarJ1.wholeDistance x.1 y.1
/-- The window formula gives an actual metric on these paths. -/
theorem wholeMetricLaws : MetricLaws wholeDist := by sorry
/-- The metric induced by the window formula on this path space. -/
@[instance_reducible] noncomputable def wholeMetric : MetricSpace WholeLineCadlag where
  dist := wholeDist
  dist_self := wholeMetricLaws.1
  dist_comm := wholeMetricLaws.2.1
  dist_triangle := wholeMetricLaws.2.2.1
  eq_of_dist_eq_zero := fun h => wholeMetricLaws.2.2.2 h
attribute [local instance high] wholeMetric
/-- The local Skorokhod topology induced by this metric. -/
@[instance_reducible] noncomputable def wholeTopology : TopologicalSpace WholeLineCadlag :=
  wholeMetric.toUniformSpace.toTopologicalSpace
attribute [local instance high] wholeTopology
/-- The σ-algebra generated by open sets in this local topology. -/
@[instance_reducible] noncomputable def wholeBorel : MeasurableSpace WholeLineCadlag := borel WholeLineCadlag
attribute [local instance high] wholeBorel
/-- The chosen measurable space is precisely the Borel space. -/
theorem wholeBorelSpace : BorelSpace WholeLineCadlag := ⟨rfl⟩
attribute [local instance high] wholeBorelSpace
/-- Half-line paths started at zero, with the induced measurable space. -/
abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}
/-- Glue at zero using left limits on the negative side to obtain right continuity. -/
noncomputable def glue (p : CadlagLocalZero × CadlagLocalZero) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ici (0 : ℝ) then p.1.1.1 ⟨t, ht⟩ else
    p.2.1.1.leftLim ⟨-t, neg_nonneg.mpr (le_of_lt (lt_of_not_ge (by simpa using ht)))⟩
/-- The glued path is càdlàg on all of ℝ. -/
theorem glueRegularity (p : CadlagLocalZero × CadlagLocalZero) : IsCadlag (glue p) := by sorry
/-- The gluing map used with a product measure in both conclusions. -/
noncomputable def wholeLineGlueZero (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag :=
  ⟨glue p, glueRegularity p⟩
/-- Floor interpolation is càdlàg for every positive time scaling. -/
theorem floorRegularity (X : ℤ → ℝ) (a b : ℝ) (hb : 0 < b) :
    IsCadlag (fun t : ℝ => a * X ⌊b * t⌋) := by sorry

/-! ## Scaling, independent increments and stable processes -/
/-- The parameter γ determined by the correlation of the two walk coordinates in (1.10). -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))
/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2
/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2
/-- The inverse relation (1.10) giving the step correlation as a function of γ. -/
noncomputable def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)
/-- `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)
/-- `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))
/-- Strictly stable characteristic exponent with index α ≠ 1, scale c and skewness β (footnote 8). -/
noncomputable def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))
/-- Stationary independent increments with characteristic exponent Ψ, expressed by their joint
characteristic functions over every finite nondecreasing time partition starting at zero. -/
def LevyPartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)),
    (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp
        (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))
/-- Strictly stable Lévy law started at zero, with index α ≠ 1, positive scale c and skewness β. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ
/-- The negative of a strictly stable subordinator, with index below one and skewness −1. -/
def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ
/-- Strictly stable Lévy law with index above one, only positive jumps and skewness 1. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ
/-- Path t ↦ k^(−2/d) X(⌊kt⌋) with k replaced by max(k,1), which leaves the limit at infinity unchanged. -/
noncomputable def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorRegularity (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩
/-- The two-sided walk law has total mass one. -/
theorem lawZ_prob (W : Weights) : IsProbabilityMeasure W.lawZ := by sorry
attribute [local instance high] lawZ_prob

/-! ## Theorem 1.6 -/
/-- Theorem 1.6 (LDP). The right half is the negative of a stable subordinator. The reversed left half has skewness −skL. -/
theorem thm_1_6_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by sorry

/-- Theorem 1.6 (SDP). The right half has only upward jumps. The reversed left half has skewness −skS. -/
theorem thm_1_6_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by sorry
end BipolarUniversality.Palomar16

namespace BipolarUniversality
open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

/-! ## Diagonal weights and the two-sided increment law -/
/-- Weights `Ω⁰` with `ω⁰_{a,b} = 0` for `a ≠ b`, satisfying (1.3) and (1.4). -/
structure DiagWeights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  diag : ∀ a b : ℕ+, a ≠ b → ω a b = 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤
/-- `c = (1 + ∑_{a,b} ω⁰_{a,b})⁻¹`. -/
noncomputable def DiagWeights.c (D : DiagWeights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞))⁻¹
/-- Case distinction on a step, as generated in the original separate module. -/
abbrev DiagWeights.nuMass.match_1.{u_1} (motive : Step → Sort u_1) (x : Step)
    (h₁ : Unit → motive Step.east) (h₂ : ∀ x y, motive (Step.face x y)) : motive x :=
  @Step.casesOn (fun x => motive x) x (h₁ ()) (fun x y => h₂ x y)
/-- East has mass c. Face (x,y) has mass c times the weight indexed by (y+1,x+1). -/
noncomputable def DiagWeights.nuMass (D : DiagWeights) : Step → ℝ≥0∞ :=
  fun x => DiagWeights.nuMass.match_1 (fun _ => ℝ≥0∞) x (fun _ => D.c)
    (fun x y => D.c * (D.ω y.succPNat x.succPNat : ℝ≥0∞))
/-- Scalar action for the diagonal step distribution. -/
theorem DiagWeights.nu._proof_1 : @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring (@CommSemiring.toSemiring _ ENNReal.instCommSemiring)
      (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring))
    (@instSMulOfMul ℝ≥0∞ (@Distrib.toMul _ (@instDistribOfSemiring _ (@CommSemiring.toSemiring _ ENNReal.instCommSemiring))))
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring (@CommSemiring.toSemiring _ ENNReal.instCommSemiring)
      (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring)) :=
  @IsScalarTower.right ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring
    (@CommSemiring.toSemiring _ ENNReal.instCommSemiring) (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring)
section
attribute [local instance high] DiagWeights.nu._proof_1
/-- The step distribution `ν⁰` on `I`, as a sum of Dirac masses. -/
noncomputable def DiagWeights.nu (D : DiagWeights) : Measure Step :=
  Measure.sum fun s => D.nuMass s • Measure.dirac s
end
/-- The law of the two-sided i.i.d. increment sequence with step law `ν⁰`. -/
noncomputable def DiagWeights.lawZ (D : DiagWeights) : Measure (ℤ → Step) := Measure.infinitePi fun _ => D.nu
/-- `σ_{L⁰} = √Var(L⁰(1))`, the standard deviation of the first coordinate of a `ν⁰`-distributed step. -/
noncomputable def DiagWeights.sigmaL (D : DiagWeights) : ℝ :=
  Real.sqrt (variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) D.nu)

/-! ## Diameters and drawups -/
/-- `diam_L`: the supremum of `LDP(x,y)` over all pairs of vertices of the stage map. -/
noncomputable def diamL (s : KState) : WithBot ℕ∞ := ⨆ x : StageVtx s, ⨆ y : StageVtx s, XDPKind.ldp.dist x y
/-- `diam_S`: the supremum of the finite values `SDP(x,y)` over pairs of vertices of the stage map. -/
noncomputable def diamS (s : KState) : ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, ⨆ _ : XDPKind.sdp.dist x y ≠ ⊤, (XDPKind.sdp.dist x y).unbotD 0
/-- `D_n = max_{t ≤ n} (L⁰(t) - min_{u ≤ t} L⁰(u))`. -/
noncomputable def drawupMax (ξ : ℤ → Step) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun t =>
    (Zwalk ξ t).1 - (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1
/-- `sup_{t ∈ [0,1]} (f(t) - inf_{s ∈ [0,t]} f(s))` for a continuous path `f`. -/
noncomputable def maxDrawup (f : ContPath) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ≥0) 1, (f.1 t - ⨅ s : Set.Icc (0 : ℝ≥0) t, f.1 s)

namespace Palomar114
/-- The two-sided i.i.d. step law is a probability measure. -/
theorem lawZ_prob (D : DiagWeights) : IsProbabilityMeasure D.lawZ := by sorry
attribute [local instance high] lawZ_prob
/-- Lemma 8.2. Both diameters are one plus the discrete maximum drawup at every time. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) := by sorry

/-- Proposition 1.14. The unique standard Brownian law gives the limit for both diameters. -/
theorem prop_1_14 :
    ∃ μ : ProbabilityMeasure ContPath,
      IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) (μ : Measure ContPath) ∧
      (∀ ν : Measure ContPath,
        IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) ν → ν = (μ : Measure ContPath)) ∧
      ∀ D : DiagWeights,
        TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) =>
              (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) ∧
          TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) := by sorry
end Palomar114
end BipolarUniversality
