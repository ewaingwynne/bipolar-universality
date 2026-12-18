/-
Portions adapted from DLQG1, copyright (c) 2026 DirectedDistances contributors.
All rights reserved. Apache License 2.0. The distance formulas below act directly
on path values. See ATTRIBUTION.md for the upstream files and the changes.
Other definitions are from bipolar-busemann and bipolar-universality.
-/
module

public import Mathlib

/-!
# Boundary scaling limits for bipolar-oriented planar maps

Borga, Gwynne and Wang, arXiv:2612.18916v1, Theorem 1.6.

Both limits use the local Skorokhod J₁ topology on the real line. The law is
obtained by gluing two independent stable processes at zero. To specify this
topology and the random elements without importing proof dependencies, we give
the window distances, both metrics and their Borel structures explicitly.
The comparison includes probability, metric and càdlàg regularity statements
as well as the two convergence results.
-/

@[expose] public section

namespace DirectedDistances

open Quiver

universe u v
variable {V : Type u} [Quiver.{v} V]

/-- The infimum of directed path lengths, with infinity for unreachable endpoints. -/
noncomputable def sdp (a b : V) : ℕ∞ :=
  ⨅ p : Path a b, (p.length : ℕ∞)

/-- The supremum of directed path lengths, with bottom for unreachable endpoints. -/
noncomputable def ldp (a b : V) : WithBot ℕ∞ :=
  @iSup (WithBot ℕ∞) (Path a b)
    (@WithBot.instSupSet ℕ∞ _ (@ConditionallyCompletePartialOrderSup.toSupSet ℕ∞ _))
    (fun p => (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞))

end DirectedDistances

noncomputable section
namespace BipolarBusemann

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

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
def Weights.nu (W : Weights) : Measure Step :=
  Measure.sum fun s => W.nuMass s • Measure.dirac s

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
def xk (ζ : ℕ → Step) (k : ℤ) : Option ℕ :=
  if 0 < k then xEast ζ (k - 1).toNat else xWest ζ (-k).toNat

/-- An injective sequence eventually reachable from each marked vertex. -/
def Admissible {V : Type*} [Quiver V] (K : Set ℤ) (u : ℤ → V) (w : ℕ+ → V) : Prop :=
  Function.Injective w ∧ ∀ k ∈ K, ∀ᶠ j in Filter.atTop, Nonempty (Quiver.Path (u k) (w j))

/-- The finite value of the chosen directed distance, if finite. -/
def XDPKind.fin? {V : Type*} [Quiver V] (X : XDPKind) (a b : V) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, X.dist a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) then some h.choose else none

/-- A function vanishing at zero whose differences eventually equal directed distance differences along every admissible sequence. -/
def IsBusemann {V : Type*} [Quiver V] (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (u : ℤ → V) (U : K → ℤ) : Prop :=
  U ⟨0, h0⟩ = 0 ∧ ∀ w : ℕ+ → V, Admissible K u w → ∀ k k' : K, ∀ᶠ j in Filter.atTop,
    ∃ m n : ℕ, X.fin? (u k') (w j) = some m ∧ X.fin? (u k) (w j) = some n ∧ U k' - U k = (m : ℤ) - n

/-- The specified vertices exist and their values form a Busemann function on the half-plane. -/
def BusemannAlong (xdp : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (ζ : ℕ → Step) (v : ℤ → Option ℕ)
    (U : K → ℤ) : Prop :=
  ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ IsBusemann xdp K h0 u U

end BipolarBusemann
end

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

/-- The parameter `γ` of (1.10) attached to a set of weights `W`: `γ = √((4/π) arccos(-ρ))`, where
`ρ = ρ(Ω)` is the correlation of (1.9) (the frozen `Weights.rho`). For `ρ ∈ (-1, 0)` this is the unique
`γ ∈ (0, √2)` with `ρ = -cos(γ² π / 4)`. -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

/-- `ρ(γ) = -cos(γ² π / 4)`, the relation (1.10) between the correlation `ρ ∈ (-1, 0)` and the parameter
`γ ∈ (0, √2)`. -/
noncomputable def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)

/-- `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)

/-- `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))

/-- The characteristic exponent of a strictly `α`-stable Lévy process (`α ≠ 1`) with scale `c` and skewness `β`
(the parametrisation in which `β = (C⁺ - C⁻)/(C⁺ + C⁻)` for Lévy measure `α C^± |x|^{-α-1} dx`, i.e. the paper's
footnote 8): `Ψ(u) = c |u|^α (1 - i β tan(π α / 2) sign u)`, so that `E exp(i u Z_t) = exp(-t Ψ(u))`. -/
noncomputable def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))

/-- `μ` is the law, on càdlàg paths started at `0`, of a Lévy process whose increment over a time interval of length
`h` has characteristic function `exp (-h Ψ(u))`: the joint characteristic function of the consecutive increments over
every partition `0 = t₀ ≤ t₁ ≤ … ≤ t_k` is `∏ⱼ exp (-(tⱼ₊₁ - tⱼ) Ψ(uⱼ))` (stationary independent increments with
exponent `Ψ`, zero drift location). -/
def LevyPartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)),
    (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp
        (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))

/-- `μ` is the law (on càdlàg paths started at `0`) of a strictly `α`-stable Lévy process, `0 < α < 2`, `α ≠ 1`, with
scale `c > 0` and skewness `β ∈ [-1, 1]`: the Lévy process with characteristic exponent `stableExponent α c β`. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

/-- `μ` is the law of the negative of a strictly `α`-stable subordinator with scale `c`: `α < 1` and `μ` is strictly
stable with skewness `-1`. -/
def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ

/-- `μ` is the law of a strictly `α`-stable Lévy process with scale `c` and only upward jumps: `1 < α` and `μ` is strictly
stable with skewness `1`. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

/-- The rescaled floor path `t ↦ k^{-2/d} 𝒳(⌊k t⌋)` of Theorem 1.6, for a Busemann function `X : ℤ → ℤ` (`X k = 𝒳(k)`),
a real scale `k` and an exponent `d`, as an element of the whole-line càdlàg space. For `k < 1` the value is the junk path
for `max k 1` (so that the path is càdlàg for every `k`); only `k → ∞` is ever used. -/
noncomputable def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorRegularity (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩

/-- The two-sided walk law is a probability measure. -/
theorem lawZ_prob (W : Weights) : IsProbabilityMeasure W.lawZ := by sorry

attribute [local instance high] lawZ_prob

/-! ## Theorem 1.6 -/

/-- Theorem 1.6 (LDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (LDP), the rescaled
Busemann function `{k^{-2/d_L} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (the negative of a `d_L/2`-stable subordinator) and the reversal of `X|(-∞,0]` of
law `μL` (a strictly `d_L/2`-stable Lévy process with skewness `-sk_L`), with `γ = gammaOf W`. -/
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

/-- Theorem 1.6 (SDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (SDP), the rescaled
Busemann function `{k^{-2/d_S} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (a strictly `d_S/2`-stable Lévy process with only upward jumps) and the reversal
of `X|(-∞,0]` of law `μL` (a strictly `d_S/2`-stable Lévy process with skewness `-sk_S`), with `γ = gammaOf W`. -/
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
