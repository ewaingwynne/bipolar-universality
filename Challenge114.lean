/-
Selected definitions from DLQG1, copyright (c) 2026 DirectedDistances contributors.
All rights reserved. Apache License 2.0. Extracted with shortened documentation from
jacopoborga/DLQG1-bipolar-triangulations-Lean at 5c4602bfd296e4e095fa3ea0e489c235ca1654e1,
DirectedDistances/DirectedPath/{Distance,LongestDistance}.lean.
Other definitions come from bipolar-busemann and bipolar-universality.
-/
module

public import Mathlib

/-!
# The two directed diameters at γ = 0

Borga, Gwynne and Wang, *Universality of directed distances in bipolar-oriented planar maps*,
arXiv:2612.18916v1, Proposition 1.14, equation (1.26), and Lemma 8.2, equation (8.1).

For diagonal weights the two diameters agree at every finite time almost surely.
After division by the square root of the number of steps they converge in law to
a scaled maximum drawup. The limit uses the unique probability measure on continuous
paths whose coordinate process is standard Brownian motion.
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

/-- Sum of the walk increments for indices strictly after m and at most n. -/
def incr (ξ : ℤ → Step) (m n : ℤ) : ℤ × ℤ := ∑ k ∈ Finset.Ioc m n, (ξ k).vec

/-- Two-sided walk based at the origin. -/
def Zwalk (ξ : ℤ → Step) (n : ℤ) : ℤ × ℤ := if 0 ≤ n then incr ξ 0 n else -incr ξ n 0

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

namespace Infrastructure.Brownian

/-- Continuous real paths with the σ-algebra induced from the product. -/
abbrev ContPath : Type := {ω : ℝ≥0 → ℝ // Continuous ω}

end Infrastructure.Brownian
end BipolarBusemann
end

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

/-- The step distribution `ν⁰` on `I`, as a sum of Dirac masses. -/
noncomputable def DiagWeights.nu (D : DiagWeights) : Measure Step :=
  Measure.sum fun s => D.nuMass s • Measure.dirac s

/-- The law of the two-sided i.i.d. increment sequence with step law `ν⁰`. -/
noncomputable def DiagWeights.lawZ (D : DiagWeights) : Measure (ℤ → Step) :=
  Measure.infinitePi fun _ => D.nu

/-- `σ_{L⁰} = √Var(L⁰(1))`, the standard deviation of the first coordinate of a `ν⁰`-distributed step. -/
noncomputable def DiagWeights.sigmaL (D : DiagWeights) : ℝ :=
  Real.sqrt (variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) D.nu)

/-! ## Diameters and drawups -/

/-- The vertices `V(M)` of the map encoded by a KMSW state `s`: the ids `v < s.nv`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}

/-- The quiver of present (non-missing) directed edges of a KMSW state (`tail → head`). -/
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}

/-- `diam_L`: the supremum of `LDP(x,y)` over all pairs of vertices of the stage map. -/
noncomputable def diamL (s : KState) : WithBot ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, XDPKind.ldp.dist x y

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
theorem lawZ_prob (D : DiagWeights) : IsProbabilityMeasure D.lawZ :=
  by sorry

attribute [local instance high] lawZ_prob

/-- Lemma 8.2. Both diameters are one plus the discrete maximum drawup at every time. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) :=
  by sorry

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
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) :=
  by sorry

end Palomar114
end BipolarUniversality
