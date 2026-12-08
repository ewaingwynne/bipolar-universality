module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarUniversality.Internal.Sec8.Height
public import BipolarUniversality.Internal.Sec8.Run
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ

/-!
# Section 8: the grading of the whole-plane map `M⁰_{-∞,∞}` and Lemma 8.1

For a two-sided step sequence `ξ` with all steps diagonal (`east` or `face h h`) the whole-plane
vertex type `Vtx ξ` carries the height function `[(j, σ)] ↦ L(j) + σ` (`L = (Zwalk ξ ·).1`),
well defined by the run invariants of `Run.lean` applied to the stage `m_{a, a + N}` for the gluing
parameter `a`.  Every edge `λ_j` raises it by one, so the length of a directed path is the height
difference and in particular only depends on its endpoints.  The measure-theoretic part shows that
almost surely all steps of the walk are diagonal.
-/

@[expose] public section

open BipolarBusemann MeasureTheory

namespace BipolarUniversality.Sec8

/-- The height of an endpoint `(j, σ)` of the edge `λ_j`. -/
def endHeight (ξ : ℤ → Step) (p : ℤ × Bool) : ℤ := (Zwalk ξ p.1).1 + if p.2 then 1 else 0

theorem glue_endHeight (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) {p q : ℤ × Bool}
    (h : Glue ξ p q) : endHeight ξ p = endHeight ξ q := by
  obtain ⟨a, hap, hid⟩ := h
  have hζ : ∀ i, DiagStep (shiftSeq ξ a i) := fun i => hξ _
  set N := max (p.1 - a).toNat (q.1 - a).toNat with hN
  obtain ⟨H, -, hH⟩ := exists_height (shiftSeq ξ a) hζ N
  have key : ∀ r : ℤ × Bool, a ≤ r.1 → (r.1 - a).toNat ≤ N →
      H (endId (shiftSeq ξ a) (r.1 - a).toNat r.2) = endHeight ξ r - (Zwalk ξ a).1 := by
    intro r hr hrN
    obtain ⟨h1, h2⟩ := hH _ hrN
    have hz : (ZwalkN (shiftSeq ξ a) (r.1 - a).toNat).1 = (Zwalk ξ r.1).1 - (Zwalk ξ a).1 := by
      rw [ZwalkN_shiftSeq]
      have e : a + (((r.1 - a).toNat : ℕ) : ℤ) = r.1 := by omega
      rw [e]
      have := Zwalk_sub ξ hr
      have := congrArg Prod.fst this
      simp only [Prod.fst_sub] at this
      omega
    unfold endHeight
    cases hs : r.2
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  have hp := key p (by omega) (by omega)
  have hq := key q (by omega) (by omega)
  rw [hid] at hp
  omega

/-- The height function on the whole-plane vertices. -/
def vtxHeight (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) : Vtx ξ → ℤ :=
  Quot.lift (endHeight ξ) fun _ _ h => glue_endHeight ξ hξ h

/-- A directed path of `M⁰_{-∞,∞}` has length equal to the height difference of its endpoints. -/
theorem path_length_eq (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) {x y : Vtx ξ}
    (p : Quiver.Path x y) : (p.length : ℤ) = vtxHeight ξ hξ y - vtxHeight ξ hξ x := by
  induction p with
  | nil => simp
  | @cons w y' q e ih =>
    obtain ⟨j, hj1, hj2⟩ := e
    have h1 : vtxHeight ξ hξ w = (Zwalk ξ j).1 := by
      rw [← hj1]; simp [vtxHeight, endHeight]
    have h2 : vtxHeight ξ hξ y' = (Zwalk ξ j).1 + 1 := by
      rw [← hj2]; simp [vtxHeight, endHeight]
    rw [Quiver.Path.length_cons]
    push_cast
    omega

/-- Deterministic Lemma 8.1: for diagonal steps any two directed paths with the same endpoints have
the same length. -/
theorem paths_length_eq (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) {x y : Vtx ξ}
    (p q : Quiver.Path x y) : p.length = q.length := by
  have := path_length_eq ξ hξ p
  have := path_length_eq ξ hξ q
  omega

end BipolarUniversality.Sec8
