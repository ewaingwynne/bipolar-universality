/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt

/-!
# Generic entry decomposition of `XDP` (packet P3, part 2)

Generic in `[Quiver V]`.  `SubQ V P` is the sub-quiver of `V` (same vertices, carrier name explicit)
with the arrows satisfying `P`.  If every directed path `a ⇝ w` of `V` splits, at a vertex of the finite
set `U`, into a path of `SubQ V P` from `a` followed by an arbitrary path, then
`XDP_V(a, w) = opt_{c ∈ U} [ XDP_{SubQ V P}(a, c) + XDP_V(c, w) ]`
(`dist_eq_entryOpt`; `opt = max` for LDP and `min` for SDP; values in `WithBot ℕ∞` as for
`XDPKind.dist`).  No decomposition hypothesis is needed for the inequality `≥` (LDP) / `≤` (SDP).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open Quiver BipolarBusemann

universe u v

/-- The sub-quiver of `V` of the arrows satisfying `P` (a synonym of the vertex type `V`). -/
def SubQ (V : Type u) [Quiver.{v} V] (_P : ∀ a b : V, (a ⟶ b) → Prop) : Type u := V

instance instQuiverSubQ (V : Type u) [Quiver.{v} V] (P : ∀ a b : V, (a ⟶ b) → Prop) :
    Quiver.{v} (SubQ V P) where
  Hom a b := {e : @Quiver.Hom V _ a b // P a b e}

variable {V : Type u} [Quiver.{v} V] {P : ∀ a b : V, (a ⟶ b) → Prop}

/-- A path of the sub-quiver is a path of `V`. -/
def SubQ.toPath {a b : SubQ V P} : Path a b → Path (V := V) a b
  | .nil => .nil
  | .cons p e => (SubQ.toPath p).cons e.1

theorem SubQ.length_toPath {a b : SubQ V P} (p : Path a b) : (SubQ.toPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [SubQ.toPath, Quiver.Path.length, ih]

/-- `opt = max` (LDP) / `min` (SDP) over a finite set of vertices. -/
def entryOpt (X : XDPKind) (U : Finset V) (f : V → WithBot ℕ∞) : WithBot ℕ∞ :=
  match X with
  | .ldp => U.sup f
  | .sdp => U.inf f

theorem iSup_len_add_le {α β γ : Type*} (l1 : α → ℕ) (l2 : β → ℕ) (l : γ → ℕ) (F : α → β → γ)
    (hF : ∀ x y, l (F x y) = l1 x + l2 y) :
    ((⨆ x, (((l1 x : ℕ) : ℕ∞) : WithBot ℕ∞)) + ⨆ y, (((l2 y : ℕ) : ℕ∞) : WithBot ℕ∞)) ≤
      ⨆ z, (((l z : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  by_cases h1 : Nonempty α
  · by_cases h2 : Nonempty β
    · rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_iSup (OrderTop.bddAbove _),
        ← WithBot.coe_add]
      have : Nonempty γ := ⟨F h1.some h2.some⟩
      rw [← WithBot.coe_iSup (OrderTop.bddAbove _), WithBot.coe_le_coe]
      refine ENat.iSup_add_iSup_le fun x y => ?_
      refine le_iSup_of_le (F x y) ?_
      rw [hF]; simp
    · rw [not_nonempty_iff] at h2
      simp
  · rw [not_nonempty_iff] at h1
    simp

theorem sum_le_iInf_len {α β γ : Type*} (l1 : α → ℕ) (l2 : β → ℕ) (l : γ → ℕ) (F : α → β → γ)
    (hF : ∀ x y, l (F x y) = l1 x + l2 y) :
    (⨅ z, ((l z : ℕ) : ℕ∞)) ≤ (⨅ x, ((l1 x : ℕ) : ℕ∞)) + ⨅ y, ((l2 y : ℕ) : ℕ∞) := by
  rw [ENat.iInf_add]
  refine le_iInf fun x => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun y => ?_
  refine iInf_le_of_le (F x y) ?_
  rw [hF]; simp

variable (P) in
theorem dist_entry_ge (X : XDPKind) (U : Finset V) (a w : V) :
    (match X with
      | .ldp => entryOpt X U (fun c => XDPKind.dist (V := SubQ V P) X a c +
          XDPKind.dist (V := V) X c w) ≤ XDPKind.dist (V := V) X a w
      | .sdp => XDPKind.dist (V := V) X a w ≤ entryOpt X U (fun c =>
          XDPKind.dist (V := SubQ V P) X a c + XDPKind.dist (V := V) X c w)) := by
  cases X with
  | ldp =>
    simp only [entryOpt]
    refine Finset.sup_le fun c _ => ?_
    simp only [XDPKind.dist, DirectedDistances.ldp]
    exact iSup_len_add_le (fun p : Path (V := SubQ V P) a c => p.length)
      (fun q : Path c w => q.length) (fun r : Path a w => r.length)
      (fun p q => (SubQ.toPath (P := P) p).comp q)
      (fun p q => by rw [Quiver.Path.length_comp]; exact congrArg (· + q.length) (SubQ.length_toPath p))
  | sdp =>
    simp only [entryOpt]
    refine Finset.le_inf fun c _ => ?_
    simp only [XDPKind.dist, DirectedDistances.sdp]
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    exact sum_le_iInf_len (fun p : Path (V := SubQ V P) a c => p.length)
      (fun q : Path c w => q.length) (fun r : Path a w => r.length)
      (fun p q => (SubQ.toPath (P := P) p).comp q)
      (fun p q => by rw [Quiver.Path.length_comp]; exact congrArg (· + q.length) (SubQ.length_toPath p))

/-- **Entry decomposition.**  If every directed path `a ⇝ w` in `V` is a path of `SubQ V P` from `a` to a
vertex `c ∈ U` followed by a path `c ⇝ w` of `V` (lengths add), then
`XDP_V(a, w) = opt_{c ∈ U} [XDP_{SubQ V P}(a, c) + XDP_V(c, w)]`. -/
theorem dist_eq_entryOpt (X : XDPKind) (U : Finset V) {a w : V}
    (H : ∀ r : Path a w, ∃ c ∈ U, ∃ (p : Path (V := SubQ V P) a c) (q : Path c w),
      r.length = p.length + q.length) :
    XDPKind.dist (V := V) X a w = entryOpt X U (fun c =>
      XDPKind.dist (V := SubQ V P) X a c + XDPKind.dist (V := V) X c w) := by
  have hge := dist_entry_ge P X U a w
  cases X with
  | ldp =>
    simp only at hge
    refine le_antisymm ?_ hge
    simp only [XDPKind.dist, DirectedDistances.ldp, entryOpt]
    refine iSup_le fun r => ?_
    obtain ⟨c, hc, p, q, hr⟩ := H r
    refine le_trans ?_ (Finset.le_sup (f := fun c : V => (⨆ p : Path (V := SubQ V P) a c,
      (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞)) + ⨆ q : Path c w, (((q.length : ℕ) : ℕ∞) : WithBot ℕ∞)) hc)
    rw [hr]
    push_cast
    exact add_le_add (le_iSup (fun p : Path (V := SubQ V P) a c =>
      (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞)) p) (le_iSup (fun q : Path c w =>
      (((q.length : ℕ) : ℕ∞) : WithBot ℕ∞)) q)
  | sdp =>
    simp only at hge
    refine le_antisymm hge ?_
    simp only [XDPKind.dist, DirectedDistances.sdp, entryOpt]
    by_cases hne : Nonempty (Path a w)
    · obtain ⟨r0, hr0⟩ := ENat.exists_eq_iInf (fun r : Path a w => ((r.length : ℕ) : ℕ∞))
      rw [← hr0]
      obtain ⟨c, hc, p, q, hr⟩ := H r0
      refine le_trans (Finset.inf_le (f := fun c : V => (((⨅ p : Path (V := SubQ V P) a c,
        ((p.length : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞)) + (((⨅ q : Path c w,
        ((q.length : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞))) hc) ?_
      rw [hr, Nat.cast_add, WithBot.coe_add]
      exact add_le_add (WithBot.coe_le_coe.mpr (iInf_le (fun p : Path (V := SubQ V P) a c =>
        ((p.length : ℕ) : ℕ∞)) p)) (WithBot.coe_le_coe.mpr (iInf_le (fun q : Path c w =>
        ((q.length : ℕ) : ℕ∞)) q))
    · rw [not_nonempty_iff] at hne
      simp

end BipolarUniversality.FuncEq
end
