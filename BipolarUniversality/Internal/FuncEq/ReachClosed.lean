/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Frozen.Busemann.BusemannExists

/-!
# One-sided, reach-closed comparison of quivers (packet P2, generic part)

`QEmb` (fully faithful, full image) does not apply to the inclusions of `M_{τ,∞}` or `M_{1,∞}` into
`M_{0,∞}` (design review F2).  Here `f : V → W` is an injective map such that arrows of `V` give
arrows of `W` (`map`) and such that, *starting from `a`*, every arrow of `W` leaving the image of a
vertex reachable from `a` comes from an arrow of `V` (`closed`).  Then directed paths from `f a` are
exactly the images of directed paths from `a`, so path lengths, `XDPKind.dist`, `XDPKind.fin?` agree
(`ReachClosedFrom.dist_eq`, `fin_eq`), and the property propagates to every vertex reachable
from `a` (`ReachClosedFrom.of_reach`).  Everything is generic in `[Quiver V] [Quiver W]`.

No transport of `IsBusemann` is claimed (design review F2): the uniqueness argument only needs the
target sequence to be admissible in the smaller quiver, see `ReachClosedFrom.admissible_of_map`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open Quiver BipolarBusemann

/-- `f : V → W` is injective, sends arrows to arrows, and every arrow of `W` leaving `f b`, for `b`
reachable from `a`, is the image of an arrow of `V` leaving `b` (so `f a`-reachable part of `W` is the
image of the `a`-reachable part of `V`). -/
structure ReachClosedFrom {V W : Type*} [Quiver V] [Quiver W] (f : V → W) (a : V) : Prop where
  inj : Function.Injective f
  map : ∀ x y : V, Nonempty (x ⟶ y) → Nonempty (f x ⟶ f y)
  closed : ∀ b : V, Nonempty (Path a b) → ∀ d : W, Nonempty (f b ⟶ d) →
    ∃ y : V, f y = d ∧ Nonempty (b ⟶ y)

variable {V W : Type*} [Quiver V] [Quiver W] {f : V → W} {a : V} {u : ℤ → V}

/-- A path in `V` maps to a path in `W` of the same length, as soon as arrows map to arrows. -/
theorem exists_mapPath_of_arrows (hmap : ∀ x y : V, Nonempty (x ⟶ y) → Nonempty (f x ⟶ f y))
    {x y : V} (p : Path x y) : ∃ q : Path (f x) (f y), q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons c d p e ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨e'⟩ := hmap _ _ ⟨e⟩
    exact ⟨q.cons e', by simp [Quiver.Path.length, hq]⟩

namespace ReachClosedFrom

theorem exists_mapPath (h : ReachClosedFrom f a) {x y : V} (p : Path x y) :
    ∃ q : Path (f x) (f y), q.length = p.length :=
  exists_mapPath_of_arrows h.map p

/-- Every path from `f a` is the image of a path from `a` of the same length. -/
theorem lift_path (h : ReachClosedFrom f a) {w : W} (q : Path (f a) w) :
    ∃ (b : V) (_ : f b = w) (p : Path a b), p.length = q.length := by
  induction q with
  | nil => exact ⟨a, rfl, .nil, rfl⟩
  | @cons c d q x ih =>
    obtain ⟨b, hb, p, hp⟩ := ih
    subst hb
    obtain ⟨y, hy, ⟨e⟩⟩ := h.closed b ⟨p⟩ d ⟨x⟩
    subst hy
    exact ⟨y, rfl, p.cons e, by simp [Quiver.Path.length, hp]⟩

/-- Path lengths from `f a` to `f b` and from `a` to `b` agree. -/
theorem exists_path_iff (h : ReachClosedFrom f a) (b : V) (n : ℕ) :
    (∃ p : Path (f a) (f b), p.length = n) ↔ ∃ p : Path a b, p.length = n := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨b', hb', p, hp⟩ := h.lift_path q
    obtain rfl := h.inj hb'
    exact ⟨p, by rw [hp, hq]⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq⟩ := h.exists_mapPath p
    exact ⟨q, by rw [hq, hp]⟩

theorem nonempty_path_iff (h : ReachClosedFrom f a) (b : V) :
    Nonempty (Path (f a) (f b)) ↔ Nonempty (Path a b) :=
  ⟨fun ⟨q⟩ => by
    obtain ⟨p, _⟩ := (h.exists_path_iff b q.length).1 ⟨q, rfl⟩
    exact ⟨p⟩, fun ⟨p⟩ => by
    obtain ⟨q, _⟩ := h.exists_mapPath p
    exact ⟨q⟩⟩

/-- Every vertex of `W` reachable from `f a` is in the image of `f`. -/
theorem mem_range_of_path (h : ReachClosedFrom f a) {w : W} (q : Path (f a) w) :
    w ∈ Set.range f := by
  obtain ⟨b, hb, -⟩ := h.lift_path q
  exact ⟨b, hb⟩

/-- Reach-closedness propagates to every vertex reachable from the base point. -/
theorem of_reach (h : ReachClosedFrom f a) {b : V} (hab : Nonempty (Path a b)) :
    ReachClosedFrom f b where
  inj := h.inj
  map := h.map
  closed c hc d hd := by
    obtain ⟨p⟩ := hab
    obtain ⟨p'⟩ := hc
    exact h.closed c ⟨p.comp p'⟩ d hd

/-- `ldp` and `sdp` from `f a` and from `a` agree: both are determined by the set of path lengths. -/
theorem dist_eq (h : ReachClosedFrom f a) (X : XDPKind) (b : V) :
    XDPKind.dist (V := W) X (f a) (f b) = XDPKind.dist (V := V) X a b := by
  cases X with
  | ldp =>
    simp only [XDPKind.dist, DirectedDistances.ldp]
    apply le_antisymm
    · refine iSup_le fun q => ?_
      obtain ⟨p, hp⟩ := (h.exists_path_iff b q.length).1 ⟨q, rfl⟩
      exact le_iSup_of_le p (by rw [hp])
    · refine iSup_le fun p => ?_
      obtain ⟨q, hq⟩ := h.exists_mapPath p
      exact le_iSup_of_le q (by rw [hq])
  | sdp =>
    simp only [XDPKind.dist, DirectedDistances.sdp]
    congr 1
    apply le_antisymm
    · refine le_iInf fun p => ?_
      obtain ⟨q, hq⟩ := h.exists_mapPath p
      exact iInf_le_of_le q (by rw [hq])
    · refine le_iInf fun q => ?_
      obtain ⟨p, hp⟩ := (h.exists_path_iff b q.length).1 ⟨q, rfl⟩
      exact iInf_le_of_le p (by rw [hp])

theorem fin_eq (h : ReachClosedFrom f a) (X : XDPKind) (b : V) :
    XDPKind.fin? (V := W) X (f a) (f b) = XDPKind.fin? (V := V) X a b := by
  unfold XDPKind.fin?
  rw [h.dist_eq]

/-- The same for all starting points reachable from `a`. -/
theorem dist_eq_of_reach (h : ReachClosedFrom f a) (X : XDPKind) {b : V}
    (hab : Nonempty (Path a b)) (c : V) :
    XDPKind.dist (V := W) X (f b) (f c) = XDPKind.dist (V := V) X b c :=
  (h.of_reach hab).dist_eq X c

theorem fin_eq_of_reach (h : ReachClosedFrom f a) (X : XDPKind) {b : V}
    (hab : Nonempty (Path a b)) (c : V) :
    XDPKind.fin? (V := W) X (f b) (f c) = XDPKind.fin? (V := V) X b c :=
  (h.of_reach hab).fin_eq X c

/-- Admissible sequences of `V` map to admissible sequences of `W`. -/
theorem admissible_map (hinj : Function.Injective f) {K : Set ℤ} {w : ℕ+ → V}
    (h : ∀ k ∈ K, ReachClosedFrom f (u k)) (hadm : Admissible (V := V) K u w) :
    Admissible (V := W) K (fun k => f (u k)) (fun j => f (w j)) :=
  ⟨hinj.comp hadm.1, fun k hk => (hadm.2 k hk).mono fun j hj =>
    ((h k hk).nonempty_path_iff (w j)).2 hj⟩

/-- **Admissibility lifts** (the form needed by `busAlong_eq_of_isBusemann`): if `f ∘ w` is an
admissible sequence for `f ∘ u` in `W`, and every `u k`, `k ∈ K`, is a reach-closed base point, then
`w` is admissible for `u` in `V`. -/
theorem admissible_of_map {K : Set ℤ} {w : ℕ+ → V}
    (h : ∀ k ∈ K, ReachClosedFrom f (u k))
    (hadm : Admissible (V := W) K (fun k => f (u k)) (fun j => f (w j))) :
    Admissible (V := V) K u w :=
  ⟨fun i j hij => hadm.1 (by simp only [hij]), fun k hk => (hadm.2 k hk).mono fun j hj =>
    ((h k hk).nonempty_path_iff (w j)).1 hj⟩

end ReachClosedFrom

end BipolarUniversality.FuncEq

end
