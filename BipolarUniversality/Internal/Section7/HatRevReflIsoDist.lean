module

public import Mathlib
public import BipolarUniversality.Internal.Section7.ReversalDist

/-!
# Directed distances under an isomorphism of quivers

If `φ : V ≃ W` satisfies `(x ⟶ y) ≃ (φ x ⟶ φ y)` for all `x y`, then `ldp`, `sdp` and `XDPKind.dist` are
preserved: `dist (φ a) (φ b) = dist a b`.  (The covariant companion of `Reversal.dist_rev`.)
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann Quiver

section Generic

variable {V W : Type*} [Quiver V] [Quiver W]

theorem exists_path_iso (φ : V → W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ x ⟶ φ y)))
    {a b : V} (p : Path a b) : ∃ q : Path (φ a) (φ b), q.length = p.length := by
  induction p with
  | nil => exact ⟨Path.nil, rfl⟩
  | cons p f ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q.cons ((H _ _).some f), by simp [hq]⟩

theorem exists_path_of_iso (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ x ⟶ φ y)))
    {u v : W} (q : Path u v) :
    ∀ a b : V, φ a = u → φ b = v → ∃ p : Path a b, p.length = q.length := by
  induction q with
  | nil =>
    intro a b ha hb
    have : a = b := φ.injective (ha.trans hb.symm)
    subst this
    exact ⟨Path.nil, rfl⟩
  | @cons w v' q f ih =>
    intro a b ha hb
    obtain ⟨c, hc⟩ := φ.surjective w
    obtain ⟨p', hp'⟩ := ih a c ha hc
    subst hc
    subst hb
    exact ⟨p'.cons (((H c b).some).symm f), by simp [hp']⟩

theorem ldp_iso (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ x ⟶ φ y))) (a b : V) :
    DirectedDistances.ldp (φ a) (φ b) = DirectedDistances.ldp a b := by
  apply le_antisymm
  · apply iSup_le
    intro q
    obtain ⟨p, hp⟩ := exists_path_of_iso φ H q a b rfl rfl
    rw [← hp]
    exact DirectedDistances.length_le_ldp p
  · apply iSup_le
    intro p
    obtain ⟨q, hq⟩ := exists_path_iso φ H p
    rw [← hq]
    exact DirectedDistances.length_le_ldp q

theorem sdp_iso (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ x ⟶ φ y))) (a b : V) :
    DirectedDistances.sdp (φ a) (φ b) = DirectedDistances.sdp a b := by
  apply le_antisymm
  · apply le_iInf
    intro p
    obtain ⟨q, hq⟩ := exists_path_iso φ H p
    rw [← hq]
    exact DirectedDistances.sdp_le_length q
  · apply le_iInf
    intro q
    obtain ⟨p, hp⟩ := exists_path_of_iso φ H q a b rfl rfl
    rw [← hp]
    exact DirectedDistances.sdp_le_length p

theorem dist_iso (X : XDPKind) (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ x ⟶ φ y)))
    (a b : V) : X.dist (φ a) (φ b) = X.dist a b := by
  cases X with
  | ldp => exact ldp_iso φ H a b
  | sdp => simp only [XDPKind.dist, sdp_iso φ H a b]

end Generic

end BipolarUniversality.Section7

end
