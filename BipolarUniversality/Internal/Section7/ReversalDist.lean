module

public import BipolarUniversality.Internal.Section7.ReversalIso
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# Reversal, directed distances in the arrow-reversed quiver (packet S7-R, part 5)

If `φ : V ≃ W` reverses all arrows (`Hom x y ≃ Hom (φ y) (φ x)` for all `x y`), then directed paths
`a → b` in `V` correspond to directed paths `φ b → φ a` in `W` with the same length, so `ldp`, `sdp` and
`XDPKind.dist` satisfy `dist (φ b) (φ a) = dist a b`.  Consequently the same holds for a `RevIso`.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann Quiver

section Generic

variable {V W : Type*} [Quiver V] [Quiver W]

theorem exists_path_rev (φ : V → W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ y ⟶ φ x)))
    {a b : V} (p : Path a b) : ∃ q : Path (φ b) (φ a), q.length = p.length := by
  induction p with
  | nil => exact ⟨Path.nil, rfl⟩
  | cons p f ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨((H _ _).some f).toPath.comp q, ?_⟩
    simp [Path.length_comp, hq, Nat.add_comm]

theorem exists_path_of_rev (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ y ⟶ φ x)))
    {u v : W} (q : Path u v) :
    ∀ a b : V, φ a = v → φ b = u → ∃ p : Path a b, p.length = q.length := by
  induction q with
  | nil =>
    intro a b ha hb
    have : a = b := φ.injective (ha.trans hb.symm)
    subst this
    exact ⟨Path.nil, rfl⟩
  | @cons w v' q f ih =>
    intro a b ha hb
    obtain ⟨c, hc⟩ := φ.surjective w
    obtain ⟨p', hp'⟩ := ih c b hc hb
    subst hc
    subst ha
    refine ⟨(((H a c).some).symm f).toPath.comp p', ?_⟩
    simp [Path.length_comp, hp', Nat.add_comm]

theorem ldp_rev (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ y ⟶ φ x))) (a b : V) :
    DirectedDistances.ldp (φ b) (φ a) = DirectedDistances.ldp a b := by
  apply le_antisymm
  · apply iSup_le
    intro q
    obtain ⟨p, hp⟩ := exists_path_of_rev φ H q a b rfl rfl
    rw [← hp]
    exact DirectedDistances.length_le_ldp p
  · apply iSup_le
    intro p
    obtain ⟨q, hq⟩ := exists_path_rev φ H p
    rw [← hq]
    exact DirectedDistances.length_le_ldp q

theorem sdp_rev (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ y ⟶ φ x))) (a b : V) :
    DirectedDistances.sdp (φ b) (φ a) = DirectedDistances.sdp a b := by
  apply le_antisymm
  · apply le_iInf
    intro p
    obtain ⟨q, hq⟩ := exists_path_rev φ H p
    rw [← hq]
    exact DirectedDistances.sdp_le_length q
  · apply le_iInf
    intro q
    obtain ⟨p, hp⟩ := exists_path_of_rev φ H q a b rfl rfl
    rw [← hp]
    exact DirectedDistances.sdp_le_length p

theorem dist_rev (X : XDPKind) (φ : V ≃ W) (H : ∀ x y : V, Nonempty ((x ⟶ y) ≃ (φ y ⟶ φ x)))
    (a b : V) : X.dist (φ b) (φ a) = X.dist a b := by
  cases X with
  | ldp => exact ldp_rev φ H a b
  | sdp => simp only [XDPKind.dist, sdp_rev φ H a b]

end Generic

/-- Directed distances (LDP and SDP) in the arrow-reversed stage map are those of the original with
the arguments swapped. -/
theorem RevIso.dist_eq {s s' : KState} (R : RevIso s s') (X : XDPKind) (a b : StageVtx s) :
    X.dist (R.e b) (R.e a) = X.dist a b :=
  dist_rev X R.e R.hom a b

end BipolarUniversality.Section7.Reversal
