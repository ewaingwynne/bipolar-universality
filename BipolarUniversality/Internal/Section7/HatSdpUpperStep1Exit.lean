module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpExitPath

/-!
# Exit decomposition between two stages (Lemma 7.8, Step 1, packet S7-L8a)

A directed path of the stage `n` of the walk `ζ` that starts in the stage `k ≤ n` either stays in the stage `k`
(its endpoint is a vertex of the stage `k` and the path is a stage-`k` path of the same length), or there is a first
arrow `λ_i` with `i > k`; the tail of that arrow is a vertex `z` of the stage `k`, reached by a stage-`k` path
of length at most that of the prefix, and `z` is the tail of a future arrow (`SdpFutureTail ζ k z.1`).
`stage_exit_tail` specialises to paths ending at the tail of a future arrow of the stage `n`: in every case there
is a stage-`k` path to a tail of a future arrow of the stage `k`.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann Quiver

theorem stage_exit_path (ζ : ℕ → Step) {k n : ℕ} (hkn : k ≤ n) {x y : StageVtx (stageN ζ n)}
    (P : Quiver.Path x y) (x' : StageVtx (stageN ζ k)) (hx : x'.1 = x.1) :
    (∃ y' : StageVtx (stageN ζ k), y'.1 = y.1 ∧ ∃ Q : Quiver.Path x' y', Q.length = P.length) ∨
    (∃ (z : StageVtx (stageN ζ k)) (Q : Quiver.Path x' z), SdpFutureTail ζ k z.1 ∧
      Q.length ≤ P.length) := by
  induction P with
  | nil => exact Or.inl ⟨x', hx, Quiver.Path.nil, rfl⟩
  | @cons b c p e ih =>
    obtain ⟨he1, he2, he3, he4⟩ := e.2
    obtain ⟨i, hi, hlam⟩ := KState.present_is_lam ζ n e.1 he1 he2
    have hlen : (p.cons e).length = p.length + 1 := rfl
    rcases ih with ⟨y', hy', Q, hQ⟩ | ⟨z, Q, hz, hQ⟩
    · have htail : endId ζ i false = b.1 := by
        rw [endId_eq_edge_ends ζ hi false, hlam]
        simpa using he3
      by_cases hik : i ≤ k
      · have hhead : endId ζ i true = c.1 := by
          rw [endId_eq_edge_ends ζ hi true, hlam]
          simpa using he4
        obtain ⟨y'', hy'', ⟨f⟩⟩ := sdpExit_lift_cell ζ k hik (a := b.1) (b := c.1) htail hhead y' hy'
        exact Or.inl ⟨y'', hy'', Q.cons f, by simp [hQ, hlen]⟩
      · exact Or.inr ⟨y', Q, ⟨i, by omega, by rw [htail, hy']⟩, by omega⟩
    · exact Or.inr ⟨z, Q, hz, by omega⟩

/-- **Exit to the tail of a future arrow.**  A path of the stage `n` from a vertex of the stage `k ≤ n` to the
tail of a future arrow of the stage `n` gives a path of the stage `k`, of at most the same length, from the same
vertex to the tail of a future arrow of the stage `k`. -/
theorem stage_exit_tail (ζ : ℕ → Step) {k n : ℕ} (hkn : k ≤ n) {x y : StageVtx (stageN ζ n)}
    (P : Quiver.Path x y) (hy : SdpFutureTail ζ n y.1) (x' : StageVtx (stageN ζ k)) (hx : x'.1 = x.1) :
    ∃ (z : StageVtx (stageN ζ k)) (Q : Quiver.Path x' z), SdpFutureTail ζ k z.1 ∧
      Q.length ≤ P.length := by
  rcases stage_exit_path ζ hkn P x' hx with ⟨y', hy', Q, hQ⟩ | h
  · obtain ⟨t, ht, hty⟩ := hy
    exact ⟨y', Q, ⟨t, by omega, by rw [hy', hty]⟩, hQ.le⟩
  · exact h

end BipolarUniversality.Section7
