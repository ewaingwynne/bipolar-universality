module

public import BipolarUniversality.Internal.Section7.ReversalDist
public import BipolarUniversality.Internal.Section7.ReversalLaw
public import BipolarBusemann.Frozen.Infinite.shiftSeq

/-!
# Reversal, the stage maps `stageN ζ n` and `stage ξ 0 n` (packet S7-R, part 7)

The finite KMSW stage map `stageN ζ n` of the reversed-and-swapped step sequence
`revSeq n ζ j = (ζ (n - 1 - j)).swap` is the arrow-reversed copy of `stageN ζ n`
(`revIso_stageN`): a bijection of the vertices reversing all arrows with multiplicity, exchanging
the lower and upper boundaries, `HasOutEdge` and `HasInEdge`, and matching the root edges.  The
directed distances (`XDPKind.dist`, both LDP and SDP) are those of the original with swapped
arguments, and under `W.lawN` the reversed walk has the law `W.dual.lawN` (`lawN_map_revSeq`).
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann

theorem revW_range (ζ : ℕ → Step) (n : ℕ) :
    revW ((List.range n).map ζ) = (List.range n).map (revSeq n ζ) := by
  unfold revW
  rw [List.map_map, rev_map_range]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp [Function.comp, revSeq_eq_rev n ζ hj']

/-- The finite stage map of the reversed-and-swapped walk is the arrow-reversed copy of the finite
stage map `stageN ζ n`. -/
theorem revIso_stageN (ζ : ℕ → Step) (n : ℕ) :
    Nonempty (RevIso (stageN ζ n) (stageN (revSeq n ζ) n)) := by
  rw [stageN_eq_runSteps, stageN_eq_runSteps, ← revW_range]
  exact revIso_runSteps _

/-- The same for the stage `m_{0,n} = stage ξ 0 n` of a two-sided step sequence. -/
theorem revIso_stage (ξ : ℤ → Step) (n : ℕ) :
    Nonempty (RevIso (stage ξ 0 n) (stageN (revSeq n (shiftSeq ξ 0)) n)) :=
  revIso_stageN (shiftSeq ξ 0) n

/-- Directed distances (LDP and SDP) of the reversed stage map are those of `stageN ζ n` with
swapped arguments. -/
theorem dist_stageN_rev (ζ : ℕ → Step) (n : ℕ) :
    ∃ e : StageVtx (stageN ζ n) ≃ StageVtx (stageN (revSeq n ζ) n),
      ∀ (X : XDPKind) (a b : StageVtx (stageN ζ n)), X.dist (e b) (e a) = X.dist a b := by
  obtain ⟨R⟩ := revIso_stageN ζ n
  exact ⟨R.e, fun X a b => R.dist_eq X a b⟩

/-- Under `W.lawN` the reversed and swapped step sequence has the law `W.dual.lawN`. -/
theorem lawN_rev_stage (W : Weights) (n : ℕ) :
    W.lawN.map (revSeq n) = W.dual.lawN :=
  lawN_map_revSeq W n

end BipolarUniversality.Section7.Reversal
