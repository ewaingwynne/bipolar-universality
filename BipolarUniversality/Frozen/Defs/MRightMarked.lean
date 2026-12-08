/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# `MRightMarked`: maps of `M_r` with a marked left boundary vertex

Definition 7.2, `paper.txt:L4739-4746`, PDF p. 75: pairs `(m, z)` with `m ∈ M_r` and `z` a vertex on the left
boundary of `m`. The left boundary of `m ∈ M_{n,ℓ,r}` is a directed path with `ℓ` edges, so `z` is determined by its
distance `j ∈ [0, ℓ]` from the sink along the left boundary; the pair is recorded as `(m, j)`. (Rooted
bipolar-oriented maps have no nontrivial automorphisms, so pairs up to isomorphism are exactly these.)
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Pairs `(m, j)`: `m ∈ M_{n,ℓ,r}` and `j ∈ [0, ℓ]`, the distance along the left boundary from the marked vertex
`z` to the sink of `m`. -/
def MRightMarked (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r × Fin (ℓ + 1)

end BipolarUniversality
