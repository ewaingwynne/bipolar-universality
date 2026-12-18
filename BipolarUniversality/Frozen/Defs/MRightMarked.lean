/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Mnlr

/-! # `MRightMarked`: maps of `M_r` with a marked left boundary vertex

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Pairs `(m, j)`: `m ∈ M_{n,ℓ,r}` and `j ∈ [0, ℓ]`, the distance along the left boundary from the marked vertex
`z` to the sink of `m`. -/
def MRightMarked (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r × Fin (ℓ + 1)

end BipolarUniversality
