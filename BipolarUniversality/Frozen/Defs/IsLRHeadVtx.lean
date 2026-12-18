/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-! # `IsLRHeadVtx`: lower boundary vertices to the right of the root edge

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is the head of an edge of the lower-right boundary chain `LR` of `s`. -/
def IsLRHeadVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).head = v

end BipolarUniversality
