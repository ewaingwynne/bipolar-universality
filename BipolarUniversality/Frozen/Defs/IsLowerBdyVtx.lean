/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-! # `IsLowerBdyVtx`: vertices of the lower boundary of `M_{0,n}`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is an endpoint of an edge of the lower boundary chains `LL ∪ LR` of the state `s`. -/
def IsLowerBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LL ++ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v

end BipolarUniversality
