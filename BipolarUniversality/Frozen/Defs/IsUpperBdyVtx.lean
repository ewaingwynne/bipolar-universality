/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-! # `IsUpperBdyVtx`: vertices of the upper boundary of `M_{0,n}`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is an endpoint of an edge of the upper boundary chains `UL ∪ UR` of the state `s`. -/
def IsUpperBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.UL ++ s.UR, (s.edge e).tail = v ∨ (s.edge e).head = v

end BipolarUniversality
