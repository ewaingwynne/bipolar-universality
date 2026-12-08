/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-!
# `IsUpperBdyVtx`: vertices of the upper boundary of `M_{0,n}`

`paper.txt:L638-642`, PDF p. 11 and Definition 3.2: the upper boundary of `M_{0,n}` is the union `UL ∪ UR` of the
boundary chains of the state (the Definition 3.2 reading; the ruling on this reading is in the author packet). A vertex
is on it if it is an endpoint of one of these edges (missing or not).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is an endpoint of an edge of the upper boundary chains `UL ∪ UR` of the state `s`. -/
def IsUpperBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.UL ++ s.UR, (s.edge e).tail = v ∨ (s.edge e).head = v

end BipolarUniversality
