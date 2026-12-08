/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-!
# `IsLRHeadVtx`: lower boundary vertices to the right of the root edge

Corollary 1.13 third bullet, `paper.txt:L653-654`, PDF p. 11: "a vertex `y` on the lower boundary of `M_{0,n}`, lying
to the right of the root edge `λ_0` from `x_0` to `x_1`". The lower-right chain `LR` of the state starts with the root
edge and consists of present edges (frozen `KState.wf`); its heads are `x_1, x_2, …`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is the head of an edge of the lower-right boundary chain `LR` of `s`. -/
def IsLRHeadVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).head = v

end BipolarUniversality
