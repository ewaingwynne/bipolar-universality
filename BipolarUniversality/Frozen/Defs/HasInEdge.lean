/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-!
# `HasInEdge`: a vertex with an incoming non-missing edge

Corollary 1.13 second bullet, `paper.txt:L650-651`, PDF p. 11.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is the head of a present (non-missing) edge of `s`. -/
def HasInEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).head = v

end BipolarUniversality
