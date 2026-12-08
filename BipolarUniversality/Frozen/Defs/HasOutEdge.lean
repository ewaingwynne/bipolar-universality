/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-!
# `HasOutEdge`: a vertex with an outgoing non-missing edge

Corollary 1.13 first bullet, `paper.txt:L647-648`, PDF p. 11.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `v` is the tail of a present (non-missing) edge of `s`. -/
def HasOutEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = v

end BipolarUniversality
