/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarUniversality.Frozen.Defs.StageVtx

/-! # The directed edges of a KMSW stage map

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The quiver of present (non-missing) directed edges of a KMSW state (`tail → head`). -/
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}

end BipolarUniversality
