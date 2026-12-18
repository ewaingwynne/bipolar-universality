/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-! # `StageVtx`: the vertices of a KMSW stage map

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The vertices `V(M)` of the map encoded by a KMSW state `s`: the ids `v < s.nv`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}

end BipolarUniversality
