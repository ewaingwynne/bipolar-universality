/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarUniversality.Frozen.Defs.StageVtx

/-!
# The directed edges of a KMSW stage map

Definition 3.1, 3.3, `paper.txt:L614-631`, PDF p. 11: missing edges are not edges of `M_{0,n}`, so the quiver has one
arrow `tail → head` for each present (non-missing) edge record of the state. Directed paths and `LDP`/`SDP` of
`M_{0,n}` are those of this quiver (`XDPKind.dist`).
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
