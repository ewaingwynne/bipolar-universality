/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx

/-!
# `diamL`: the LDP diameter of a KMSW stage map

Proposition 1.14, `paper.txt:L914-931`, PDF p. 15: `diam_L(M) = sup_{x,y ∈ V(M)} LDP_M(x,y)` with `LDP = -∞` when there
is no directed path (the frozen `XDPKind.ldp.dist`, valued in `WithBot ℕ∞`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `diam_L`: the supremum of `LDP(x,y)` over all pairs of vertices of the stage map. -/
noncomputable def diamL (s : KState) : WithBot ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, XDPKind.ldp.dist x y

end BipolarUniversality
