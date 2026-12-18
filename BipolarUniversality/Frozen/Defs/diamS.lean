/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx

/-! # `diamS`: the SDP diameter of a KMSW stage map

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `diam_S`: the supremum of the finite values `SDP(x,y)` over pairs of vertices of the stage map. -/
noncomputable def diamS (s : KState) : ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, ⨆ _ : XDPKind.sdp.dist x y ≠ ⊤, (XDPKind.sdp.dist x y).unbotD 0

end BipolarUniversality
