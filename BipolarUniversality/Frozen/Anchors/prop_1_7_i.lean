/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
import BipolarUniversality.Internal.Anchors.prop_1_7_i

/-!
# Proposition 1.7 (i): independent increments

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_i`).  For every measurable version `X` of the Busemann function of Proposition 1.5, the increments `{𝒳(k) - 𝒳(k-1)}_{k ∈ ℤ}` are independent.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (i) ([BGW26a, Theorem 1.7 (i)]): independent increments. -/
theorem prop_1_7_i (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_1_7_i W xdp X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
