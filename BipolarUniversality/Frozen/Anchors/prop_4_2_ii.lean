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
import BipolarUniversality.Internal.Anchors.prop_4_2_ii

/-!
# Proposition 4.2 (ii): stationary increments of `𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_ii`).  The increments `{𝒴(k) - 𝒴(k-1)}_{k ≥ 1}` all have the same distribution.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (ii) ([BGW26a, Proposition 1.8 (ii)]): the increments of `𝒴` are identically distributed. -/
theorem prop_4_2_ii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_2_ii W xdp Y hY hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
