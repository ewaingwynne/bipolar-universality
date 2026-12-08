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
import BipolarUniversality.Internal.Anchors.prop_4_2_exists_z

/-!
# Proposition 4.2, existence of the Busemann function `𝒴_{-1}`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_exists_z`).  Almost surely the vertices `z_k`, `k ≥ 0`, of the leftmost directed path `β_{-1}^V` from `x_{-1}` exist and the Busemann function `𝒴_{-1} : ℤ≥0 → ℤ` of `M_{0,∞}` along `{z_k}_{k ≥ 0}` exists in the sense of Definition 4.1; moreover it has a measurable version (strengthening of the printed statement, as in the dependency).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2, existence part for `𝒴_{-1}`: almost surely the Busemann function of `M_{0,∞}` along `{z_k}_{k ≥ 0}`
exists (Definition 4.1 with `K = ℤ≥0`), and it has a measurable version. -/
theorem prop_4_2_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_2_exists_z W xdp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
