/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge
public import BipolarUniversality.Frozen.Defs.IsLRHeadVtx
import BipolarUniversality.Internal.Anchors.cor_1_13

/-!
# Corollary 1.13 (SDP across the size-`n` KMSW cell)

`paper.txt:L644-654`, PDF p. 11: for each `δ ∈ (0,1)` there is `C = C(δ) > 1` such that for each `n ≥ 1`, with
probability at least `1 - δ`, all three bullets hold: (1) every lower-boundary vertex `x` with an outgoing non-missing
edge has an upper-boundary `y` with `SDP(x,y) ≤ C n^{1/d_S}`; (2) every upper-boundary vertex `y` with an incoming
non-missing edge has a lower-boundary `x` with `SDP(x,y) ≤ C n^{1/d_S}`; (3) some lower-boundary vertex `y` to the right
of the root edge `λ_0 = (x_0 → x_1)` has `SDP(x_0,y) ≥ C⁻¹ n^{1/d_S}`. Boundaries per Definition 3.2 (`LL ∪ LR`,
`UL ∪ UR`); `x_0` is the tail of the root edge (edge record `0`); `SDP = ∞` without a path. The joint form (one `C`
for the conjunction) is AUTO-12.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Corollary 1.13. -/
theorem cor_1_13 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.cor_1_13 W δ hδ hδ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
