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
import BipolarUniversality.Internal.Anchors.cor_1_12

/-!
# Corollary 1.12 (LDP diameter of the size-`n` KMSW cell)

`paper.txt:L632-637`, PDF p. 11, (1.23): for each `δ ∈ (0,1)` there is `C = C(δ) > 1` such that for each `n ≥ 1`, with
probability at least `1 - δ`, `C⁻¹ n^{1/d_L} ≤ sup {LDP_{M_{0,n}}(x,y) : x, y ∈ V(M_{0,n})} ≤ C n^{1/d_L}`, where
`LDP = -∞` without a directed path. `M_{0,n}` is the frozen `stage ξ 0 n` with the quiver of present edges. Since
`LDP` is integer valued (or `±∞`), `a ≤ sup` iff some pair has `⌈a⌉ ≤ LDP`, and `sup ≤ b` iff every pair has
`LDP ≤ ⌊b⌋`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Corollary 1.12. -/
theorem cor_1_12 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.cor_1_12 W δ hδ hδ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
