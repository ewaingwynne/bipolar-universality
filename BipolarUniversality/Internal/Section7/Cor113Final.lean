module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor113
public import BipolarUniversality.Internal.Section7.CellSdpUpper
public import BipolarUniversality.Internal.Section7.CellSdpDict

/-!
# Corollary 1.13: the unconditional proof (packet S7-G2)

`cellSdpUpper1` is the SDP upper bound for bullet 1 (all weights, all `δ > 0`): the conditional
`cellSdpUpper1_of_dict` with the almost sure boundary dictionary `ae_sdpDict`.  `cor_1_13_proof` is the
statement of the frozen `cor_1_13` (copied verbatim), proved by `cor_1_13_of_cellSdpUpper1`.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **SDP upper bound, bullet 1 of Corollary 1.13** (unconditional). -/
theorem cellSdpUpper1 (W : Weights) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ / 3 ≤ W.lawZ.real {ξ : ℤ → Step |
        ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} :=
  cellSdpUpper1_of_dict W δ hδ (ae_sdpDict W)

/-- Corollary 1.13. -/
theorem cor_1_13_proof (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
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
  cor_1_13_of_cellSdpUpper1 cellSdpUpper1 W δ hδ hδ1

end BipolarUniversality.Section7
