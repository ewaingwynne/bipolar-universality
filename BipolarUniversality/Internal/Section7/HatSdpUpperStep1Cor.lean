module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpUpper
public import BipolarUniversality.Internal.Section7.CellSdpDict

/-!
# Corollary 1.13, bullet 1, with future-tail witnesses (Lemma 7.8, Step 1, packet S7-L8a)

`cellSdpUpper1_tail` is the unconditional form of `cellSdpUpper1_tail_of_dict` (`CellSdpUpper.lean`), obtained
from the almost sure boundary dictionary `ae_sdpDict`: the upper-boundary witness `y` is moreover the tail of a
future arrow (`SdpFutureTail (shiftSeq ξ 0) n y.1`), and the high-probability event is a measurable set `G`
together with an almost sure inclusion.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Internal.LocalLimit.Exhaust BipolarUniversality.Thm16
open BipolarUniversality.FuncEq

/-- **Corollary 1.13, bullet 1, with future-tail witnesses** (unconditional). -/
theorem cellSdpUpper1_tail (W : Weights) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ G : Set (ℤ → Step), MeasurableSet G ∧
      1 - δ / 3 ≤ W.lawZ.real G ∧ ∀ᵐ ξ ∂W.lawZ, ξ ∈ G →
        ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            SdpFutureTail (shiftSeq ξ 0) n y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  cellSdpUpper1_tail_of_dict W δ hδ (ae_sdpDict W)

end BipolarUniversality.Section7
