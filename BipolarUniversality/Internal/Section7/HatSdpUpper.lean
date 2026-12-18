/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatSdpUpperAssembly
public import BipolarUniversality.Internal.Section7.HatSdpUpperStep1

/-! # Section 7: Lemma 7.8 (SDP upper bound for the hat cell)

-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory BipolarUniversality

/-- **Lemma 7.8.** -/
theorem lemma_7_8 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.sdp.dist x y ≤ (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} :=
  lemma_7_8_of_step1 W μ hμ ε hε (fun ε' hε' => hat_sdp_step1 W μ hμ ε' hε')

end BipolarUniversality.Section7

end
