module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor73
public import BipolarUniversality.Internal.Section7.HatSdpUpper

/-!
# Corollary 7.3: the unconditional proof

`cor_7_3_proof` is the statement of the frozen `cor_7_3` (copied verbatim), proved by
`cor_7_3_of_lemma_7_8` with the committed `lemma_7_8`.
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (MapVertex)

/-- Corollary 7.3. -/
theorem cor_7_3_proof (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (uTiltedLaw W r).real {m : MRightMarked r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2.1 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2.1 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2.1 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} :=
  cor_7_3_of_lemma_7_8 (fun W μ hμ ε hε => lemma_7_8 W μ hμ ε hε) W δ hδ hδ1

end BipolarUniversality.Section7
