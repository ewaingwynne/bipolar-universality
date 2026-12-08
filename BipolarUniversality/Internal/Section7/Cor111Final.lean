module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor111
public import BipolarUniversality.Internal.Section7.Cor73Final

/-!
# Corollary 1.11: the unconditional proof

`cor_1_11_proof` is the statement of the frozen `cor_1_11` (copied verbatim), proved by
`cor_1_11_of_cor_7_3` with `cor_7_3_proof`.
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (MapVertex)

/-- Corollary 1.11. -/
theorem cor_1_11_proof (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (leftTiltedLaw W r).real {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} :=
  cor_1_11_of_cor_7_3 (fun W δ hδ hδ1 => cor_7_3_proof W δ hδ hδ1) W δ hδ hδ1

end BipolarUniversality.Section7
