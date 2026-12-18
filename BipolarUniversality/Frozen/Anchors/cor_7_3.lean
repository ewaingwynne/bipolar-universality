/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarUniversality.Frozen.Defs.IsRightBdyVtx
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
import BipolarUniversality.Internal.Anchors.cor_7_3

/-! # Corollary 7.3 (directed distances in the `U`-left-tilted marked map)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (MapVertex)

/-- Corollary 7.3. -/
theorem cor_7_3 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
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

  by exact BipolarUniversality.Internal.cor_7_3 W δ hδ hδ1

end BipolarUniversality
