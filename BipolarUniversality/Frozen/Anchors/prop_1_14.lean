/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/

module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarUniversality.Frozen.Defs.diamL
public import BipolarUniversality.Frozen.Defs.diamS
public import BipolarUniversality.Frozen.Defs.maxDrawup
public import BipolarUniversality.Frozen.Defs.DiagWeights_sigmaL
import BipolarUniversality.Internal.Anchors.prop_1_14

/-! # Proposition 1.14 (diameters of the `γ = 0` KMSW cell)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian Filter

/-- Proposition 1.14. -/
theorem prop_1_14 (D : DiagWeights) :
    TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) =>
          (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure ∧
      TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure :=

  by exact BipolarUniversality.Internal.prop_1_14 D

end BipolarUniversality
