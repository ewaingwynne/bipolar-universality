/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarUniversality.Frozen.Defs.diamL
public import BipolarUniversality.Frozen.Defs.diamS
public import BipolarUniversality.Frozen.Defs.maxDrawup
public import BipolarUniversality.Frozen.Defs.DiagWeights_sigmaL
import BipolarUniversality.Internal.Anchors.prop_1_14

/-!
# Proposition 1.14 (diameters of the `γ = 0` KMSW cell)

`paper.txt:L911-942`, PDF p. 15, (1.26): `diam_L(M⁰_{0,n})/n^{1/2} = diam_S(M⁰_{0,n})/n^{1/2} →^d σ_{L⁰} sup_{t ∈ [0,1]}
(B_t - inf_{s ∈ [0,t]} B_s)`, `B` a standard Brownian motion (the coordinate process under the dependency's
`wienerMeasure` on `ContPath`). The equality of the two ratios is Lemma 8.2; the anchor states the convergence for both.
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_1_14 D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
