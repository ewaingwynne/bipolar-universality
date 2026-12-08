module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarUniversality.Internal.Prop114.WalkIID
public import BipolarUniversality.Internal.Prop114.Limit
public import BipolarBusemann.Infrastructure.Walk.Donsker.ConvWalk

/-!
# Donsker's theorem for `L⁰` under `D.lawZ`

The polygonal rescaled walk of the i.i.d. centred increments `incX i` (with the second coordinate
identically `0`) converges in distribution in `C(ℝ≥0, ℝ × ℝ)` to `limZ σ_L = (σ_L B, 0)` under
Wiener measure.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann BipolarBusemann.Infrastructure.Brownian
open BipolarBusemann.Infrastructure.Walk.Donsker

namespace BipolarUniversality.Prop114

variable (D : DiagWeights)

/-- The zero second coordinate. -/
def zeroY : ℕ → (ℤ → Step) → ℝ := fun _ _ => 0

theorem donsker_poly :
    TendstoInDistribution (fun (n : ℕ) (ξ : ℤ → Step) => polyWalk incX zeroY n ξ) atTop
      (limZ D.sigmaL) (fun _ => D.lawZ) wienerMeasure := by
  refine tendstoInDistribution_polyWalk (P := D.lawZ) (P' := wienerMeasure) (X := incX) (Y := zeroY)
    measurable_incX (fun _ => measurable_const) (iIndepFun_incX D) (identDistrib_incX D)
    (integral_incX0 D) (by simp [zeroY]) (memLp_incX0 D) (memLp_const (0 : ℝ) : MemLp (fun _ : ℤ → Step => (0 : ℝ)) 2 D.lawZ)
    (measurable_limZ D.sigmaL) (limZ_zero_ae D.sigmaL) ?_
  intro t ht k g
  have h := limZ_hasLaw D.sigmaL ht k g
  have hv : Var[incX 0; D.lawZ] = D.sigmaL ^ 2 := variance_incX0 D
  have hy : Var[zeroY 0; D.lawZ] = 0 := by
    show Var[fun _ : ℤ → Step => (0 : ℝ); D.lawZ] = 0
    exact variance_zero _
  have hc : cov[incX 0, zeroY 0; D.lawZ] = 0 := by
    show cov[incX 0, fun _ : ℤ → Step => (0 : ℝ); D.lawZ] = 0
    exact covariance_zero_right
  rw [hv, hy, hc]
  exact h

end BipolarUniversality.Prop114

end
