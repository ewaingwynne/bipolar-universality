module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.rhoOfGamma
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Internal.Params.Rho
public import BipolarUniversality.Internal.Params.Gamma
public import BipolarUniversality.Internal.Thm16.Reduction
public import BipolarBusemann.Internal.Walk.Donsker
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Geodesic.XDPKind

/-!
# Theorem 1.6: tail and parameter bookkeeping (packet P7)

* `zero_tail_isLittleO`: a tail that is almost surely empty is `0 * x^(-α) + o(x^(-α))`;
  with the sign facts of Proposition 1.7 (iii) this gives the vanishing tails (`C = 0`).
* `rho_eq_rhoOfGamma`, `gammaOf_mem`, `alpha_L_mem`, `alpha_S_mem`: `γ ∈ (0, √2)`, `ρ = ρ(γ)` and
  the exponent ranges.
* `nu_east_pos`, `sigmaL_pos'`, `sigmaR_pos'`: the positivity of the constants.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

/-- An almost surely empty tail (for large `x`) is `o(x^(-α))` with constant `0`. -/
theorem zero_tail_isLittleO {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : ℝ → Set Ω)
    (α x0 : ℝ) (h : ∀ x : ℝ, x0 ≤ x → ∀ᵐ ω ∂P, ω ∉ S x) :
    (fun x : ℝ => P.real (S x) - 0 * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α) := by
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop x0] with x hx
  have h0 : P (S x) = 0 := measure_eq_zero_iff_ae_notMem.mpr (h x hx)
  simp [measureReal_def, h0]

theorem rho_eq_rhoOfGamma (W : Weights) : W.rho = rhoOfGamma (gammaOf W) := by
  obtain ⟨h1, h0⟩ := Params.rho_mem_Ioo W
  have := (Params.gamma_spec h1 h0).2.2
  unfold rhoOfGamma gammaOf
  exact this

theorem gammaOf_mem (W : Weights) : 0 < gammaOf W ∧ gammaOf W < Real.sqrt 2 := by
  obtain ⟨h1, h0⟩ := Params.rho_mem_Ioo W
  exact (Params.gamma_spec h1 h0).imp_right fun h => h.1

theorem alpha_L_mem (W : Weights) : 0 < dL (gammaOf W) / 2 ∧ dL (gammaOf W) / 2 < 1 := by
  obtain ⟨h0, h1⟩ := gammaOf_mem W
  have := Params.alpha_ranges h0 h1
  unfold dL
  constructor <;> linarith [this.1, this.2.1]

theorem alpha_S_mem (W : Weights) : 1 < dS (gammaOf W) / 2 ∧ dS (gammaOf W) / 2 < 2 := by
  obtain ⟨h0, h1⟩ := gammaOf_mem W
  have := Params.alpha_ranges h0 h1
  unfold dS
  constructor <;> linarith [this.2.2.1, this.2.2.2]

theorem nu_east_pos (W : Weights) : 0 < (W.nuMass Step.east).toReal := by
  have h := BipolarBusemann.Internal.Walk.nuMass_east W
  rw [h]
  exact ENNReal.toReal_pos (BipolarBusemann.Internal.Walk.c_pos W).ne'
    (BipolarBusemann.Internal.Walk.c_ne_top W)

theorem rho_neg (W : Weights) : W.rho < 0 := (Params.rho_mem_Ioo W).2

end BipolarUniversality.Thm16
