/- Vendored from directed-distance-ust (author's project),
DirectedUST/Infrastructure/LimitTheory/HeavyTail/WindowLimit.lean (the single lemma
`ae_eq_zero_of_tendsto_charFun`); changes: moved verbatim into its own file (the rest of WindowLimit
is exponent-dependent and belongs to a later packet), namespace
`DirectedUST.Infrastructure.HeavyTail -> BipolarUniversality.StableFCLT`. -/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# A limit with characteristic functions tending to `1` is zero

`ae_eq_zero_of_tendsto_charFun`: if `D k → J` pointwise and the characteristic functions of `D k`
tend to `1`, then `J = 0` almost surely.  Used by `ae_continuousAt_of_increments`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- A pointwise limit of random variables whose characteristic functions tend to `1` is
almost surely `0`. -/
theorem ae_eq_zero_of_tendsto_charFun {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (D : ℕ → X → ℝ) (J : X → ℝ) (hD : ∀ k, Measurable (D k))
    (hDJ : ∀ x, Tendsto (fun k => D k x) atTop (𝓝 (J x)))
    (hchar : ∀ u : ℝ, Tendsto (fun k => ∫ x, Complex.exp ((u : ℂ) * (D k x : ℂ) * Complex.I) ∂ν)
      atTop (𝓝 1)) :
    ∀ᵐ x ∂ν, J x = 0 := by
  have hJ : Measurable J := measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.2 hDJ)
  have hlim : ∀ u : ℝ, charFun (ν.map J) u = 1 := by
    intro u
    rw [charFun_apply_real, integral_map hJ.aemeasurable (by fun_prop)]
    refine tendsto_nhds_unique ?_ (hchar u)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro k
      exact (by fun_prop : Measurable fun x =>
        Complex.exp ((u : ℂ) * (D k x : ℂ) * Complex.I)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      refine Filter.Eventually.of_forall fun x => ?_
      have : (u : ℂ) * (D k x : ℂ) = ((u * D k x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 := ((hDJ x).const_mul u)
      have h2 : Continuous fun r : ℝ => Complex.exp ((u : ℂ) * (r : ℂ) * Complex.I) := by fun_prop
      exact (h2.tendsto _).comp (hDJ x)
  have hmap : ν.map J = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext u
    rw [hlim u]
    simp
  have h0 : (ν.map J) {y | y ≠ 0} = 0 := by rw [hmap]; simp
  have h1 : MeasurableSet {y : ℝ | y ≠ 0} := (measurableSet_singleton 0).compl
  rw [Measure.map_apply hJ h1] at h0
  rw [ae_iff]
  simpa using h0

end

end

end BipolarUniversality.StableFCLT
