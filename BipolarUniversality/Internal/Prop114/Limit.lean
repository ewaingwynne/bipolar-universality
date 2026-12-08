module

public import Mathlib
public import BipolarBusemann.Infrastructure.Brownian.WienerPlanar

/-!
# The Brownian limit process on `ContPath`

Under `wienerMeasure` the coordinate process is a Brownian motion (`isBrownianReal_coord`), and
`limZ σ f = (σ f, 0) ∈ C(ℝ≥0, ℝ × ℝ)` is measurable, vanishes at `0` almost surely, and has the
Gaussian increments required by the Donsker theorem for the step law with variance `σ²` and zero
second coordinate (`limZ_hasLaw`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open BipolarBusemann.Infrastructure.Brownian

namespace BipolarUniversality.Prop114

theorem isBrownianReal_coord :
    IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) wienerMeasure := by
  have hm : Measurable (fun (ω : ContPath) (t : ℝ≥0) => ω.1 t) :=
    measurable_pi_iff.2 fun t => (measurable_pi_apply t).comp measurable_subtype_coe
  refine { hasLaw := fun I => ?_, cont := Filter.Eventually.of_forall fun ω => ω.2 }
  have hr : Measurable (fun (ω : ContPath) => I.restrict (fun t => ω.1 t)) :=
    measurable_pi_iff.2 fun t => hm.eval (a := t.1)
  refine ⟨hr.aemeasurable, ?_⟩
  unfold wienerMeasure
  rw [Measure.map_map hr measurable_wPath]
  exact (hasLaw_wB_projectiveFamily I).map_eq

theorem measurable_coord (t : ℝ≥0) : Measurable (fun ω : ContPath => ω.1 t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem ae_coord_zero : ∀ᵐ ω ∂wienerMeasure, ω.1 0 = 0 := by
  unfold wienerMeasure
  have hms : MeasurableSet {ω : ContPath | ω.1 0 = 0} :=
    measurableSet_eq_fun (measurable_coord 0) measurable_const
  rw [ae_map_iff measurable_wPath.aemeasurable hms]
  exact Filter.Eventually.of_forall wB_zero

/-- The planar limit `(σ B, 0)` as a continuous path. -/
def limZ (σ : ℝ) (ω : ContPath) : C(ℝ≥0, ℝ × ℝ) where
  toFun t := (σ * ω.1 t, 0)
  continuous_toFun := (continuous_const.mul ω.2).prodMk continuous_const

theorem limZ_apply (σ : ℝ) (ω : ContPath) (t : ℝ≥0) : limZ σ ω t = (σ * ω.1 t, 0) := rfl

theorem measurable_limZ (σ : ℝ) : Measurable (limZ σ) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  simp only [limZ_apply]
  exact ((measurable_coord x).const_mul σ).prodMk measurable_const

theorem limZ_zero_ae (σ : ℝ) : ∀ᵐ ω ∂wienerMeasure, limZ σ ω 0 = 0 := by
  filter_upwards [ae_coord_zero] with ω hω
  simp [limZ_apply, hω]

theorem limZ_hasLaw (σ : ℝ) {t : ℕ → ℝ≥0} (ht : Monotone t) (k : ℕ) (g : Fin k → ℝ × ℝ) :
    HasLaw (fun ω => ∑ j : Fin k, ((g j).1 * (limZ σ ω (t ((j : ℕ) + 1)) - limZ σ ω (t (j : ℕ))).1 +
        (g j).2 * (limZ σ ω (t ((j : ℕ) + 1)) - limZ σ ω (t (j : ℕ))).2))
      (gaussianReal 0 (∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
        ((g j).1 ^ 2 * σ ^ 2 + (g j).2 ^ 2 * 0 + 2 * (g j).1 * (g j).2 * 0)).toNNReal)
      wienerMeasure := by
  have h := hasLaw_sum_incr (isBrownianReal_coord) (fun s => measurable_coord s) ht k
    (fun j => σ * (g j).1)
  have e : (fun ω : ContPath => ∑ j : Fin k, ((g j).1 * (limZ σ ω (t ((j : ℕ) + 1)) -
        limZ σ ω (t (j : ℕ))).1 + (g j).2 * (limZ σ ω (t ((j : ℕ) + 1)) -
        limZ σ ω (t (j : ℕ))).2)) =
      fun ω : ContPath => ∑ j : Fin k, (σ * (g j).1) * (ω.1 (t ((j : ℕ) + 1)) - ω.1 (t (j : ℕ))) := by
    funext ω
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [limZ_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [e]
  have hv : (∑ j : Fin k, (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) *
        ((g j).1 ^ 2 * σ ^ 2 + (g j).2 ^ 2 * 0 + 2 * (g j).1 * (g j).2 * 0)).toNNReal =
      ∑ j : Fin k, Real.toNNReal ((σ * (g j).1) ^ 2 *
        (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ))) := by
    have hΔ : ∀ j : Fin k, 0 ≤ (((t ((j : ℕ) + 1) : ℝ≥0) : ℝ) - (t (j : ℕ) : ℝ)) := fun j =>
      sub_nonneg.2 (NNReal.coe_le_coe.2 (ht (Nat.le_succ _)))
    rw [← Real.toNNReal_sum_of_nonneg]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro j _
      exact mul_nonneg (sq_nonneg _) (hΔ j)
  rw [hv]
  exact h

end BipolarUniversality.Prop114

end
