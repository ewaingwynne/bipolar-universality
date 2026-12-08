module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tail swap (Fubini) for integrals against `y^(-β-1)`

If `G y = ∫₀^y h`, then `∫₀^∞ G(y) y^{-β-1} dy = β⁻¹ ∫₀^∞ h(s) s^{-β} ds`.
-/

open MeasureTheory Set Filter Complex
open scoped Topology

namespace BipolarUniversality.StableFCLT

public section

lemma integral_Ioi_rpow_tail {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    ∫ y in Ioi s, y ^ (-β - 1) = s ^ (-β) / β := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hs]
  have : -β - 1 + 1 = -β := by ring
  rw [this]; field_simp

lemma tail_swap {β : ℝ} (hβ : 0 < β) {h : ℝ → ℂ} (hc : Continuous h)
    (hint : IntegrableOn (fun s : ℝ => h s * ((s ^ (-β) : ℝ) : ℂ)) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => (∫ s in (0 : ℝ)..y, h s) * ((y ^ (-β - 1) : ℝ) : ℂ)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..y, h s) * ((y ^ (-β - 1) : ℝ) : ℂ) =
      ((1 / β : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), h s * ((s ^ (-β) : ℝ) : ℂ) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  let k : ℝ → ℝ → ℝ := fun y s => (Ioi s).indicator (fun y : ℝ => y ^ (-β - 1)) y
  let K : ℝ → ℝ → ℂ := fun y s => h s * ((k y s : ℝ) : ℂ)
  have hkm : Measurable (Function.uncurry k) := by
    have : Function.uncurry k = fun p : ℝ × ℝ =>
        if p.2 < p.1 then p.1 ^ (-β - 1) else 0 := by
      ext p; simp [k, Set.indicator_apply, Function.uncurry]
    rw [this]
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_fst.pow_const _) measurable_const
  have hKm : Measurable (Function.uncurry K) :=
    (hc.measurable.comp measurable_snd).mul (Complex.measurable_ofReal.comp hkm)
  have hk_nonneg : ∀ y s, 0 < s → 0 ≤ k y s := by
    intro y s hs
    by_cases hy : s < y
    · simp only [k, Set.indicator_of_mem (show y ∈ Ioi s from hy)]
      exact Real.rpow_nonneg (by linarith) _
    · simp [k, Set.indicator_of_notMem (show y ∉ Ioi s from hy)]
  have hsR : ∀ s : ℝ, 0 < s → ∫ y, k y s ∂μ = s ^ (-β) / β := by
    intro s hs
    simp only [k]
    rw [hμ, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Ioi_subset_Ioi hs.le)]
    exact integral_Ioi_rpow_tail hβ hs
  have hsI : ∀ s : ℝ, 0 < s → Integrable (fun y => k y s) μ := by
    intro s hs
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-β - 1)) (Ioi s) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hs
    have h2 : Integrable ((Ioi s).indicator (fun y : ℝ => y ^ (-β - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).2 h1
    exact h2.mono_measure Measure.restrict_le_self
  have hy_val : ∀ y : ℝ, 0 < y →
      ∫ s, K y s ∂μ = (∫ s in (0 : ℝ)..y, h s) * ((y ^ (-β - 1) : ℝ) : ℂ) := by
    intro y hy
    have hKy : (fun s => K y s) =
        (Iio y).indicator (fun s : ℝ => h s * ((y ^ (-β - 1) : ℝ) : ℂ)) := by
      ext s
      by_cases hsy : s < y
      · simp [K, k, Set.indicator_apply, hsy]
      · simp [K, k, Set.indicator_apply, hsy]
    rw [hKy, hμ, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio y ∩ Ioi 0 = Ioo 0 y := by
      ext s; simp [and_comm]
    rw [hset, integral_mul_const, intervalIntegral.integral_of_le hy.le,
      integral_Ioc_eq_integral_Ioo]
  have hint2 : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine (integrable_prod_iff' hKm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      exact ((hsI s hs).ofReal).const_mul (h s)
    · have : (fun s => ∫ y, ‖Function.uncurry K (y, s)‖ ∂μ) =ᵐ[μ]
          fun s => (1 / β) * ‖h s * ((s ^ (-β) : ℝ) : ℂ)‖ := by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
        have hs0 : 0 < s := hs
        have e1 : ∀ y, ‖Function.uncurry K (y, s)‖ = ‖h s‖ * k y s := by
          intro y
          simp only [Function.uncurry, K, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hk_nonneg y s hs0)]
        simp_rw [e1]
        rw [integral_const_mul, hsR s hs0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
        ring
      exact (Integrable.congr (hint.norm.const_mul (1 / β)) this.symm)
  have hswap := integral_integral_swap hint2
  refine ⟨?_, ?_⟩
  · refine (hint2.integral_prod_left).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    exact hy_val y hy
  · have h1 : ∫ y in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..y, h s) * ((y ^ (-β - 1) : ℝ) : ℂ) =
        ∫ y, ∫ s, K y s ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      exact (hy_val y hy).symm
    rw [h1]
    rw [hswap, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs0 : 0 < s := hs
    change ∫ y, h s * ((k y s : ℝ) : ℂ) ∂μ = _
    rw [integral_const_mul, integral_complex_ofReal, hsR s hs0]
    push_cast
    ring

end

end BipolarUniversality.StableFCLT
