module

public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.Walk.Weights_lawN

/-!
# The coordinates of the one-sided walk as i.i.d. integer walks

For `W : Weights` the second coordinate of the step law is skip-free in the other direction: `-Rstep ≤ 1`.
We record that `W.nu.map negR` (`negR s = -Rstep s`) is a `SkipFreeStepLaw`, so that the fluctuation
and maximal-inequality tools apply to the walk `-R`, and the transfer of `lawN` to `iidLaw`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.Fluct

/-- `-R` of a step. -/
def negR (s : Step) : ℤ := -Rstep s

/-- The sequence of `-R`-increments of a one-sided step sequence. -/
def phiNR (ζ : ℕ → Step) : ℕ → ℤ := fun i => negR (ζ i)

theorem measurable_negR : Measurable negR := measurable_of_countable _

theorem measurable_phiNR : Measurable phiNR :=
  Measurable.of_eval fun i => measurable_negR.comp (measurable_pi_apply i)

theorem map_lawN_phiNR (W : Weights) : W.lawN.map phiNR = iidLaw (W.nu.map negR) := by
  unfold Weights.lawN
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => negR)
    (fun _ => measurable_negR)

theorem walkSum_phiNR (ζ : ℕ → Step) (n : ℕ) : (ZwalkN ζ n).2 = -walkSum n (phiNR ζ) := by
  simp [walkSum, phiNR, negR, ZwalkN, Rstep, Prod.snd_sum, Finset.sum_neg_distrib]

theorem integrable_Rstep_sq (W : Weights) : Integrable (fun s => ((Rstep s : ℤ) : ℝ) ^ 2) W.nu := by
  refine ((integrable_Rstep_moment W).add (integrable_const (1 : ℝ))).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hη := W.η_pos
  by_cases h0 : Rstep s = 0
  · simp [h0, Real.zero_rpow (show (2 + W.η) ≠ 0 by linarith)]
  · have h1 : (1 : ℝ) ≤ |((Rstep s : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have : |((Rstep s : ℤ) : ℝ)| ^ (2 : ℝ) ≤ |((Rstep s : ℤ) : ℝ)| ^ (2 + W.η) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.rpow_two, sq_abs] at this
    linarith

instance instSkipFreeStepLawNuMapNegR (W : Weights) : SkipFreeStepLaw (W.nu.map negR) where
  measure_univ := by
    rw [Measure.map_apply measurable_negR MeasurableSet.univ]
    simp
  ae_le_one := by
    rw [ae_map_iff measurable_negR.aemeasurable (.of_discrete)]
    refine Filter.Eventually.of_forall fun s => ?_
    cases s <;> simp [negR]
  pos_one := by
    rw [Measure.map_apply measurable_negR (measurableSet_singleton _)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) (fun s hs => ?_))
    · rw [nu_singleton]; exact c_pos W
    · simp only [Set.mem_singleton_iff] at hs
      subst hs; simp [negR]
  integrable_sq := by
    rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_negR.aemeasurable]
    refine (integrable_Rstep_sq W).congr (Filter.Eventually.of_forall fun s => ?_)
    simp [negR]
  integral_id := by
    rw [integral_map measurable_negR.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp only [negR, Int.cast_neg, integral_neg]
    rw [integral_Rstep W, neg_zero]

end BipolarUniversality.Lemma53
