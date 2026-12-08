module

public import Mathlib

/-!
# Integrals against measures on countable discrete spaces as sums

For a finite measure `μ` on a countable space with measurable singletons and an integrable `f`, the family
`x ↦ μ.real {x} • f x` is summable with sum `∫ f ∂μ` (`hasSum_measureReal_smul`).  In particular a
probability measure has `HasSum (fun x => μ.real {x}) 1`.
-/

public section

open MeasureTheory Filter

namespace BipolarUniversality.Sec5Aux

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {μ : Measure α}

theorem hasSum_measureReal_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → E} (hf : Integrable f μ) :
    HasSum (fun x => μ.real {x} • f x) (∫ x, f x ∂μ) := by
  have hf' := hf
  rw [← Measure.sum_smul_dirac μ] at hf'
  have h := hasSum_integral_measure hf'
  rw [Measure.sum_smul_dirac] at h
  convert h using 2 with a
  rw [integral_smul_measure, integral_dirac, measureReal_def]

theorem hasSum_measureReal_singleton [IsProbabilityMeasure μ] :
    HasSum (fun x => μ.real {x}) 1 := by
  have := hasSum_measureReal_smul (μ := μ) (f := fun _ => (1 : ℝ)) (integrable_const 1)
  simpa using this

/-- Pushforward under a map between countable discrete spaces: the weighted sums agree. -/
theorem hasSum_map_measureReal_smul {β : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasure μ] {φ : α → β} (hφ : Measurable φ) {f : β → E}
    (hf : Integrable (fun a => f (φ a)) μ) :
    HasSum (fun b => (μ.map φ).real {b} • f b) (∫ a, f (φ a) ∂μ) := by
  have hfm : Integrable f (μ.map φ) :=
    (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      hφ.aemeasurable).2 hf
  have := hasSum_measureReal_smul (μ := μ.map φ) hfm
  rwa [integral_map hφ.aemeasurable (measurable_of_countable f).aestronglyMeasurable] at this

end BipolarUniversality.Sec5Aux
