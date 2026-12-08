module

public import BipolarUniversality.Infrastructure.Sec5Aux.CountableMass
public import BipolarUniversality.Infrastructure.CharFun.LawChar

/-!
# The mass function `k ↦ P(D = -k)` of an integer random variable and its characteristic function

For a probability measure `P` and a measurable `D : Ω → ℤ` with `D ≤ -1` almost surely (the increments
`𝒳(1) - 𝒳(0)` and `𝒴(1) - 𝒴(0)` of the LDP case), `pmfNeg P D k = P(D = -k)` is a probability mass function
on `ℤ≥1`, and `E[exp(-i t D)] = lawChar (pmfNeg P D) t` for `Im t ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter Complex
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℤ}

/-- `k ↦ P (D = -k)`. -/
noncomputable def pmfNeg (P : Measure Ω) (D : Ω → ℤ) (k : ℤ) : ℝ := (P.map D).real {-k}

theorem pmfNeg_nonneg (k : ℤ) : 0 ≤ pmfNeg P D k := measureReal_nonneg

theorem hasSum_pmfNeg [IsProbabilityMeasure P] (hD : Measurable D) : HasSum (pmfNeg P D) 1 := by
  have : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have := Sec5Aux.hasSum_measureReal_singleton (μ := P.map D)
  exact (Equiv.neg ℤ).hasSum_iff.2 this

theorem pmfNeg_eq_zero (hD : Measurable D) (hle : ∀ᵐ ω ∂P, D ω ≤ -1) {k : ℤ} (hk : k < 1) :
    pmfNeg P D k = 0 := by
  unfold pmfNeg
  rw [measureReal_def, Measure.map_apply hD (MeasurableSet.singleton _)]
  have : P (D ⁻¹' {-k}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hle] with ω hω h'
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h'
    omega
  rw [this]; simp

theorem integral_exp_eq_lawChar [IsProbabilityMeasure P] (hD : Measurable D) (hle : ∀ᵐ ω ∂P, D ω ≤ -1)
    (t : ℂ) (ht : 0 ≤ t.im) :
    ∫ ω, cexp (-I * t * (D ω : ℂ)) ∂P = lawChar (pmfNeg P D) t := by
  have : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  set F : ℤ → ℂ := fun m => cexp (-I * t * (m : ℂ)) with hF
  have hFm : Measurable F := measurable_of_countable F
  have hint : Integrable (fun ω => F (D ω)) P := by
    refine Integrable.of_bound ((hFm.comp hD).aestronglyMeasurable) 1 ?_
    filter_upwards [hle] with ω hω
    simp only [hF]
    rw [Complex.norm_exp]
    have : (-I * t * ((D ω : ℤ) : ℂ)).re = t.im * (D ω : ℝ) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [this]
    have h1 : (D ω : ℝ) ≤ -1 := by exact_mod_cast hω
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hint' : Integrable F (P.map D) := (integrable_map_measure hFm.aestronglyMeasurable hD.aemeasurable).2 hint
  have h1 : ∫ ω, F (D ω) ∂P = ∫ m, F m ∂(P.map D) := (integral_map hD.aemeasurable hFm.aestronglyMeasurable).symm
  rw [show (fun ω => cexp (-I * t * (D ω : ℂ))) = fun ω => F (D ω) from rfl, h1]
  have h2 := (Sec5Aux.hasSum_measureReal_smul hint').tsum_eq.symm
  rw [h2, ← (Equiv.neg ℤ).tsum_eq]
  unfold lawChar pmfNeg
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, hF, Complex.real_smul]
  congr 2
  push_cast
  ring

theorem pmfNeg_two_pos [IsProbabilityMeasure P] (hD : Measurable D)
    (hns : ¬ ∃ c : ℤ, (P.map D).support = {c}) :
    ∃ k l : ℤ, 0 < pmfNeg P D k ∧ 0 < pmfNeg P D l ∧ k ≠ l := by
  have : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  by_contra hcon
  push Not at hcon
  have hpos : ∀ x ∈ (P.map D).support, 0 < pmfNeg P D (-x) := by
    intro x hx
    rw [Measure.mem_support_iff_forall] at hx
    have := hx {x} ((isOpen_discrete {x}).mem_nhds rfl)
    unfold pmfNeg
    rw [neg_neg, measureReal_def]
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  obtain ⟨m, hm⟩ := Measure.nonempty_support (μ := P.map D) (IsProbabilityMeasure.ne_zero _)
  refine hns ⟨m, Set.eq_singleton_iff_unique_mem.2 ⟨hm, fun x hx => ?_⟩⟩
  exact neg_inj.1 (hcon (-x) (-m) (hpos x hx) (hpos m hm))

end BipolarUniversality.Sec5
