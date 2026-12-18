module

public import BipolarUniversality.Frozen.Anchors.lemma_8_2
public import BipolarUniversality.Frozen.Anchors.prop_1_14
import BipolarUniversality.Internal.Prop114.Limit

/-!
# Proof of the common diameter limit at γ = 0

Lemma 8.2 gives the exact finite-time identity. The proof of Proposition 1.14 uses the
Wiener measure constructed in bipolar-busemann. Its coordinate process is Brownian, and
uniqueness follows from its finite-dimensional laws on the product σ-algebra.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

namespace Palomar114

/-- The two-sided i.i.d. step law is a probability measure. -/
theorem lawZ_prob (D : DiagWeights) : IsProbabilityMeasure D.lawZ :=
  by exact BipolarUniversality.instIsProbabilityMeasureDiagLawZ D

attribute [local instance high] lawZ_prob

/-- Lemma 8.2. Both diameters are one plus the discrete maximum drawup at every time. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) :=
  by exact BipolarUniversality.lemma_8_2 D

/-- Proposition 1.14. The unique standard Brownian law gives the limit for both diameters. -/
theorem prop_1_14 :
    ∃ μ : ProbabilityMeasure ContPath,
      IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) (μ : Measure ContPath) ∧
      (∀ ν : Measure ContPath,
        IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) ν → ν = (μ : Measure ContPath)) ∧
      ∀ D : DiagWeights,
        TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) =>
              (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) ∧
          TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) := by
  refine ⟨⟨wienerMeasure, inferInstance⟩, Prop114.isBrownianReal_coord, ?_,
    BipolarUniversality.prop_1_14⟩
  intro ν hν
  show ν = wienerMeasure
  -- The evaluation maps determine the pushforward to the full product.
  have projective (ρ : Measure ContPath)
      (hρ : IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) ρ) :
      IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (ρ.map Subtype.val)
        BrownianReal.projectiveFamily := by
    intro I
    have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.1
    rw [Measure.map_map hr measurable_subtype_coe]
    exact (hρ.hasLaw I).map_eq
  have hm := (projective ν hν).unique (projective wienerMeasure Prop114.isBrownianReal_coord)
  -- A measurable set of continuous paths is a preimage under the inclusion.
  apply Measure.ext
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply measurable_subtype_coe ht, hm,
    Measure.map_apply measurable_subtype_coe ht]

end Palomar114
end BipolarUniversality
