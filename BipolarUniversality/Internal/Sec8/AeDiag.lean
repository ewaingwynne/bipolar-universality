module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarUniversality.Internal.Sec8.Height

/-!
# Section 8: almost surely all steps of `Z⁰` are diagonal

The step law `ν⁰` of `DiagWeights` is carried by `east` and the steps `face h h` (`ω⁰_{a,b} = 0` for
`a ≠ b`), hence almost surely every increment `ξ j` of the two-sided walk satisfies `DiagStep`.
-/

@[expose] public section

open BipolarBusemann MeasureTheory

namespace BipolarUniversality.Sec8

theorem ae_nu_diag (D : DiagWeights) : ∀ᵐ s ∂D.nu, DiagStep s := by
  haveI : Countable Step := by
    refine Function.Injective.countable (f := fun t : Step =>
      match t with | .east => (none : Option (ℕ × ℕ)) | .face x y => some (x, y)) ?_
    rintro (_ | ⟨x, y⟩) (_ | ⟨x', y'⟩) h <;> simp_all
  unfold DiagWeights.nu
  rw [Measure.ae_sum_iff]
  intro s
  by_cases hs : DiagStep s
  · have : ∀ᵐ x ∂(Measure.dirac s), DiagStep x := by
      rw [ae_dirac_eq]; exact hs
    exact Measure.ae_smul_measure this _
  · have h0 : D.nuMass s = 0 := by
      cases s with
      | east => exact absurd (Or.inl rfl) hs
      | face x y =>
        have hxy : x ≠ y := fun h => hs (Or.inr ⟨x, by rw [h]⟩)
        have : (y.succPNat) ≠ x.succPNat := by
          intro h; apply hxy; have := congrArg (fun n : ℕ+ => (n : ℕ)) h; simpa using this.symm
        simp [DiagWeights.nuMass, D.diag _ _ this]
    rw [h0]; simp

theorem ae_lawZ_diag (D : DiagWeights) : ∀ᵐ ξ ∂D.lawZ, ∀ j, DiagStep (ξ j) := by
  rw [ae_all_iff]
  intro j
  have h := ae_nu_diag D
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℤ => D.nu) j
  unfold DiagWeights.lawZ
  refine ae_of_ae_map (f := fun ξ : ℤ → Step => ξ j) (measurable_pi_apply j).aemeasurable ?_
  rw [hmap]; exact h

end BipolarUniversality.Sec8
