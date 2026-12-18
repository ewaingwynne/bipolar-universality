module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

/-! # CellLdpUpperShift

-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory

/-- The two-sided step sequence observed from time `n`. -/
@[expose] def shiftZ (n : ℕ) (ξ : ℤ → Step) : ℤ → Step := fun i => ξ (i + (n : ℤ))

theorem measurable_shiftZ (n : ℕ) : Measurable (shiftZ n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem shiftZ_eq_piCongrLeft (n : ℕ) :
    shiftZ n = ⇑(Equiv.piCongrLeft (fun _ : ℤ => Step) (Equiv.addRight (-(n : ℤ)))) := by
  funext ξ _
  simp [shiftZ, Equiv.piCongrLeft_apply_eq_cast]

theorem lawZ_map_shiftZ (W : Weights) (n : ℕ) : W.lawZ.map (shiftZ n) = W.lawZ := by
  rw [shiftZ_eq_piCongrLeft]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => W.nu) (X := fun _ : ℤ => Step)
    (Equiv.addRight (-(n : ℤ)))

theorem ae_shiftZ (W : Weights) (n : ℕ) {p : (ℤ → Step) → Prop} (h : ∀ᵐ ξ ∂W.lawZ, p ξ) :
    ∀ᵐ ξ ∂W.lawZ, p (shiftZ n ξ) :=
  ae_of_ae_map (measurable_shiftZ n).aemeasurable (by rw [lawZ_map_shiftZ]; exact h)

theorem cellUp_shiftSeq_shiftZ (ξ : ℤ → Step) (n : ℕ) : shiftSeq (shiftZ n ξ) 0 = shiftSeq ξ (n : ℤ) := by
  funext i
  simp only [shiftSeq, shiftZ]
  congr 1
  ring

end BipolarUniversality.Section7
