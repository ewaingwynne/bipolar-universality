module

public import BipolarUniversality.Internal.Section7.ReversalComm
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Walk.Weights_dual
public import BipolarBusemann.Frozen.Walk.nuDual
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# Reversal, the law of the reversed walk (packet S7-R, part 6)

The reversed-and-swapped step sequence `revSeq n ζ j = (ζ (n - 1 - j)).swap` (for `j < n`) has,
under `W.lawN`, the law `W.dual.lawN`: time reversal of an i.i.d. sequence together with the
push-forward `nuDual` of the step distribution.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann MeasureTheory
open scoped ENNReal NNReal

/-- The involution `j ↦ n - 1 - j` on `{0, …, n - 1}` (the identity beyond). -/
def revIdx (n j : ℕ) : ℕ := if j < n then n - 1 - j else j

theorem revIdx_revIdx (n j : ℕ) : revIdx n (revIdx n j) = j := by
  unfold revIdx
  split_ifs <;> omega

/-- The involution `revIdx n` as an equivalence. -/
def revPerm (n : ℕ) : ℕ ≃ ℕ where
  toFun := revIdx n
  invFun := revIdx n
  left_inv := revIdx_revIdx n
  right_inv := revIdx_revIdx n

/-- The reversed-and-swapped step sequence. -/
def revSeq (n : ℕ) (ζ : ℕ → Step) : ℕ → Step := fun j => (ζ (revIdx n j)).swap

theorem revSeq_eq_rev (n : ℕ) (ζ : ℕ → Step) {j : ℕ} (hj : j < n) :
    revSeq n ζ j = (ζ (n - 1 - j)).swap := by
  simp [revSeq, revIdx, hj]

theorem swap_involutive : Function.Involutive Step.swap := fun t => by cases t <;> rfl

theorem Weights.c_dual (W : Weights) : W.dual.c = W.c := by
  unfold Weights.c
  have : ∑' p : ℕ+ × ℕ+, ((W.dual.ω p.1 p.2 : ℝ≥0) : ENNReal) =
      ∑' p : ℕ+ × ℕ+, ((W.ω p.1 p.2 : ℝ≥0) : ENNReal) :=
    (Equiv.prodComm ℕ+ ℕ+).tsum_eq (fun p : ℕ+ × ℕ+ => ((W.ω p.1 p.2 : ℝ≥0) : ENNReal))
  rw [this]

theorem Weights.nuMass_dual_swap (W : Weights) (t : Step) :
    W.dual.nuMass t.swap = W.nuMass t := by
  cases t with
  | east => simp [Step.swap, Weights.nuMass, Weights.c_dual]
  | face x y =>
    simp only [Step.swap, Weights.nuMass]
    rw [Weights.c_dual]
    rfl

theorem Weights.nu_dual (W : Weights) : W.dual.nu = nuDual W.nu := by
  unfold nuDual
  have hm : Measurable Step.swap := measurable_from_top
  unfold Weights.nu
  rw [Measure.map_sum hm.aemeasurable]
  have hmap : ∀ i, Measure.map Step.swap (W.nuMass i • Measure.dirac i) =
      W.nuMass i • Measure.dirac (Step.swap i) := fun i => by
    rw [Measure.map_smul, Measure.map_dirac' hm]
    exact hm.aemeasurable
  simp only [hmap]
  let e : Step ≃ Step := swap_involutive.toPerm
  have := Measure.sum_comp_equiv e (fun s => W.dual.nuMass s • Measure.dirac s)
  rw [← this]
  congr 1
  funext s
  simp only [Function.comp, e, Function.Involutive.coe_toPerm, Weights.nuMass_dual_swap]

/-- Under `W.lawN`, the reversed (and swapped) walk has the law `W.dual.lawN`. -/
theorem lawN_map_revSeq (W : Weights) (n : ℕ) :
    W.lawN.map (revSeq n) = W.dual.lawN := by
  have hperm : (fun ζ : ℕ → Step => fun j => ζ (revIdx n j)) =
      ⇑(Equiv.piCongrLeft (fun _ : ℕ => Step) (revPerm n)) := by
    funext ζ j
    simp [Equiv.piCongrLeft_apply_eq_cast, revPerm]
  have hswap : Measurable (fun x : ℕ → Step => fun i => Step.swap (x i)) :=
    measurable_pi_iff.mpr (fun i => (measurable_from_top (f := Step.swap)).comp (measurable_pi_apply i))
  have hpermM : Measurable (fun ζ : ℕ → Step => fun j => ζ (revIdx n j)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply _)
  have h1 : (Measure.infinitePi (fun _ : ℕ => W.nu)).map
      (fun ζ : ℕ → Step => fun j => ζ (revIdx n j)) = Measure.infinitePi (fun _ : ℕ => W.nu) := by
    rw [hperm]
    exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ => W.nu) (X := fun _ : ℕ => Step)
      (revPerm n)
  have h2 : (Measure.infinitePi (fun _ : ℕ => W.nu)).map
      (fun x : ℕ → Step => fun i => Step.swap (x i)) =
      Measure.infinitePi (fun _ : ℕ => nuDual W.nu) := by
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => Step.swap)
      (fun _ => measurable_from_top)
  have hcomp : revSeq n = (fun x : ℕ → Step => fun i => Step.swap (x i)) ∘
      (fun ζ : ℕ → Step => fun j => ζ (revIdx n j)) := rfl
  unfold Weights.lawN
  rw [hcomp, ← Measure.map_map hswap hpermM, h1, h2, Weights.nu_dual]

end BipolarUniversality.Section7.Reversal
