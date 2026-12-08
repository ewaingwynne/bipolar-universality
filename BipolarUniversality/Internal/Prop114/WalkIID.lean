module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarUniversality.Frozen.Defs.drawupMax
public import BipolarUniversality.Internal.Prop114.StepLaw

/-!
# The first coordinate of the walk `Z⁰` as an i.i.d. sequence under `D.lawZ`

Under `D.lawZ` the variables `incX i ξ = L(ξ (i + 1))`, `i : ℕ`, are i.i.d. with law `D.nu.map Lstep`
(centred, variance `σ_L²`), and `L⁰(n) = ∑_{i < n} incX i ξ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open BipolarBusemann BipolarBusemann.Internal.Walk

namespace BipolarUniversality.Prop114

variable (D : DiagWeights)

/-- The `i`-th increment of `L⁰`: `L(ξ (i + 1))`. -/
def incX (i : ℕ) (ξ : ℤ → Step) : ℝ := ((Lstep (ξ ((i : ℤ) + 1)) : ℤ) : ℝ)

theorem measurable_incX (i : ℕ) : Measurable (incX i) := by
  have : incX i = (fun s : Step => ((Lstep s : ℤ) : ℝ)) ∘ (fun ξ : ℤ → Step => ξ ((i : ℤ) + 1)) :=
    rfl
  rw [this]
  exact (measurable_of_countable _).comp (measurable_pi_apply _)

theorem lawZ_map_eval (j : ℤ) : D.lawZ.map (fun ξ : ℤ → Step => ξ j) = D.nu := by
  unfold DiagWeights.lawZ
  exact Measure.infinitePi_map_eval (fun _ : ℤ => D.nu) j

theorem lawZ_map_incX (i : ℕ) :
    D.lawZ.map (incX i) = D.nu.map (fun s : Step => ((Lstep s : ℤ) : ℝ)) := by
  have h := Measure.map_map (μ := D.lawZ) (g := fun s : Step => ((Lstep s : ℤ) : ℝ))
    (f := fun ξ : ℤ → Step => ξ ((i : ℤ) + 1)) (measurable_of_countable _) (measurable_pi_apply _)
  rw [lawZ_map_eval] at h
  exact h.symm

theorem iIndepFun_incX : iIndepFun (fun i ξ => (incX i ξ, (0 : ℝ))) D.lawZ := by
  have h : iIndepFun (fun (j : ℤ) (ξ : ℤ → Step) =>
      (fun s : Step => (((Lstep s : ℤ) : ℝ), (0 : ℝ))) (ξ j)) D.lawZ :=
    iIndepFun_infinitePi (P := fun _ : ℤ => D.nu)
      (X := fun (_ : ℤ) (s : Step) => (((Lstep s : ℤ) : ℝ), (0 : ℝ)))
      (fun _ => measurable_of_countable _)
  have hinj : Function.Injective (fun i : ℕ => (i : ℤ) + 1) := fun a b h => by
    simpa using h
  exact h.precomp hinj

theorem identDistrib_incX (i : ℕ) :
    IdentDistrib (fun ξ => (incX i ξ, (0 : ℝ))) (fun ξ => (incX 0 ξ, (0 : ℝ))) D.lawZ D.lawZ := by
  refine ⟨((measurable_incX i).prodMk measurable_const).aemeasurable,
    ((measurable_incX 0).prodMk measurable_const).aemeasurable, ?_⟩
  have hm : ∀ k, Measurable (fun ξ => (incX k ξ, (0 : ℝ))) := fun k =>
    (measurable_incX k).prodMk measurable_const
  have e : ∀ k, (fun ξ => (incX k ξ, (0 : ℝ))) =
      (fun x : ℝ => (x, (0 : ℝ))) ∘ incX k := fun k => rfl
  rw [e i, e 0, ← Measure.map_map (by fun_prop) (measurable_incX i),
    ← Measure.map_map (by fun_prop) (measurable_incX 0), lawZ_map_incX, lawZ_map_incX]

theorem integral_incX0 : D.lawZ[incX 0] = 0 := by
  have h1 := integral_map (μ := D.lawZ) (measurable_incX 0).aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  have h2 := integral_map (μ := D.nu) (measurable_of_countable
    (fun s : Step => ((Lstep s : ℤ) : ℝ))).aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [lawZ_map_incX] at h1
  rw [h2] at h1
  rw [← h1]
  exact integral_Lstep D

theorem memLp_incX0 : MemLp (incX 0) 2 D.lawZ := by
  have h := memLp_Lstep D
  have h2 := (memLp_map_measure_iff (μ := D.nu) (f := fun s : Step => ((Lstep s : ℤ) : ℝ))
    (g := fun x : ℝ => x) aestronglyMeasurable_id
    (measurable_of_countable _).aemeasurable).2 h
  rw [← lawZ_map_incX D 0] at h2
  exact (memLp_map_measure_iff (μ := D.lawZ) (f := incX 0) (g := fun x : ℝ => x)
    (by rw [lawZ_map_incX]; exact aestronglyMeasurable_id) (measurable_incX 0).aemeasurable).1 h2

theorem variance_incX0 : variance (incX 0) D.lawZ = D.sigmaL ^ 2 := by
  have h1 := variance_map (μ := D.lawZ) (X := fun x : ℝ => x) (Y := incX 0)
    aemeasurable_id (measurable_incX 0).aemeasurable
  have h2 := variance_map (μ := D.nu) (X := fun x : ℝ => x)
    (Y := fun s : Step => ((Lstep s : ℤ) : ℝ)) aemeasurable_id
    (measurable_of_countable _).aemeasurable
  rw [sigmaL_sq]
  rw [lawZ_map_incX] at h1
  rw [h2] at h1
  exact h1.symm

theorem Zwalk_fst_eq_sum (ξ : ℤ → Step) (n : ℕ) :
    (((Zwalk ξ (n : ℤ)).1 : ℤ) : ℝ) = ∑ i ∈ Finset.range n, incX i ξ := by
  induction n with
  | zero => simp [Zwalk, incr]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Zwalk, incr, Nat.cast_nonneg, ite_true, Prod.fst_sum]
    push_cast
    have : Finset.Ioc (0 : ℤ) ((n : ℤ) + 1) = insert ((n : ℤ) + 1) (Finset.Ioc 0 (n : ℤ)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]
    simp [incX, Lstep, Step.vec]

end BipolarUniversality.Prop114

end
