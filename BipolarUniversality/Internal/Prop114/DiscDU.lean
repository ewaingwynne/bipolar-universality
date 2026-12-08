module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.drawupMax
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Internal.Walk.StepBasic

/-!
# The discrete maximal drawup `D_n`: characterisation and measurability
-/

@[expose] public section

noncomputable section

open MeasureTheory
open BipolarBusemann BipolarBusemann.Internal.Walk

namespace BipolarUniversality.Prop114

theorem drawupMax_ge (ξ : ℤ → Step) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (Zwalk ξ k).1 - (Zwalk ξ j).1 ≤ drawupMax ξ n := by
  unfold drawupMax
  refine le_trans ?_ (Finset.le_sup' (fun t : ℕ => (Zwalk ξ t).1 -
    (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1) (Finset.mem_range.2
      (Nat.lt_succ_of_le hkn)))
  have : (Finset.range (k + 1)).inf' ⟨0, by simp⟩ (fun u => (Zwalk ξ u).1) ≤ (Zwalk ξ j).1 :=
    Finset.inf'_le (fun u : ℕ => (Zwalk ξ u).1) (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))
  omega

theorem drawupMax_attained (ξ : ℤ → Step) (n : ℕ) :
    ∃ j k : ℕ, j ≤ k ∧ k ≤ n ∧ (Zwalk ξ k).1 - (Zwalk ξ j).1 = drawupMax ξ n := by
  unfold drawupMax
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
    (fun t : ℕ => (Zwalk ξ t).1 -
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_inf' (⟨0, by simp⟩ : (Finset.range (k + 1)).Nonempty)
    (fun u : ℕ => (Zwalk ξ u).1)
  refine ⟨j, k, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · rw [hk']
    simp only [hj']

theorem drawupMax_nonneg (ξ : ℤ → Step) (n : ℕ) : 0 ≤ drawupMax ξ n := by
  have := drawupMax_ge ξ n (j := 0) (k := 0) le_rfl (Nat.zero_le n)
  simpa using this

theorem measurable_Zwalk_fst (t : ℕ) : Measurable (fun ξ : ℤ → Step => (Zwalk ξ (t : ℤ)).1) := by
  have : (fun ξ : ℤ → Step => (Zwalk ξ (t : ℤ)).1) =
      fun ξ => ∑ k ∈ Finset.Ioc (0 : ℤ) t, (ξ k).vec.1 := by
    funext ξ
    simp [Zwalk, incr, Prod.fst_sum]
  rw [this]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_of_countable (fun s : Step => s.vec.1)).comp (measurable_pi_apply k)

theorem measurable_drawupMax (n : ℕ) : Measurable (fun ξ : ℤ → Step => drawupMax ξ n) := by
  have hinf : ∀ t : ℕ, Measurable (fun ξ : ℤ → Step =>
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u : ℕ => (Zwalk ξ u).1) := by
    intro t
    have h : Measurable ((Finset.range (t + 1)).inf' ⟨0, by simp⟩
        (fun (u : ℕ) (ξ : ℤ → Step) => (Zwalk ξ u).1)) :=
      Finset.inf'_induction (p := fun f : (ℤ → Step) → ℤ => Measurable f)
        (H := ⟨0, by simp⟩) (f := (fun (u : ℕ) (ξ : ℤ → Step) => (Zwalk ξ u).1))
        (fun _ hf _ hg => hf.inf hg) (fun u _ => measurable_Zwalk_fst u)
    convert h using 1
    ext ξ
    exact (Finset.inf'_apply (s := Finset.range (t + 1)) (H := ⟨0, by simp⟩)
      (f := fun (u : ℕ) (ξ : ℤ → Step) => (Zwalk ξ u).1) ξ).symm
  have h := Finset.measurable_sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
    (f := fun (t : ℕ) (ξ : ℤ → Step) => (Zwalk ξ t).1 -
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u : ℕ => (Zwalk ξ u).1)
    (fun t _ => (measurable_Zwalk_fst t).sub (hinf t))
  unfold drawupMax
  convert h using 1
  ext ξ
  exact (Finset.sup'_apply (s := Finset.range (n + 1)) (H := ⟨0, by simp⟩)
    (f := fun (t : ℕ) (ξ : ℤ → Step) => (Zwalk ξ t).1 -
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u : ℕ => (Zwalk ξ u).1) ξ).symm

end BipolarUniversality.Prop114

end
