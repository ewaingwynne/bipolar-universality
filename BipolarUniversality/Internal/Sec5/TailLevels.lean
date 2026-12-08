/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.TailUniform

/-!
# Tails of the levels of a process with i.i.d. non-negative increments

Packaging of (5.42) and (5.46) (`paper.txt:L3395-3499`): if `S 0 = 0` a.s., the increments
`D_r = S (r+1) - S r` are independent, identically distributed, a.s. non-negative and `D_0` has the
tail constant `c`, then `S a` has the tail constant `a c`, and `P(S a > k) ≤ C a k^{-ν}` uniformly
(`tail_levels`).  Also the transfer of tails to the product space `μ ⊗ μ` (`TailLim.comp_fst`,
`TailLim.comp_snd`).
-/

@[expose] public section

namespace BipolarUniversality.Sec5

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

section

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem measureReal_congr_ae_set {s t : Set Ω} (h : s =ᵐ[μ] t) : μ.real s = μ.real t :=
  measureReal_congr h

/-- Tails and uniform bounds of the levels of a process with i.i.d. non-negative increments. -/
theorem tail_levels {S : ℕ → Ω → ℝ} {ν c : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hS0 : S 0 =ᵐ[μ] 0) (hmeas : ∀ r, Measurable (S r))
    (hD0 : ∀ r, 0 ≤ᵐ[μ] fun ω => S (r + 1) ω - S r ω)
    (hind : iIndepFun (fun r ω => S (r + 1) ω - S r ω) μ)
    (hid : ∀ r, IdentDistrib (fun ω => S (r + 1) ω - S r ω) (fun ω => S 1 ω - S 0 ω) μ μ)
    (hc : TailLim μ (fun ω => S 1 ω - S 0 ω) ν c) :
    (∀ a : ℕ, TailLim μ (S a) ν (a * c)) ∧ (∀ a : ℕ, 0 ≤ᵐ[μ] S a) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ) (k : ℝ), 1 ≤ k → μ.real {ω | k < S a ω} ≤ C * a * k ^ (-ν) := by
  set D : ℕ → Ω → ℝ := fun r ω => S (r + 1) ω - S r ω with hD
  have hDmeas : ∀ r, Measurable (D r) := fun r => (hmeas (r + 1)).sub (hmeas r)
  have hDtail : ∀ r, TailLim μ (D r) ν c := by
    intro r
    have : ∀ k : ℝ, μ.real {ω | k < D r ω} = μ.real {ω | k < S 1 ω - S 0 ω} := by
      intro k
      exact congrArg ENNReal.toReal ((hid r).measure_mem_eq (measurableSet_Ioi (a := k)))
    unfold TailLim at hc ⊢
    simpa only [this] using hc
  have hsum : ∀ a : ℕ, S a =ᵐ[μ] ∑ r ∈ Finset.range a, D r := by
    intro a
    induction a with
    | zero => simpa using hS0
    | succ a ih =>
      filter_upwards [ih] with ω hω
      rw [Finset.sum_range_succ, Pi.add_apply, ← hω]
      simp only [hD]
      ring
  have hnnD : ∀ r, 0 ≤ᵐ[μ] D r := hD0
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (TailLim.sum hν0 hDmeas hnnD hind hDtail a).congr_ae (hsum a).symm
  · intro a
    have h := ae_all_iff.2 (fun r : ℕ => hnnD r)
    filter_upwards [hsum a, h] with ω h1 h2
    rw [h1]
    simp only [Pi.zero_apply, Finset.sum_apply]
    exact Finset.sum_nonneg fun r _ => h2 r
  · obtain ⟨K, hK, hKt⟩ := (hDtail 0).exists_bound hν0
    obtain ⟨C, hC0, hC⟩ := tail_sum_bound hν0 hν1 hK hDmeas hnnD (μ := μ)
      (fun r t ht => by
        have : μ.real {ω | t < D r ω} = μ.real {ω | t < D 0 ω} :=
          congrArg ENNReal.toReal ((hid r).measure_mem_eq (measurableSet_Ioi (a := t)))
        rw [this]; exact hKt t ht)
    refine ⟨C, hC0, fun a k hk => ?_⟩
    have hs : {ω | k < S a ω} =ᵐ[μ] {ω | k < ∑ r ∈ Finset.range a, D r ω} := by
      filter_upwards [hsum a] with ω hω
      simp only [Finset.sum_apply] at hω
      simp only [hω]
    rw [measureReal_congr hs]
    exact hC a k hk

end

section

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {μ' : Measure Ω'} [IsProbabilityMeasure μ']

omit [IsProbabilityMeasure μ] in
theorem prod_real_fst {s : Set Ω} :
    (μ.prod μ').real {ω | ω.1 ∈ s} = μ.real s := by
  have : {ω : Ω × Ω' | ω.1 ∈ s} = s ×ˢ Set.univ := by ext; simp
  rw [this, Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl

theorem prod_real_snd {s : Set Ω'} :
    (μ.prod μ').real {ω | ω.2 ∈ s} = μ'.real s := by
  have : {ω : Ω × Ω' | ω.2 ∈ s} = Set.univ ×ˢ s := by ext; simp
  rw [this, Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl

omit [IsProbabilityMeasure μ] in
theorem TailLim.comp_fst {P : Ω → ℝ} {ν c : ℝ} (h : TailLim μ P ν c) :
    TailLim (μ.prod μ') (fun ω => P ω.1) ν c := by
  unfold TailLim at *
  have : ∀ k : ℝ, (μ.prod μ').real {ω | k < P ω.1} = μ.real {ω | k < P ω} := fun k =>
    prod_real_fst (s := {ω | k < P ω})
  simpa only [this] using h

theorem TailLim.comp_snd {Q : Ω' → ℝ} {ν c : ℝ} (h : TailLim μ' Q ν c) :
    TailLim (μ.prod μ') (fun ω => Q ω.2) ν c := by
  unfold TailLim at *
  have : ∀ k : ℝ, (μ.prod μ').real {ω | k < Q ω.2} = μ'.real {ω | k < Q ω} := fun k =>
    prod_real_snd (s := {ω | k < Q ω})
  simpa only [this] using h

end

end BipolarUniversality.Sec5
