module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Wald
import Mathlib.Algebra.Order.Chebyshev

/-!
# Kolmogorov's maximal inequality for a centered square-integrable skip-free walk

`P(max_{k ≤ m} |S_k| ≥ x) ≤ m σ² / x²` for the walk `S_k = ω 0 + ⋯ + ω (k-1)` under `iidLaw q`,
`q` a `SkipFreeStepLaw`.  Proof: Wald's second identity (dependency `Fluct.Wald`) at the bounded
stopping time `τ = min m (first k with |S_k| ≥ x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.WalkTail

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

variable {x : ℝ} {m : ℕ}

/-- The event `{|S_k| ≥ x}`. -/
def bigAt (x : ℝ) (k : ℕ) (ω : ℕ → ℤ) : Prop := x ≤ |((walkSum k ω : ℤ) : ℝ)|

open Classical in
/-- `min m (first k with |S_k| ≥ x)`. -/
def exitTime (x : ℝ) (m : ℕ) (ω : ℕ → ℤ) : ℕ :=
  if h : ∃ k, k ≤ m ∧ bigAt x k ω then Nat.find h else m

open Classical in
theorem exitTime_le (x : ℝ) (m : ℕ) (ω : ℕ → ℤ) : exitTime x m ω ≤ m := by
  unfold exitTime
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

theorem exitTime_eq_iff (x : ℝ) (m n : ℕ) (ω : ℕ → ℤ) :
    exitTime x m ω = n ↔
      (n < m ∧ bigAt x n ω ∧ ∀ i < n, ¬ bigAt x i ω) ∨ (n = m ∧ ∀ i < m, ¬ bigAt x i ω) := by
  classical
  unfold exitTime
  split_ifs with h
  · rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨⟨hn, hb⟩, hmin⟩
      rcases Nat.lt_or_ge n m with hlt | hge
      · exact Or.inl ⟨hlt, hb, fun i hi => fun hbi => hmin i hi ⟨by omega, hbi⟩⟩
      · have : n = m := le_antisymm hn hge
        subst this
        exact Or.inr ⟨rfl, fun i hi hbi => hmin i hi ⟨by omega, hbi⟩⟩
    · rintro (⟨hlt, hb, hmin⟩ | ⟨rfl, hmin⟩)
      · exact ⟨⟨hlt.le, hb⟩, fun i hi hc => hmin i hi hc.2⟩
      · obtain ⟨k, hk, hb⟩ := h
        rcases Nat.lt_or_ge k n with h' | h'
        · exact absurd hb (hmin k h')
        · have : k = n := le_antisymm hk h'
          subst this
          exact ⟨⟨le_rfl, hb⟩, fun i hi hc => hmin i hi hc.2⟩
  · push Not at h
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, fun i hi => h i hi.le⟩
    · rintro (⟨hlt, hb, -⟩ | ⟨rfl, -⟩)
      · exact absurd hb (h n hlt.le)
      · rfl

theorem isCoordStoppingTime_exitTime (x : ℝ) (m : ℕ) :
    IsCoordStoppingTime (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) := by
  intro n ω ω' h
  simp only [Set.mem_ofPred_eq, Nat.cast_inj, exitTime_eq_iff]
  have hw : ∀ i ≤ n, walkSum i ω = walkSum i ω' := fun i hi =>
    walkSum_congr (fun l hl => h l (by omega))
  have hb : ∀ i ≤ n, bigAt x i ω ↔ bigAt x i ω' := fun i hi => by
    simp only [bigAt, hw i hi]
  have h1 : (n < m ∧ bigAt x n ω ∧ ∀ i < n, ¬ bigAt x i ω) ↔
      (n < m ∧ bigAt x n ω' ∧ ∀ i < n, ¬ bigAt x i ω') :=
    and_congr Iff.rfl (and_congr (hb n le_rfl) (forall_congr' fun i => imp_congr_right fun hi =>
      not_congr (hb i hi.le)))
  by_cases hnm : n = m
  · subst hnm
    have h2 : (∀ i < n, ¬ bigAt x i ω) ↔ (∀ i < n, ¬ bigAt x i ω') :=
      forall_congr' fun i => imp_congr_right fun hi => not_congr (hb i hi.le)
    simp only [lt_irrefl, false_and, false_or, true_and, h2]
  · simp only [hnm, false_and, or_false, h1]

theorem bigAt_exitTime {ω : ℕ → ℤ} (hω : ∃ k, k ≤ m ∧ bigAt x k ω) :
    bigAt x (exitTime x m ω) ω := by
  have h := (exitTime_eq_iff x m (exitTime x m ω) ω).1 rfl
  rcases h with ⟨-, hb, -⟩ | ⟨hn, hmin⟩
  · exact hb
  · obtain ⟨k, hk, hb⟩ := hω
    rcases Nat.lt_or_ge k m with h' | h'
    · exact absurd hb (hmin k h')
    · have : k = m := le_antisymm hk h'
      subst this
      rw [hn]; exact hb

theorem measurable_walkSum' (k : ℕ) : Measurable (fun ω : ℕ → ℤ => ((walkSum k ω : ℤ) : ℝ)) := by
  simp only [walkSum, Int.cast_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun a : ℤ => (a : ℝ))).comp (measurable_pi_apply i)

theorem measurableSet_exists_big (x : ℝ) (m : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | ∃ k, k ≤ m ∧ bigAt x k ω} := by
  have : {ω : ℕ → ℤ | ∃ k, k ≤ m ∧ bigAt x k ω} =
      ⋃ k ∈ Finset.range (m + 1), {ω | x ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, bigAt, exists_prop]
    constructor
    · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
    · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_walkSum' k))

variable {q : Measure ℤ} [h : SkipFreeStepLaw q]

/-- **Kolmogorov's inequality** for a centered square-integrable skip-free walk. -/
theorem kolmogorov_skipFree (hx : 0 < x) (m : ℕ) :
    x ^ 2 * (iidLaw q).real {ω | ∃ k, k ≤ m ∧ bigAt x k ω} ≤ m * stepVar q := by
  have hτ := isCoordStoppingTime_exitTime x m
  have hN : ∀ ω, (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) ω ≤ m := fun ω => by
    change ((exitTime x m ω : ℕ) : ℕ∞) ≤ m
    exact_mod_cast exitTime_le x m ω
  have hw := wald_sq_integral (p := q) hτ hN
  simp only [ENat.toNat_natCast] at hw
  set E := {ω : ℕ → ℤ | ∃ k, k ≤ m ∧ bigAt x k ω} with hE
  have hEm : MeasurableSet E := measurableSet_exists_big x m
  have hws := walkSum_stop hN
  simp only [ENat.toNat_natCast] at hws
  set Sτ : (ℕ → ℤ) → ℝ := fun ω => (walkSum (exitTime x m ω) ω : ℝ) with hSτ
  have hSτ' : ∀ ω, Sτ ω = ∑ i ∈ Finset.range m,
      stopInd (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) i ω * (ω i : ℝ) := fun ω => hws ω
  have hmeas : Measurable fun ω => Sτ ω ^ 2 := by
    have : (fun ω => Sτ ω ^ 2) = fun ω => (∑ i ∈ Finset.range m,
        stopInd (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) i ω * (ω i : ℝ)) ^ 2 := by
      funext ω; rw [hSτ']
    rw [this]
    refine (Finset.measurable_sum _ fun i _ => ?_).pow_const 2
    exact (measurable_stopInd hτ i).mul
      ((measurable_of_countable (fun a : ℤ => (a : ℝ))).comp (measurable_pi_apply i))
  have hint : Integrable (fun ω => Sτ ω ^ 2) (iidLaw q) := by
    have hI : Integrable (fun ω : ℕ → ℤ => (m : ℝ) * ∑ i ∈ Finset.range m, (ω i : ℝ) ^ 2)
        (iidLaw q) := (integrable_finsetSum _ fun i _ => integrable_coord_sq (p := q) i).const_mul _
    refine hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hSτ']
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.range m)).trans ?_
    simp only [Finset.card_range]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg m)
    have h0 := stopInd_nonneg (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) i ω
    have h1 := stopInd_le_one (fun ω => ((exitTime x m ω : ℕ) : ℕ∞)) i ω
    rw [mul_pow]
    nlinarith [sq_nonneg (ω i : ℝ), mul_nonneg h0 (sq_nonneg (ω i : ℝ))]
  have h1 : ∫ ω, E.indicator (fun _ => x ^ 2) ω ∂(iidLaw q) ≤ ∫ ω, Sτ ω ^ 2 ∂(iidLaw q) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg x) ω) hint (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hb := bigAt_exitTime hω
      simp only [bigAt] at hb
      rw [hSτ]
      simp only
      calc x ^ 2 ≤ |((walkSum (exitTime x m ω) ω : ℤ) : ℝ)| ^ 2 :=
            pow_le_pow_left₀ hx.le hb 2
        _ = _ := sq_abs _
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  have h2 : ∫ ω, ((exitTime x m ω : ℕ) : ℝ) ∂(iidLaw q) ≤ m := by
    have : ∫ ω, ((exitTime x m ω : ℕ) : ℝ) ∂(iidLaw q) ≤ ∫ _ω, (m : ℝ) ∂(iidLaw q) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
      show ((exitTime x m ω : ℕ) : ℝ) ≤ (m : ℝ)
      exact_mod_cast exitTime_le x m ω
    simpa using this
  rw [integral_indicator_const _ hEm, smul_eq_mul] at h1
  have hσ0 : 0 ≤ stepVar q := integral_nonneg fun a => sq_nonneg _
  have h3 : (∫ ω, Sτ ω ^ 2 ∂(iidLaw q)) = stepVar q * ∫ ω, ((exitTime x m ω : ℕ) : ℝ) ∂(iidLaw q) := hw
  rw [Measure.real] at *
  calc x ^ 2 * ((iidLaw q) E).toReal = ((iidLaw q) E).toReal * x ^ 2 := mul_comm _ _
    _ ≤ _ := h1
    _ = stepVar q * ∫ ω, ((exitTime x m ω : ℕ) : ℝ) ∂(iidLaw q) := h3
    _ ≤ stepVar q * m := mul_le_mul_of_nonneg_left h2 hσ0
    _ = m * stepVar q := mul_comm _ _

end BipolarUniversality.WalkTail
