module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov

/-!
# Optional stopping at bounded stopping times for i.i.d. sequences (Sec7Base)

For an i.i.d. sequence `ω : ℕ → α` with law `iidLaw ν` and a mean-zero integrable `f : α → ℝ`, the stopped
sum `∑_{i < n ∧ T} f (ω i)` has expectation `0` for every coordinate stopping time `T`.  This is the optional
stopping step in the proof of Lemma 7.1 (`paper.txt:L4682-4690`); it is the `α`-valued version of the
`ℤ`-valued Wald identity of the dependency, proved here by the same independence argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BipolarBusemann.Infrastructure.Walk

namespace BipolarUniversality.Sec7Base

variable {α : Type*}

/-- A function of the first `j` coordinates is measurable. -/
theorem measurable_of_depsBelow' [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [Nonempty α] (j : ℕ) {β : Type*} [MeasurableSpace β] {f : (ℕ → α) → β}
    (hf : ∀ ω ω' : ℕ → α, (∀ i < j, ω i = ω' i) → f ω = f ω') : Measurable f := by
  have hfe : f = (f ∘ extendPrefix (Classical.arbitrary α) j) ∘ prefixFn j := by
    funext ω
    exact hf _ _ fun i hi => by simp [extendPrefix, prefixFn, hi]
  rw [hfe]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

theorem indepFun_prefix_coord' [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (j : ℕ) :
    IndepFun (prefixFn (α := α) j) (fun ω : ℕ → α => ω j) (iidLaw ν) := by
  have : Nonempty α := (MeasureTheory.nonempty_of_isProbabilityMeasure ν)
  rw [IndepFun_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hA : DepsBelow j (prefixFn (α := α) j ⁻¹' s) := by
    intro ω ω' h
    have : prefixFn (α := α) j ω = prefixFn j ω' := funext fun i => h i i.2
    simp [this]
  have hAm : MeasurableSet (prefixFn (α := α) j ⁻¹' s) :=
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ) : Measurable (prefixFn (α := α) j)) hs
  have hB : MeasurableSet {ω : ℕ → α | ω 0 ∈ t} := (measurable_pi_apply 0) ht
  have key := prob_inter_shiftN ν hA hAm (Classical.arbitrary α) hB
  have e1 : (fun ω : ℕ → α => ω j) ⁻¹' t = shiftN j ⁻¹' {ω : ℕ → α | ω 0 ∈ t} := by
    ext ω; simp [shiftN]
  rw [e1, key, (measurePreserving_shiftN ν j).measure_preimage hB.nullMeasurableSet]

/-- Integral of a function of the first `j` coordinates times a function of the `j`-th. -/
theorem integral_depsBelow_mul' [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (j : ℕ) {f : (ℕ → α) → ℝ}
    (hf : ∀ ω ω' : ℕ → α, (∀ i < j, ω i = ω' i) → f ω = f ω') (g : α → ℝ) :
    ∫ ω, f ω * g (ω j) ∂(iidLaw ν) = (∫ ω, f ω ∂(iidLaw ν)) * ∫ a, g a ∂ν := by
  have : Nonempty α := (MeasureTheory.nonempty_of_isProbabilityMeasure ν)
  have hfe : f = (f ∘ extendPrefix (Classical.arbitrary α) j) ∘ prefixFn j := by
    funext ω
    exact hf _ _ fun i hi => by simp [extendPrefix, prefixFn, hi]
  have hind := (indepFun_prefix_coord' ν j).comp
    (φ := f ∘ extendPrefix (Classical.arbitrary α) j) (ψ := g)
    (measurable_of_countable _) (measurable_of_countable _)
  have hfm : Measurable f := measurable_of_depsBelow' j hf
  have := hind.integral_fun_mul_eq_mul_integral (by rw [← hfe]; exact hfm.aestronglyMeasurable)
    ((measurable_of_countable g).comp (measurable_pi_apply j)).aestronglyMeasurable
  have e2 : ∫ ω, g (ω j) ∂(iidLaw ν) = ∫ a, g a ∂ν := by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).map_eq
    rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
    rw [this]
  rw [← e2]
  have hfe' : ∀ ω, f (extendPrefix (Classical.arbitrary α) j (prefixFn j ω)) = f ω :=
    fun ω => (congrFun hfe ω).symm
  simpa only [Function.comp_def, hfe'] using this

/-- `1{i < T}` as a real number. -/
def stopIndG (T : (ℕ → α) → ℕ∞) (i : ℕ) (ω : ℕ → α) : ℝ := if (i : ℕ∞) < T ω then 1 else 0

theorem lt_congr_of_stopping {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) (i : ℕ)
    {ω ω' : ℕ → α} (hω : ∀ k < i, ω k = ω' k) : (i : ℕ∞) < T ω ↔ (i : ℕ∞) < T ω' := by
  have key : ∀ {ω ω' : ℕ → α}, (∀ k < i, ω k = ω' k) → T ω ≤ i → T ω' ≤ i := by
    intro ω ω' hω hle
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, m ≤ i ∧ T ω = m := by
      have : T ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 this
      exact ⟨m, by exact_mod_cast (hm ▸ hle), hm.symm⟩
    have := (hT m ω ω' (fun k hk => hω k (by omega))).1 hm'
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; exact_mod_cast hm
  rw [← not_le, ← not_le]
  exact not_congr ⟨key hω, key fun k hk => (hω k hk).symm⟩

theorem stopIndG_dep {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) (i : ℕ) :
    ∀ ω ω' : ℕ → α, (∀ k < i, ω k = ω' k) → stopIndG T i ω = stopIndG T i ω' := by
  intro ω ω' hω
  unfold stopIndG
  simp only [lt_congr_of_stopping hT i hω]

theorem stopIndG_nonneg (T : (ℕ → α) → ℕ∞) (i : ℕ) (ω : ℕ → α) : 0 ≤ stopIndG T i ω := by
  unfold stopIndG; split_ifs <;> norm_num

theorem stopIndG_le_one (T : (ℕ → α) → ℕ∞) (i : ℕ) (ω : ℕ → α) : stopIndG T i ω ≤ 1 := by
  unfold stopIndG; split_ifs <;> norm_num

/-- The stopped sum `∑_{i < n ∧ T} g (ω i)`, written with indicators. -/
theorem sum_range_min_eq (T : (ℕ → α) → ℕ∞) (g : α → ℝ) (n : ℕ) (ω : ℕ → α) :
    ∑ i ∈ Finset.range (min (n : ℕ∞) (T ω)).toNat, g (ω i) =
      ∑ i ∈ Finset.range n, stopIndG T i ω * g (ω i) := by
  have e : ∀ i ∈ Finset.range n, stopIndG T i ω * g (ω i) =
      if i < (min (n : ℕ∞) (T ω)).toNat then g (ω i) else 0 := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    unfold stopIndG
    by_cases h : (i : ℕ∞) < T ω
    · have : i < (min (n : ℕ∞) (T ω)).toNat := by
        have h1 : (i : ℕ∞) < min (n : ℕ∞) (T ω) := lt_min (by exact_mod_cast hi') h
        have h2 : min (n : ℕ∞) (T ω) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
        rw [← hm] at h1 ⊢
        simpa using h1
      simp [h, this]
    · have : ¬ i < (min (n : ℕ∞) (T ω)).toNat := by
        have h2 : min (n : ℕ∞) (T ω) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
        have hm' : (m : ℕ∞) ≤ T ω := by rw [hm]; exact min_le_right _ _
        have : ¬ (i : ℕ∞) < m := fun hlt => h (lt_of_lt_of_le hlt hm')
        rw [← hm]
        simpa using (by exact_mod_cast this : ¬ i < m)
      simp [h, this]
  rw [Finset.sum_congr rfl e]
  have h2 : min (n : ℕ∞) (T ω) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
  have hmn : m ≤ n := by
    have : (m : ℕ∞) ≤ n := by rw [hm]; exact min_le_left _ _
    exact_mod_cast this
  rw [← hm, ENat.toNat_natCast]
  rw [← Finset.sum_range_add_sum_Ico _ hmn]
  have h1 : ∑ i ∈ Finset.range m, (if i < m then g (ω i) else 0) = ∑ i ∈ Finset.range m, g (ω i) :=
    Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
  have h3 : ∑ i ∈ Finset.Ico m n, (if i < m then g (ω i) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_Ico.1 hi).1]
  rw [h1, h3, add_zero]

theorem measurable_stopIndG [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [Nonempty α]
    {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) (i : ℕ) :
    Measurable (stopIndG T i) :=
   measurable_of_depsBelow' i (stopIndG_dep hT i)

/-- **Optional stopping** at the bounded stopping time `n ∧ T`: if `f` is integrable with mean zero, then the
stopped sum `∑_{i < n ∧ T} f (ω i)` is integrable with expectation `0`. -/
theorem integral_stopped_sum [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {ν : Measure α} [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Integrable f ν) (h0 : ∫ a, f a ∂ν = 0)
    {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) (n : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range (min (n : ℕ∞) (T ω)).toNat, f (ω i)) (iidLaw ν) ∧
    ∫ ω, ∑ i ∈ Finset.range (min (n : ℕ∞) (T ω)).toNat, f (ω i) ∂(iidLaw ν) = 0 := by
  have : Nonempty α := (MeasureTheory.nonempty_of_isProbabilityMeasure ν)
  simp_rw [sum_range_min_eq T f n]
  have hcoord : ∀ j : ℕ, Integrable (fun ω : ℕ → α => f (ω j)) (iidLaw ν) := fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).integrable_comp_of_integrable
      (g := f) hf
  have hint : ∀ i, Integrable (fun ω => stopIndG T i ω * f (ω i)) (iidLaw ν) := by
    intro i
    refine (hcoord i).norm.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((measurable_stopIndG hT i).mul
        ((measurable_of_countable f).comp (measurable_pi_apply i))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (stopIndG_nonneg _ _ _)]
      calc stopIndG T i ω * ‖f (ω i)‖ ≤ 1 * ‖f (ω i)‖ :=
            mul_le_mul_of_nonneg_right (stopIndG_le_one _ _ _) (norm_nonneg _)
        _ = ‖f (ω i)‖ := one_mul _
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_depsBelow_mul' ν i (stopIndG_dep hT i) f, h0, mul_zero]

end BipolarUniversality.Sec7Base

end
