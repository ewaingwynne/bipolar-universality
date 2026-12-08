module

public import Mathlib
public import BipolarUniversality.Infrastructure.Walk7.SumTail
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov

/-!
# Tails of iterated stopping times of an i.i.d. sequence

API.

* `iterTime_tail_le`: for a coordinate stopping time `T`, a.s. finite, with `P(T > t) ≤ C / √t`
  (`t ≥ 1`) under `iidLaw ν`, the `m`-th iterated time satisfies
  `P(iterTime T m > n) ≤ (3 C + 1) m / √n` for all `n ≥ 1`.

The blocks of `iterTime T` are i.i.d. with the law of `T`; only the identical marginal tails are used.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.Walk7

open BipolarBusemann.Infrastructure.Walk

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [Nonempty α]

theorem measurable_block_length {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) (k : ℕ) :
    Measurable fun ω => (block T k ω).length := by
  intro s _
  exact measurableSet_block_preimage hT k {l | l.length ∈ s}

/-- A.e., `iterTime T m` is the (finite) sum of the first `m` block lengths. -/
theorem ae_iterTime_eq_sum_length (ν : Measure α) [IsProbabilityMeasure ν] {T : (ℕ → α) → ℕ∞}
    (hT : IsCoordStoppingTime T) (hfin : ∀ᵐ ω ∂iidLaw ν, T ω ≠ ⊤) (m : ℕ) :
    ∀ᵐ ω ∂iidLaw ν,
      iterTime T m ω = ((∑ k ∈ Finset.range m, (block T k ω).length : ℕ) : ℕ∞) := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun ω => by simp [iterTime_zero]
  | succ m ih =>
    filter_upwards [ih, ae_iterTime_ne_top ν hT hfin (m + 1)] with ω h1 h2
    have hlen := block_length_of_ne_top h2
    rw [Finset.sum_range_succ, Nat.cast_add, ← h1, hlen]
    have hle : iterTime T m ω ≤ iterTime T (m + 1) ω := iterTime_mono T ω (Nat.le_succ m)
    have hne := ne_top_of_le_ne_top h2 hle
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 h2
    rw [← ha, ← hb] at hle ⊢
    have : a ≤ b := by exact_mod_cast hle
    rw [← ENat.natCast_sub, ← Nat.cast_add]
    congr 1; omega

/-- **Tail of iterated stopping times**. -/
theorem iterTime_tail_le (ν : Measure α) [IsProbabilityMeasure ν] {T : (ℕ → α) → ℕ∞}
    (hT : IsCoordStoppingTime T) (hfin : ∀ᵐ ω ∂iidLaw ν, T ω ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t : ℕ, 1 ≤ t → (iidLaw ν).real {ω | (t : ℕ∞) < T ω} ≤ C / √t)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (iidLaw ν).real {ω | (n : ℕ∞) < iterTime T m ω} ≤ (3 * C + 1) * m / √n := by
  have hD : ∀ k, Measurable fun ω => (block T k ω).length := measurable_block_length hT
  have hk : ∀ k, ∀ t : ℕ, 1 ≤ t →
      (iidLaw ν).real {ω | t < (block T k ω).length} ≤ C / √t := by
    intro k t ht
    have hid := identDistrib_block ν hT hfin k
    have hset : MeasurableSet[⊤] {l : List α | t < l.length} := MeasurableSpace.measurableSet_top
    have e : (iidLaw ν) {ω | t < (block T k ω).length} = (iidLaw ν) {ω | t < (block T 0 ω).length} := by
      have := hid.measure_mem_eq hset
      simpa [Set.preimage] using this
    have e0 : (iidLaw ν) {ω | t < (block T 0 ω).length} = (iidLaw ν) {ω | (t : ℕ∞) < T ω} := by
      refine measure_congr ?_
      filter_upwards [hfin] with ω hω
      have h1 : iterTime T 1 ω ≠ ⊤ := by rw [iterTime_one]; exact hω
      have := block_length_of_ne_top (k := 0) h1
      rw [iterTime_one, iterTime_zero, tsub_zero] at this
      apply propext
      show (t < (block T 0 ω).length) ↔ ((t : ℕ∞) < T ω)
      rw [← this]; exact_mod_cast Iff.rfl
    rw [Measure.real, e, e0, ← Measure.real]
    exact htail t ht
  have hs := sumTail_le (P := iidLaw ν) (m := m) (D := fun k ω => (block T k ω).length) hD hC
    (fun i _ => hk i) hn
  refine le_trans (le_of_eq ?_) hs
  refine measureReal_congr ?_
  filter_upwards [ae_iterTime_eq_sum_length ν hT hfin m] with ω hω
  apply propext
  show ((n : ℕ∞) < iterTime T m ω) ↔ n < ∑ k ∈ Finset.range m, (block T k ω).length
  rw [hω]; exact_mod_cast Iff.rfl

end BipolarUniversality.Walk7
