module

public import Mathlib
public import BipolarBusemann.Infrastructure.Walk.Fluct.Persistence

/-!
# Tail of a sum of `m` variables with `t^{-1/2}` tails

API (all statements are for an arbitrary probability space; no independence is needed).

* `sumTail_le`: if `P(D_i > t) ≤ C / √t` for `i < m` and all integers `t ≥ 1`, then
  `P(D_0 + ⋯ + D_{m-1} > n) ≤ (3 C + 1) m / √n` for every `n ≥ 1`.
* `expect_min_le`: `E min(D, n) ≤ 1 + 2 C √n` under the same tail bound.

The proof is the truncation argument: on `{all D_i ≤ n}` the sum equals the sum of the `min (D_i, n)`,
whose mean is `≤ m (1 + 2 C √n)` (Markov), and `P(some D_i > n) ≤ m C / √n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.Walk7

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `min d n = ∑_{t<n} 1[t < d]` as a real number. -/
theorem cast_min_eq_sum (d n : ℕ) :
    ((min d n : ℕ) : ℝ) = ∑ t ∈ Finset.range n, if t < d then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : n < d
    · simp only [h, ite_true]
      have : min d n = n := min_eq_right h.le
      rw [this, min_eq_right (by omega : n + 1 ≤ d)]; push_cast; ring
    · simp only [h, ite_false]
      have : min d (n + 1) = min d n := by omega
      rw [this]; ring

theorem measurableSet_lt_of_measurable {D : Ω → ℕ} (hD : Measurable D) (t : ℕ) :
    MeasurableSet {ω | t < D ω} :=
  measurableSet_lt measurable_const hD

/-- The truncated mean: `E min (D, n) ≤ 1 + 2 C √n`. -/
theorem expect_min_le {D : Ω → ℕ} (hD : Measurable D) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t : ℕ, 1 ≤ t → P.real {ω | t < D ω} ≤ C / √t) (n : ℕ) :
    ∫ ω, ((min (D ω) n : ℕ) : ℝ) ∂P ≤ 1 + 2 * C * √n := by
  have hint : ∀ t, Integrable (fun ω => if t < D ω then (1 : ℝ) else 0) P := fun t => by
    have : (fun ω => if t < D ω then (1 : ℝ) else 0) = Set.indicator {ω | t < D ω} (fun _ => 1) := by
      funext ω; simp [Set.indicator]
    rw [this]; exact (integrable_const _).indicator (measurableSet_lt_of_measurable hD t)
  have hE : ∀ t, ∫ ω, (if t < D ω then (1 : ℝ) else 0) ∂P = P.real {ω | t < D ω} := fun t => by
    have : (fun ω => if t < D ω then (1 : ℝ) else 0) = Set.indicator {ω | t < D ω} (fun _ => 1) := by
      funext ω; simp [Set.indicator]
    rw [this, integral_indicator_const _ (measurableSet_lt_of_measurable hD t)]; simp
  have h1 : ∫ ω, ((min (D ω) n : ℕ) : ℝ) ∂P = ∑ t ∈ Finset.range n, P.real {ω | t < D ω} := by
    simp_rw [cast_min_eq_sum]
    rw [integral_finsetSum _ fun t _ => hint t]
    exact Finset.sum_congr rfl fun t _ => hE t
  rw [h1]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : P.real {ω | 0 < D ω} ≤ 1 := measureReal_le_one
    have h2 : ∑ j ∈ Finset.range n, P.real {ω | j + 1 < D ω} ≤ 2 * C * √n := by
      calc ∑ j ∈ Finset.range n, P.real {ω | j + 1 < D ω}
          ≤ ∑ j ∈ Finset.range n, C * (1 / √((j : ℝ) + 1)) :=
            Finset.sum_le_sum fun j _ => by
              have := htail (j + 1) (by omega)
              push_cast at this
              calc _ ≤ C / √((j : ℝ) + 1) := this
                _ = _ := by ring
        _ = C * ∑ j ∈ Finset.range n, 1 / √((j : ℝ) + 1) := by rw [Finset.mul_sum]
        _ ≤ C * (2 * √n) :=
            mul_le_mul_of_nonneg_left (BipolarBusemann.Infrastructure.Walk.Fluct.sum_inv_sqrt_le n) hC
        _ = 2 * C * √n := by ring
    have hs : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    nlinarith

/-- **Tail of a sum**: `P(D_0 + ⋯ + D_{m-1} > n) ≤ (3 C + 1) m / √n`. -/
theorem sumTail_le {m : ℕ} {D : ℕ → Ω → ℕ} (hD : ∀ i, Measurable (D i)) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ i, i < m → ∀ t : ℕ, 1 ≤ t → P.real {ω | t < D i ω} ≤ C / √t) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | n < ∑ i ∈ Finset.range m, D i ω} ≤ (3 * C + 1) * m / √n := by
  have hn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ √n := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hnr.le
  -- the truncated sum
  set X : Ω → ℝ := fun ω => ∑ i ∈ Finset.range m, ((min (D i ω) n : ℕ) : ℝ) with hX
  have hXm : Measurable X := Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun a : ℕ => ((min a n : ℕ) : ℝ))).comp (hD i)
  have hXb : ∀ ω, |X ω| ≤ m * n := fun ω => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)]
    calc X ω ≤ ∑ i ∈ Finset.range m, (n : ℝ) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast min_le_right _ _
      _ = m * n := by simp
  have hXi : Integrable X P := Integrable.of_bound hXm.aestronglyMeasurable (m * n)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hXb ω)
  have hXn : ∀ ω, 0 ≤ X ω := fun ω => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hEX : ∫ ω, X ω ∂P ≤ m * (1 + 2 * C * √n) := by
    have hI : ∀ i ∈ Finset.range m, Integrable (fun ω => ((min (D i ω) n : ℕ) : ℝ)) P := fun i _ =>
      Integrable.of_bound
        ((measurable_of_countable (fun a : ℕ => ((min a n : ℕ) : ℝ))).comp (hD i)).aestronglyMeasurable n
        (Filter.Eventually.of_forall fun ω => by
          show ‖((min (D i ω) n : ℕ) : ℝ)‖ ≤ n
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ _)
    rw [hX]
    simp only
    rw [integral_finsetSum _ hI]
    calc ∑ i ∈ Finset.range m, ∫ ω, ((min (D i ω) n : ℕ) : ℝ) ∂P
        ≤ ∑ i ∈ Finset.range m, (1 + 2 * C * √n) :=
          Finset.sum_le_sum fun i hi => expect_min_le (hD i) hC (htail i (Finset.mem_range.1 hi)) n
      _ = m * (1 + 2 * C * √n) := by simp [mul_add]
  have hmark : (n : ℝ) * P.real {ω | (n : ℝ) ≤ X ω} ≤ ∫ ω, X ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hXn) hXi n
  -- inclusion of events
  have hsub : {ω | n < ∑ i ∈ Finset.range m, D i ω} ⊆
      (⋃ i ∈ Finset.range m, {ω | n < D i ω}) ∪ {ω | (n : ℝ) ≤ X ω} := by
    intro ω hω
    by_cases h : ∃ i ∈ Finset.range m, n < D i ω
    · left; simpa using h
    · right
      push Not at h
      have : ∑ i ∈ Finset.range m, D i ω = ∑ i ∈ Finset.range m, min (D i ω) n :=
        Finset.sum_congr rfl fun i hi => (min_eq_left (h i hi)).symm
      have h2 : n < ∑ i ∈ Finset.range m, min (D i ω) n := this ▸ hω
      have : (n : ℝ) ≤ X ω := by
        rw [hX]; simp only; exact_mod_cast h2.le
      exact this
  have hU : P.real (⋃ i ∈ Finset.range m, {ω | n < D i ω}) ≤ m * (C / √n) := by
    calc _ ≤ ∑ i ∈ Finset.range m, P.real {ω | n < D i ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range m, C / √n :=
          Finset.sum_le_sum fun i hi => htail i (Finset.mem_range.1 hi) n hn
      _ = m * (C / √n) := by simp
  have hM : P.real {ω | (n : ℝ) ≤ X ω} ≤ m * (1 + 2 * C * √n) / n := by
    rw [le_div_iff₀ hnr]; linarith
  have hmeas_ge : P.real {ω | n < ∑ i ∈ Finset.range m, D i ω} ≤
      P.real (⋃ i ∈ Finset.range m, {ω | n < D i ω}) + P.real {ω | (n : ℝ) ≤ X ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  refine hmeas_ge.trans ?_
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : m * (1 + 2 * C * √n) / n ≤ (m + 2 * C * m) / √n := by
    rw [div_le_div_iff₀ hnr hn0]
    have : (m * (1 + 2 * C * √n)) * √n = (m * √n + 2 * C * m * n) := by
      linear_combination (2 * C * m) * hsq
    rw [this]
    have hsn : √(n : ℝ) ≤ n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsn hm0]
  have hb2 : (m : ℝ) / √n ≥ 0 := by positivity
  have : (m : ℝ) * (C / √n) + (m + 2 * C * m) / √n = (3 * C + 1) * m / √n := by ring
  calc _ ≤ m * (C / √n) + (m + 2 * C * m) / √n := by linarith
    _ = _ := this

end BipolarUniversality.Walk7
