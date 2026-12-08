module

public import BipolarUniversality.Infrastructure.WalkTail.AbsMoment
public import BipolarBusemann.Infrastructure.Walk.Fluct.Persistence

/-!
# The first strict ascending ladder time of a skip-free centered walk: `P(τ > n) ≤ C / √n`

For an upward skip-free centered square-integrable integer walk (`SkipFreeStepLaw p`), `negProb p n =
P(S_1 ≤ 0, …, S_n ≤ 0) = P(τ > n)` with `τ` the first time the walk is positive.  The first-maximum
decomposition `∑_{k ≤ n} a_k b_{n-k} = 1` (dependency `Fluct.Reversal`) and monotonicity of `b` give
`b_n (1 + E R_n) ≤ 1` for the number `R_n` of strict records up to time `n`; skip-freeness gives
`R_n ≥ S_n^+`, so `E R_n ≥ E |S_n| / 2 ≥ c √n` (`exists_abs_moment_lower`).  Hence `negProb_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.WalkTail

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- The number of strict records `k ∈ [1, n]` (as a real number). -/
def recCount (n : ℕ) (ω : ℕ → ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, (maxEvent (k + 1)).indicator (fun _ => (1 : ℝ)) ω

theorem recCount_succ (n : ℕ) (ω : ℕ → ℤ) :
    recCount (n + 1) ω = recCount n ω + (maxEvent (n + 1)).indicator (fun _ => (1 : ℝ)) ω := by
  simp [recCount, Finset.sum_range_succ]

theorem recCount_nonneg (n : ℕ) (ω : ℕ → ℤ) : 0 ≤ recCount n ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- For a path with all steps `≤ 1`, every partial sum up to `n` is at most the record count. -/
theorem walkSum_le_recCount {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) (n : ℕ) :
    ∀ j, j ≤ n → ((walkSum j ω : ℤ) : ℝ) ≤ recCount n ω := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [recCount]
  | succ n ih =>
    intro j hj
    rw [recCount_succ]
    have hind := Set.indicator_nonneg (s := maxEvent (n + 1)) (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) ω
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · have := ih j (by omega); linarith
    · obtain rfl : j = n + 1 := by omega
      by_cases hr : ω ∈ maxEvent (n + 1)
      · rw [Set.indicator_of_mem hr]
        have h1 := ih n le_rfl
        have h2 : walkSum (n + 1) ω ≤ walkSum n ω + 1 := by rw [walkSum_succ]; have := hω n; omega
        have : ((walkSum (n + 1) ω : ℤ) : ℝ) ≤ ((walkSum n ω : ℤ) : ℝ) + 1 := by exact_mod_cast h2
        linarith
      · rw [Set.indicator_of_notMem hr]
        simp only [maxEvent, Set.mem_ofPred_eq, not_forall, not_lt] at hr
        obtain ⟨i, hi, hle⟩ := hr
        have := ih i (by omega)
        have : ((walkSum (n + 1) ω : ℤ) : ℝ) ≤ ((walkSum i ω : ℤ) : ℝ) := by exact_mod_cast hle
        linarith

variable {p : Measure ℤ}

theorem integral_recCount [IsProbabilityMeasure p] (n : ℕ) :
    ∫ ω, recCount n ω ∂(iidLaw p) = ∑ k ∈ Finset.range n, posProb p (k + 1) := by
  unfold recCount
  rw [integral_finsetSum _ fun k _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_maxEvent (k + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (measurableSet_maxEvent (k + 1)), posProb_eq_maxEvent]
  simp

theorem measurable_recCount (n : ℕ) : Measurable (recCount n) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_maxEvent (k + 1))

/-- `b_n (1 + ∑_{k=1}^n a_k) ≤ 1`. -/
theorem negProb_mul_le [IsProbabilityMeasure p] (n : ℕ) :
    negProb p n * (1 + ∑ k ∈ Finset.range n, posProb p (k + 1)) ≤ 1 := by
  have h1 := sum_posProb_mul_negProb (p := p) n
  have h2 : ∑ k ∈ Finset.range (n + 1), posProb p k * negProb p n ≤
      ∑ k ∈ Finset.range (n + 1), posProb p k * negProb p (n - k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (negProb_anti (by omega)) (posProb_nonneg k)
  rw [h1, ← Finset.sum_mul, Finset.sum_range_succ', posProb_zero] at h2
  linarith

variable [h : SkipFreeStepLaw p]

/-- `E |S_n| = 2 E S_n^+ ≤ 2 E R_n`. -/
theorem integral_abs_walkSum_le (n : ℕ) :
    ∫ ω, |((walkSum n ω : ℤ) : ℝ)| ∂(iidLaw p) ≤ 2 * ∫ ω, recCount n ω ∂(iidLaw p) := by
  have iS : Integrable (fun ω : ℕ → ℤ => ((walkSum n ω : ℤ) : ℝ)) (iidLaw p) := integrable_walkSum n
  have iR : Integrable (recCount n) (iidLaw p) :=
    Integrable.of_bound (measurable_recCount n).aestronglyMeasurable n
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (recCount_nonneg n ω)]
        unfold recCount
        calc ∑ k ∈ Finset.range n, (maxEvent (k + 1)).indicator (fun _ => (1 : ℝ)) ω
            ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
              Set.indicator_le_self' (fun _ _ => zero_le_one) ω |>.trans (le_refl _)
          _ = n := by simp)
  have hmean : ∫ ω, ((walkSum n ω : ℤ) : ℝ) ∂(iidLaw p) = 0 := by
    have := integral_pSum (p := p) (f := fun a : ℤ => (a : ℝ)) SkipFreeStepLaw.integrable_id
      h.integral_id n
    simpa [pSum, walkSum] using this
  have hae := ae_forall_le_one (p := p)
  -- |S| = 2 (S ⊔ 0) - S ≤ 2 R - S
  have : ∫ ω, |((walkSum n ω : ℤ) : ℝ)| ∂(iidLaw p) ≤
      ∫ ω, (2 * recCount n ω - ((walkSum n ω : ℤ) : ℝ)) ∂(iidLaw p) := by
    refine integral_mono_ae iS.abs ((iR.const_mul 2).sub iS) ?_
    filter_upwards [hae] with ω hω
    have hr := walkSum_le_recCount hω n n le_rfl
    have h0 := recCount_nonneg n ω
    rcases abs_cases ((walkSum n ω : ℤ) : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  rw [integral_sub (iR.const_mul 2) iS, integral_const_mul, hmean] at this
  linarith

/-- **`P(τ > n) ≤ C n^{-1/2}`** for the first strict ascending ladder time of a skip-free centered walk:
`negProb p n = P(S_1 ≤ 0, …, S_n ≤ 0)`. -/
theorem negProb_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → negProb p n ≤ C / √n := by
  obtain ⟨c, hc, N, hN⟩ := exists_abs_moment_lower (p := p) SkipFreeStepLaw.integrable_id
    h.integrable_sq h.integral_id SkipFreeStepLaw.stepVar_pos
  refine ⟨max (2 / c) (√(N : ℝ)) + 1, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hb1 := negProb_le_one (p := p) n
  have hb0 := negProb_nonneg (p := p) n
  set C := max (2 / c) (√(N : ℝ)) + 1 with hC
  rcases Nat.lt_or_ge n N with hlt | hge
  · rw [le_div_iff₀ hn0]
    have : √(n : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)
    have : √(N : ℝ) ≤ C := by rw [hC]; linarith [le_max_right (2 / c) (√(N : ℝ))]
    nlinarith
  · have hE : c * √n ≤ 2 * ∫ ω, recCount n ω ∂(iidLaw p) :=
      (hN n hge).trans (integral_abs_walkSum_le n)
    have hR : ∫ ω, recCount n ω ∂(iidLaw p) = ∑ k ∈ Finset.range n, posProb p (k + 1) :=
      integral_recCount n
    have hm := negProb_mul_le (p := p) n
    rw [← hR] at hm
    have hsum : c * √n / 2 ≤ ∫ ω, recCount n ω ∂(iidLaw p) := by linarith
    have hpos : 0 < c * √n / 2 := by positivity
    have h1 : negProb p n * (c * √n / 2) ≤ 1 := by
      calc _ ≤ negProb p n * (1 + ∫ ω, recCount n ω ∂(iidLaw p)) :=
            mul_le_mul_of_nonneg_left (by linarith) hb0
        _ ≤ 1 := hm
    rw [le_div_iff₀ hn0]
    have h2 : 2 / c ≤ C := by rw [hC]; linarith [le_max_left (2 / c) (√(N : ℝ))]
    have h3 : negProb p n * √n ≤ 2 / c := by
      rw [le_div_iff₀ hc]; nlinarith
    linarith

end BipolarUniversality.WalkTail
