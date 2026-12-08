module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.TailAlg
public import BipolarUniversality.Internal.Sec5.TailLevels
public import BipolarUniversality.Internal.Sec6.Vb118

/-!
# Theorem 1.9 (vb): auxiliary tail calculus

Constant shifts of tail limits (`tailLim_add_const`), the two-sided union bound
(`tail_bound_add`: `P(A + B > k) ≤ C (c₁ + c₂ + 1) k^{-α}` from the one-sided bounds, `k ≥ 1`), and the
dominated convergence step for weighted sums (`tendsto_tsum_weighted_tail2`, a variant of
`Sec5.tendsto_tsum_weighted_tail` with a bound `n t` independent of the limit weight `m t`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

namespace BipolarUniversality.Sec6

variable {Ω : Type*} [MeasurableSpace Ω]

theorem tailLim_add_const {μ : Measure Ω} {U : Ω → ℝ} {α c : ℝ} (h : Sec5.TailLim μ U α c) (s : ℝ) :
    Sec5.TailLim μ (fun ω => U ω + s) α c := by
  have h2 := tendsto_rpow_mul_shift h (-s)
  unfold Sec5.TailLim
  refine h2.congr fun k => ?_
  congr 1
  refine congrArg _ ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem tail_bound_add {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ} {α c₁ c₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < A ω} ≤ c₁ * t ^ (-α))
    (hB : ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < B ω} ≤ c₂ * t ^ (-α)) (k : ℝ) (hk : 1 ≤ k) :
    μ.real {ω | k < A ω + B ω} ≤ (2 ^ α * (c₁ + c₂) + 2 ^ α) * k ^ (-α) := by
  have hk0 : 0 < k := by linarith
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos _
  have hkα : 0 < k ^ (-α) := Real.rpow_pos_of_pos hk0 _
  by_cases hk2 : 2 ≤ k
  · have hk' : 1 ≤ k / 2 := by linarith
    have hinc : {ω | k < A ω + B ω} ⊆ {ω | k / 2 < A ω} ∪ {ω | k / 2 < B ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2]
    have e : (k / 2) ^ (-α) = 2 ^ α * k ^ (-α) := by
      rw [Real.div_rpow hk0.le two_pos.le, Real.rpow_neg two_pos.le, Real.rpow_neg hk0.le]
      field_simp
    calc μ.real {ω | k < A ω + B ω} ≤ μ.real ({ω | k / 2 < A ω} ∪ {ω | k / 2 < B ω}) :=
          measureReal_mono hinc
      _ ≤ μ.real {ω | k / 2 < A ω} + μ.real {ω | k / 2 < B ω} := measureReal_union_le _ _
      _ ≤ c₁ * (k / 2) ^ (-α) + c₂ * (k / 2) ^ (-α) := add_le_add (hA _ hk') (hB _ hk')
      _ = (2 ^ α * (c₁ + c₂)) * k ^ (-α) := by rw [e]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hkα.le
        linarith
  · push Not at hk2
    have e : 2 ^ α * k ^ (-α) ≥ 1 := by
      have : (2 / k) ^ α ≥ 1 := Real.one_le_rpow (by rw [le_div_iff₀ hk0]; linarith) hα.le
      rw [Real.div_rpow two_pos.le hk0.le] at this
      rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv]
      exact this
    calc μ.real {ω | k < A ω + B ω} ≤ 1 := measureReal_le_one
      _ ≤ 2 ^ α * k ^ (-α) := e
      _ ≤ _ := by
        have : 0 ≤ 2 ^ α * (c₁ + c₂) * k ^ (-α) := by positivity
        nlinarith

theorem tendsto_tsum_weighted_tail2 {ι : Type*} {ν Cb cc : ℝ} (w m n : ι → ℝ) (f : ι → ℝ → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hf0 : ∀ t k, 0 ≤ f t k)
    (hsum : Summable (fun t => w t * n t))
    (hlim : ∀ t, Tendsto (fun k : ℝ => k ^ ν * f t k) atTop (𝓝 (m t * cc)))
    (hbd : ∀ t (k : ℝ), 1 ≤ k → f t k ≤ Cb * n t * k ^ (-ν)) :
    Tendsto (fun k : ℝ => k ^ ν * ∑' t, w t * f t k) atTop (𝓝 (∑' t, w t * (m t * cc))) := by
  have hbound : Summable (fun t => w t * (Cb * n t)) := by
    have := hsum.mul_left Cb
    refine this.congr (fun t => ?_)
    ring
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (k : ℝ) (t : ι) => w t * (k ^ ν * f t k)) (g := fun t => w t * (m t * cc))
    (bound := fun t => w t * (Cb * n t)) hbound
    (fun t => (hlim t).const_mul (w t)) ?_
  · refine h.congr (fun k => ?_)
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk t
    have hk0 : 0 < k := by linarith
    have h1 := hbd t k hk
    have h2 : 0 ≤ k ^ ν * f t k := mul_nonneg (Real.rpow_nonneg hk0.le _) (hf0 t k)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 t) h2)]
    apply mul_le_mul_of_nonneg_left _ (hw0 t)
    calc k ^ ν * f t k ≤ k ^ ν * (Cb * n t * k ^ (-ν)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk0.le _)
      _ = Cb * n t := by
          rw [show k ^ ν * (Cb * n t * k ^ (-ν)) = Cb * n t * (k ^ ν * k ^ (-ν)) by ring,
            ← Real.rpow_add hk0]
          simp

end BipolarUniversality.Sec6
