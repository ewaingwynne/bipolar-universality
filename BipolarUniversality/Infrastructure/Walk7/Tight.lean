module

public import Mathlib

/-!
# From tail bounds to two-sided tightness of `τ_r / r²` (`∀ ε ∃ A ∀ r` form)

Abstract statement for a family of `ℕ∞`-valued times `τ r` on a probability space.

API.

* `tight_upper`: `P(τ_r > n) ≤ C r / √n` (`r, n ≥ 1`) gives `∀ ε ∃ A ≥ 1 ∀ r ≥ 1, P(⌊A r²⌋ < τ_r) ≤ ε`.
* `tight_lower`: `P(τ_r ≤ n) ≤ n K / r²` (`r ≥ 1`) gives `∀ ε ∃ a ∈ (0,1] ∀ r ≥ 1, P(τ_r ≤ ⌊a r²⌋) ≤ ε`.
* `tight_two_sided`: both, jointly:
  `1 - ε ≤ P(⌊A⁻¹ r²⌋ < τ_r ∧ τ_r ≤ ⌊A r²⌋)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Walk7

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem tight_upper {τ : ℕ → Ω → ℕ∞} {C : ℝ} (hC : 0 ≤ C)
    (hup : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : ℕ∞) < τ r ω} ≤ C * r / √n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r → P.real {ω | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < τ r ω} ≤ ε := by
  refine ⟨max 1 (2 * C ^ 2 / ε ^ 2), le_max_left _ _, fun r hr => ?_⟩
  set A := max 1 (2 * C ^ 2 / ε ^ 2) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx : (1 : ℝ) ≤ A * (r : ℝ) ^ 2 := by nlinarith
  have hn1 : 1 ≤ ⌊A * (r : ℝ) ^ 2⌋₊ := Nat.le_floor (by simpa using hx)
  have h := hup r hr _ hn1
  refine h.trans ?_
  have hfl : A * (r : ℝ) ^ 2 / 2 ≤ (⌊A * (r : ℝ) ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (A * (r : ℝ) ^ 2)
    have h2 : (1 : ℝ) ≤ (⌊A * (r : ℝ) ^ 2⌋₊ : ℝ) := by exact_mod_cast hn1
    linarith
  have hpos : 0 < (r : ℝ) := by linarith
  have hsq : (0 : ℝ) < √(A * (r : ℝ) ^ 2 / 2) := Real.sqrt_pos.2 (by positivity)
  have hmono : √(A * (r : ℝ) ^ 2 / 2) ≤ √(⌊A * (r : ℝ) ^ 2⌋₊ : ℝ) := Real.sqrt_le_sqrt hfl
  have hform : √(A * (r : ℝ) ^ 2 / 2) = √A * r / √2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
  have hA2 : 2 * C ^ 2 / ε ^ 2 ≤ A := le_max_right _ _
  have hAsq : (√A) ^ 2 = A := Real.sq_sqrt (by linarith)
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsA : 0 < √A := Real.sqrt_pos.2 (by linarith)
  -- C r / √n ≤ C r / (√A r / √2) = C √2 / √A ≤ ε
  have : C * r / √(⌊A * (r : ℝ) ^ 2⌋₊ : ℝ) ≤ C * r / (√A * r / √2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by rw [← hform]; exact hsq) (hform ▸ hmono)
  refine this.trans ?_
  rw [show C * r / (√A * r / √2) = C * √2 / √A by field_simp]
  rw [div_le_iff₀ hsA]
  -- C √2 ≤ ε √A
  have h3 : (C * √2) ^ 2 ≤ (ε * √A) ^ 2 := by
    rw [mul_pow, mul_pow, hs2, hAsq]
    rw [div_le_iff₀ (by positivity)] at hA2
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h3

omit [IsProbabilityMeasure P] in
theorem tight_lower {τ : ℕ → Ω → ℕ∞} {K : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, P.real {ω | τ r ω ≤ (n : ℕ∞)} ≤ n * K / (r : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      P.real {ω | τ r ω ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε := by
  refine ⟨min 1 (ε / (K + 1)), lt_min one_pos (by positivity), min_le_left _ _, fun r hr => ?_⟩
  set a := min 1 (ε / (K + 1)) with ha
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  refine (hlow r hr _).trans ?_
  rw [div_le_iff₀ hr2]
  have hfl : (⌊a * (r : ℝ) ^ 2⌋₊ : ℝ) ≤ a * (r : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hae : a * (K + 1) ≤ ε := by
    have : a ≤ ε / (K + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  calc (⌊a * (r : ℝ) ^ 2⌋₊ : ℝ) * K ≤ a * (r : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_right hfl hK
    _ = (a * K) * (r : ℝ) ^ 2 := by ring
    _ ≤ ε * (r : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hr2.le
        have : 0 < a := lt_min one_pos (by positivity)
        nlinarith

theorem tight_two_sided {τ : ℕ → Ω → ℕ∞} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hmeas : ∀ r : ℕ, ∀ n : ℕ, MeasurableSet {ω | τ r ω ≤ (n : ℕ∞)})
    (hup : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : ℕ∞) < τ r ω} ≤ C * r / √n)
    (hlow : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, P.real {ω | τ r ω ≤ (n : ℕ∞)} ≤ n * K / (r : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ P.real {ω | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < τ r ω ∧
        τ r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨A1, hA1, h1⟩ := tight_upper (P := P) hC hup (half_pos hε)
  obtain ⟨a, ha0, ha1, h2⟩ := tight_lower (P := P) hK hlow (half_pos hε)
  refine ⟨max A1 a⁻¹, le_trans hA1 (le_max_left _ _), fun r hr => ?_⟩
  set A := max A1 a⁻¹ with hA
  have hApos : 0 < A := lt_of_lt_of_le one_pos (le_trans hA1 (le_max_left _ _))
  have hAa : A⁻¹ ≤ a := by
    have : a⁻¹ ≤ A := le_max_right _ _
    calc A⁻¹ ≤ (a⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 ha0) this
      _ = a := inv_inv a
  have hA1A : A1 ≤ A := le_max_left _ _
  have hfl1 : ⌊A1 * (r : ℝ) ^ 2⌋₊ ≤ ⌊A * (r : ℝ) ^ 2⌋₊ :=
    Nat.floor_le_floor (by nlinarith [sq_nonneg (r : ℝ)])
  have hfl2 : ⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ ≤ ⌊a * (r : ℝ) ^ 2⌋₊ :=
    Nat.floor_le_floor (by nlinarith [sq_nonneg (r : ℝ)])
  set S1 := {ω | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < τ r ω} with hS1
  set S2 := {ω | τ r ω ≤ ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} with hS2
  have hS1m : MeasurableSet S1 := by
    have : S1 = {ω | τ r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)}ᶜ := by
      ext ω; simp [hS1, not_le]
    rw [this]; exact (hmeas r _).compl
  have hS2m : MeasurableSet S2 := hmeas r _
  have b1 : P.real S1 ≤ ε / 2 :=
    (measureReal_mono (fun ω (hω : ω ∈ S1) =>
      lt_of_le_of_lt (by exact_mod_cast hfl1 : ((⌊A1 * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) ≤
        ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)) hω)).trans (h1 r hr)
  have b2 : P.real S2 ≤ ε / 2 :=
    (measureReal_mono (fun ω (hω : ω ∈ S2) => le_trans hω
      (by exact_mod_cast hfl2 : ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) ≤
        ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)))).trans (h2 r hr)
  have hset : {ω | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < τ r ω ∧
        τ r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} = (S1 ∪ S2)ᶜ := by
    ext ω; simp [hS1, hS2, not_le, and_comm]
  rw [hset, measureReal_compl (hS1m.union hS2m)]
  have := measureReal_union_le (μ := P) S1 S2
  have hu : P.real Set.univ = 1 := by simp
  rw [hu]
  linarith

end BipolarUniversality.Walk7
