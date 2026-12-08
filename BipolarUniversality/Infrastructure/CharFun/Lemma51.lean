module

public import BipolarUniversality.Infrastructure.CharFun.Taylor
public import BipolarUniversality.Infrastructure.CharFun.LawChar

/-!
# Lemmas 5.1 and 6.1 of the source paper

Dictionary.  In the paper, `G(s) = ∑_{k ≤ -1} g(k) e^{-isk}` and `H(t) = ∑_{k ≤ -1} h(k) e^{-itk}`
(equation (5.1)).  With `qG n = g (-n)` and `qH n = h (-n)` these are `lawChar qG` and `lawChar qH`
(Appendix A, equation (A.1)).  Both lemmas below hold for arbitrary probability mass functions `qG`,
`qH` on `ℤ` (only `|G| ≤ 1`, `|H| ≤ 1`, and continuity at `0` are used), so they cover the LDP case
(`g, h` on `ℤ≤-1`, Lemma 5.1) and the SDP case (laws on `ℤ≥-1`, Lemma 6.1) alike.

* `lemma_5_1_expansion` (Lemma 5.1): from `E[(1 - ε̄(t))^R (1 - δ(t))^{-L}] = 1`, where
  `ε̄ = 1 - conj G` and `δ = 1 - H`, deduce
  `(σ_R²/2) ε̄² - ρ σ_L σ_R ε̄ δ + (σ_L²/2) δ² = o((|ε̄| + |δ|)^{2+η})` as `t → 0`.
* `lemma_6_1_expansion` (Lemma 6.1): the same with `ε = 1 - G` and `δ̄ = 1 - conj H`, from
  `E[(1 - ε(t))^R (1 - δ̄(t))^{-L}] = 1` (equation (6.3)), concluding (6.4).

The law `ν` of `(L, R)` is an abstract probability mass function on `ℤ × ℤ` supported on
`{(-i, j) : i, j ∈ ℤ≥0} ∪ {(1, -1)}` (the step set `ℐ`), with finite `(2 + η)`-moments (the paper's
(1.8)), `E L = E R = 0`, `E L² = σ_L²`, `E R² = σ_R²`, `E[LR] = ρ σ_L σ_R`.  Using an abstract `ν` rather
than the `BipolarBusemann` step type keeps this file free of the heavy dependency; `ν` can be
instantiated by the weights of the paper by composing with `Step.vec`.  The equation (5.4)/(6.3) is
assumed on a punctured neighbourhood of `0` (the paper has it on `(-r, r) ∖ {0}`), and the conclusion
is along `𝓝[≠] 0`.  The sums are `tsum`s over `ℤ × ℤ`; summability of the equation's terms follows
from the proof (see `taylor_expansion_abstract`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics

namespace BipolarUniversality.CharFun


/-- `t ↦ Q(t)` is continuous on the real line. -/
theorem continuous_lawChar_real (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) :
    Continuous fun t : ℝ => lawChar q (t : ℂ) := by
  unfold lawChar
  refine continuous_tsum (u := q) (fun k => ?_) hq1.summable (fun k t => ?_)
  · fun_prop
  · rw [norm_lawChar_term q hq0]; simp

/-- `Q(0) = 1`. -/
theorem lawChar_zero (q : ℤ → ℝ) (hq1 : HasSum q 1) : lawChar q 0 = 1 := by
  unfold lawChar
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have : HasSum (fun k : ℤ => (q k : ℂ)) 1 := by simpa using Complex.hasSum_ofReal.2 hq1
  exact this.tsum_eq


/-- `|Q(t)| ≤ 1` for real `t`. -/
theorem norm_lawChar_real_le (q : ℤ → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : HasSum q 1) (t : ℝ) :
    ‖lawChar q (t : ℂ)‖ ≤ 1 := by
  have hs : Summable fun k : ℤ => ‖(q k : ℂ) * cexp (I * (t : ℂ) * k)‖ := by
    refine hq1.summable.congr (fun k => ?_)
    rw [norm_lawChar_term q hq0]; simp
  unfold lawChar
  calc ‖∑' k : ℤ, (q k : ℂ) * cexp (I * (t : ℂ) * k)‖ ≤ ∑' k : ℤ, ‖(q k : ℂ) * cexp (I * (t : ℂ) * k)‖ :=
        norm_tsum_le_tsum_norm hs
    _ = ∑' k : ℤ, q k := tsum_congr (fun k => by rw [norm_lawChar_term q hq0]; simp)
    _ = 1 := hq1.tsum_eq

/-- Lemma 5.1.  With `ε̄(t) = 1 - conj G(t)` and `δ(t) = 1 - H(t)`: if
`E[(1 - ε̄(t))^R (1 - δ(t))^{-L}] = 1` for `t` near `0`, then
`(σ_R²/2) ε̄(t)² - ρ σ_L σ_R ε̄(t) δ(t) + (σ_L²/2) δ(t)² = o((|ε̄(t)| + |δ(t)|)^{2+η})` as `t → 0`
(`0 < η < 1`). -/
theorem lemma_5_1_expansion (ν : ℤ × ℤ → ℝ) (hν0 : ∀ pt, 0 ≤ ν pt) (hν1 : HasSum ν 1)
    (hsupp : ∀ pt, ν pt ≠ 0 → (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1))
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hmom : Summable fun pt : ℤ × ℤ => ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)))
    (hL : ∑' pt, ν pt * (pt.1 : ℝ) = 0) (hR : ∑' pt, ν pt * (pt.2 : ℝ) = 0)
    (σL σR ρ : ℝ) (hσL : ∑' pt, ν pt * (pt.1 : ℝ) ^ 2 = σL ^ 2)
    (hσR : ∑' pt, ν pt * (pt.2 : ℝ) ^ 2 = σR ^ 2)
    (hLR : ∑' pt, ν pt * ((pt.1 : ℝ) * pt.2) = ρ * σL * σR)
    (qG qH : ℤ → ℝ) (hG0 : ∀ k, 0 ≤ qG k) (hG1 : HasSum qG 1)
    (hH0 : ∀ k, 0 ≤ qH k) (hH1 : HasSum qH 1)
    (heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (ν pt : ℂ) *
      ((starRingEnd ℂ) (lawChar qG t) ^ pt.2 * lawChar qH t ^ (-pt.1)) = 1) :
    (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar qG t)) ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * ((1 - (starRingEnd ℂ) (lawChar qG t)) * lawDefect qH t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * lawDefect qH t ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
    fun t : ℝ => (‖1 - (starRingEnd ℂ) (lawChar qG t)‖ + ‖lawDefect qH t‖) ^ (2 + η) := by
  have hGc := continuous_lawChar_real qG hG0 hG1
  have hHc := continuous_lawChar_real qH hH0 hH1
  have hUc : Continuous fun t : ℝ => 1 - (starRingEnd ℂ) (lawChar qG t) :=
    continuous_const.sub (Complex.continuous_conj.comp hGc)
  have hVc : Continuous fun t : ℝ => lawDefect qH t := by
    unfold lawDefect; exact continuous_const.sub hHc
  have hU0 : (1 - (starRingEnd ℂ) (lawChar qG ((0 : ℝ) : ℂ))) = 0 := by
    simp [lawChar_zero qG hG1]
  have hV0 : lawDefect qH ((0 : ℝ) : ℂ) = 0 := by
    unfold lawDefect; simp [lawChar_zero qH hH1]
  have hu : Tendsto (fun t : ℝ => 1 - (starRingEnd ℂ) (lawChar qG t)) (𝓝[≠] 0) (𝓝 0) := by
    have := hUc.tendsto 0
    rw [hU0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun t : ℝ => lawDefect qH t) (𝓝[≠] 0) (𝓝 0) := by
    have := hVc.tendsto 0
    rw [hV0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcu : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖1 - (1 - (starRingEnd ℂ) (lawChar qG t))‖ ≤ 1 :=
    Eventually.of_forall (fun t => by
      rw [sub_sub_cancel, Complex.norm_conj]; exact norm_lawChar_real_le qG hG0 hG1 t)
  have hcv : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖1 - lawDefect qH t‖ ≤ 1 :=
    Eventually.of_forall (fun t => by
      unfold lawDefect; rw [sub_sub_cancel]; exact norm_lawChar_real_le qH hH0 hH1 t)
  have heq' : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (ν pt : ℂ) *
      ((1 - (1 - (starRingEnd ℂ) (lawChar qG t))) ^ pt.2 * (1 - lawDefect qH t) ^ (-pt.1)) = 1 := by
    filter_upwards [heq] with t ht
    unfold lawDefect
    simpa only [sub_sub_cancel] using ht
  have := taylor_expansion_abstract (l := 𝓝[≠] (0 : ℝ)) ν hν0 hν1 hsupp η hη0 hη1 hmom hL hR _ _ hu hv hcu hcv heq'
  rw [hσL, hσR, hLR] at this
  exact this


/-- Lemma 6.1.  With `ε(t) = 1 - G(t)` and `δ̄(t) = 1 - conj H(t)`: if
`E[(1 - ε(t))^R (1 - δ̄(t))^{-L}] = 1` for `t` near `0` (equation (6.3)), then
`(σ_R²/2) ε(t)² - ρ σ_L σ_R ε(t) δ̄(t) + (σ_L²/2) δ̄(t)² = o((|ε(t)| + |δ̄(t)|)^{2+η})` as `t → 0`
(equation (6.4)). -/
theorem lemma_6_1_expansion (ν : ℤ × ℤ → ℝ) (hν0 : ∀ pt, 0 ≤ ν pt) (hν1 : HasSum ν 1)
    (hsupp : ∀ pt, ν pt ≠ 0 → (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1))
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hmom : Summable fun pt : ℤ × ℤ => ν pt * (|(pt.1 : ℝ)| ^ (2 + η) + |(pt.2 : ℝ)| ^ (2 + η)))
    (hL : ∑' pt, ν pt * (pt.1 : ℝ) = 0) (hR : ∑' pt, ν pt * (pt.2 : ℝ) = 0)
    (σL σR ρ : ℝ) (hσL : ∑' pt, ν pt * (pt.1 : ℝ) ^ 2 = σL ^ 2)
    (hσR : ∑' pt, ν pt * (pt.2 : ℝ) ^ 2 = σR ^ 2)
    (hLR : ∑' pt, ν pt * ((pt.1 : ℝ) * pt.2) = ρ * σL * σR)
    (qG qH : ℤ → ℝ) (hG0 : ∀ k, 0 ≤ qG k) (hG1 : HasSum qG 1)
    (hH0 : ∀ k, 0 ≤ qH k) (hH1 : HasSum qH 1)
    (heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (ν pt : ℂ) *
      (lawChar qG t ^ pt.2 * (starRingEnd ℂ) (lawChar qH t) ^ (-pt.1)) = 1) :
    (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * lawDefect qG t ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * (lawDefect qG t * (1 - (starRingEnd ℂ) (lawChar qH t)))
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar qH t)) ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
    fun t : ℝ => (‖lawDefect qG t‖ + ‖1 - (starRingEnd ℂ) (lawChar qH t)‖) ^ (2 + η) := by
  have hGc := continuous_lawChar_real qG hG0 hG1
  have hHc := continuous_lawChar_real qH hH0 hH1
  have hUc : Continuous fun t : ℝ => lawDefect qG t := by
    unfold lawDefect; exact continuous_const.sub hGc
  have hVc : Continuous fun t : ℝ => 1 - (starRingEnd ℂ) (lawChar qH t) :=
    continuous_const.sub (Complex.continuous_conj.comp hHc)
  have hU0 : lawDefect qG ((0 : ℝ) : ℂ) = 0 := by
    unfold lawDefect; simp [lawChar_zero qG hG1]
  have hV0 : (1 - (starRingEnd ℂ) (lawChar qH ((0 : ℝ) : ℂ))) = 0 := by
    simp [lawChar_zero qH hH1]
  have hu : Tendsto (fun t : ℝ => lawDefect qG t) (𝓝[≠] 0) (𝓝 0) := by
    have := hUc.tendsto 0
    rw [hU0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun t : ℝ => 1 - (starRingEnd ℂ) (lawChar qH t)) (𝓝[≠] 0) (𝓝 0) := by
    have := hVc.tendsto 0
    rw [hV0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcu : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖1 - lawDefect qG t‖ ≤ 1 :=
    Eventually.of_forall (fun t => by
      unfold lawDefect; rw [sub_sub_cancel]; exact norm_lawChar_real_le qG hG0 hG1 t)
  have hcv : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖1 - (1 - (starRingEnd ℂ) (lawChar qH t))‖ ≤ 1 :=
    Eventually.of_forall (fun t => by
      rw [sub_sub_cancel, Complex.norm_conj]; exact norm_lawChar_real_le qH hH0 hH1 t)
  have heq' : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (ν pt : ℂ) *
      ((1 - lawDefect qG t) ^ pt.2 * (1 - (1 - (starRingEnd ℂ) (lawChar qH t))) ^ (-pt.1)) = 1 := by
    filter_upwards [heq] with t ht
    unfold lawDefect
    simpa only [sub_sub_cancel] using ht
  have := taylor_expansion_abstract (l := 𝓝[≠] (0 : ℝ)) ν hν0 hν1 hsupp η hη0 hη1 hmom hL hR _ _ hu hv hcu hcv heq'
  rw [hσL, hσR, hLR] at this
  exact this


end BipolarUniversality.CharFun
