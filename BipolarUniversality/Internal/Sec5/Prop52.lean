module

public import Mathlib

/-!
# Proposition 5.2 (abstract core): the ratio `ε̄(t)/δ(t)` converges to a root of `q`

Source: `paper.txt:L2493-L2584`, PDF pp. 41-42 (Proposition 5.2 and its proof).

Abstract statement.  Let `u, v : ℝ → ℂ` be continuous and non-vanishing on `(0, r)`, tend to `0` as
`t ↓ 0`, and satisfy the Lemma 5.1 relation
`(σ_R²/2) u² - ρ σ_L σ_R u v + (σ_L²/2) v² = o((|u| + |v|)^{2+η})`.
Then there are `λ ∈ {λ₊, λ₋}` (the two roots of `q`) with `u/v - λ = o((|u| + |v|)^η)` as `t ↓ 0`
(`prop52_core`).  This is (5.10); the identities (5.11), (5.12) are derived from it in
`Sec5/Lemma54.lean`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics

namespace BipolarUniversality.Sec5

/-- The root `λ₊ = (σ_L/σ_R)(ρ + i √(1 - ρ²))` of `q` (5.9). -/
noncomputable def lamPlus (σL σR ρ : ℝ) : ℂ :=
  ((σL / σR * ρ : ℝ) : ℂ) + ((σL / σR * √(1 - ρ ^ 2) : ℝ) : ℂ) * I

/-- The root `λ₋ = (σ_L/σ_R)(ρ - i √(1 - ρ²))` of `q` (5.9). -/
noncomputable def lamMinus (σL σR ρ : ℝ) : ℂ :=
  ((σL / σR * ρ : ℝ) : ℂ) - ((σL / σR * √(1 - ρ ^ 2) : ℝ) : ℂ) * I

/-- The quadratic polynomial `q(z) = (σ_R²/2) z² - ρ σ_L σ_R z + σ_L²/2` of (5.13). -/
noncomputable def qPoly (σL σR ρ : ℝ) (z : ℂ) : ℂ :=
  ((σR ^ 2 / 2 : ℝ) : ℂ) * z ^ 2 - ((ρ * σL * σR : ℝ) : ℂ) * z + ((σL ^ 2 / 2 : ℝ) : ℂ)

theorem qPoly_eq {σL σR ρ : ℝ} (hσR : σR ≠ 0) (hρ : ρ ^ 2 ≤ 1) (z : ℂ) :
    qPoly σL σR ρ z =
      ((σR ^ 2 / 2 : ℝ) : ℂ) * ((z - lamPlus σL σR ρ) * (z - lamMinus σL σR ρ)) := by
  have hs : ((√(1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (ρ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hσ : (σR : ℂ) ≠ 0 := by exact_mod_cast hσR
  unfold qPoly lamPlus lamMinus
  push_cast
  field_simp
  linear_combination (-(σL : ℂ) ^ 2) * hs + ((σL : ℂ) ^ 2 * ((√(1 - ρ ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq

theorem norm_lamPlus {σL σR ρ : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ : ρ ^ 2 ≤ 1) :
    ‖lamPlus σL σR ρ‖ = σL / σR := by
  have hk : 0 < σL / σR := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hk.le, Complex.sq_norm, Complex.normSq_apply]
  have hs : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt (by linarith)
  simp only [lamPlus, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  nlinarith [hs]

theorem norm_lamMinus {σL σR ρ : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ : ρ ^ 2 ≤ 1) :
    ‖lamMinus σL σR ρ‖ = σL / σR := by
  have hk : 0 < σL / σR := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hk.le, Complex.sq_norm, Complex.normSq_apply]
  have hs : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt (by linarith)
  simp only [lamMinus, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.sub_im, Complex.mul_im]
  nlinarith [hs]

theorem lamPlus_im {σL σR ρ : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    0 < (lamPlus σL σR ρ).im := by
  have : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  simp only [lamPlus, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  have : 0 < σL / σR * √(1 - ρ ^ 2) := by positivity
  linarith

theorem lamMinus_im {σL σR ρ : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    (lamMinus σL σR ρ).im < 0 := by
  have : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  simp only [lamMinus, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  have : 0 < σL / σR * √(1 - ρ ^ 2) := by positivity
  linarith

theorem lamPlus_re {σL σR ρ : ℝ} : (lamPlus σL σR ρ).re = σL / σR * ρ := by
  simp [lamPlus]

theorem lamMinus_re {σL σR ρ : ℝ} : (lamMinus σL σR ρ).re = σL / σR * ρ := by
  simp [lamMinus]

theorem norm_lamPlus_sub_lamMinus {σL σR ρ : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ)
    (hρ1 : ρ < 1) : 0 < ‖lamPlus σL σR ρ - lamMinus σL σR ρ‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  have h1 := lamPlus_im hσL hσR hρ0 hρ1
  have h2 := lamMinus_im hσL hσR hρ0 hρ1
  rw [h] at h1
  linarith

/-- A quadratic inequality has a bounded solution set. -/
theorem exists_bound_of_quad {α K K' : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → α * x ^ 2 ≤ K * x + K' → x ≤ M := by
  refine ⟨1 + (K + K') / α, fun x hx h => ?_⟩
  by_contra hlt
  push Not at hlt
  have hq : 0 ≤ (K + K') / α := by positivity
  have hx1 : 1 < x := by linarith
  have h2 : α * x ^ 2 ≤ (K + K') * x := by nlinarith
  have h3 : α * x ≤ K + K' := by nlinarith
  have h4 : x ≤ (K + K') / α := by rw [le_div_iff₀ hα]; linarith
  linarith

theorem norm_qPoly_ge {σL σR ρ : ℝ} (z : ℂ) :
    σR ^ 2 / 2 * ‖z‖ ^ 2 - |ρ * σL * σR| * ‖z‖ - σL ^ 2 / 2 ≤ ‖qPoly σL σR ρ z‖ := by
  have h1 : ((σR ^ 2 / 2 : ℝ) : ℂ) * z ^ 2 =
      qPoly σL σR ρ z + ((ρ * σL * σR : ℝ) : ℂ) * z - ((σL ^ 2 / 2 : ℝ) : ℂ) := by
    unfold qPoly; ring
  have h2 : ‖((σR ^ 2 / 2 : ℝ) : ℂ) * z ^ 2‖ ≤ ‖qPoly σL σR ρ z‖ + |ρ * σL * σR| * ‖z‖ + σL ^ 2 / 2 := by
    rw [h1]
    calc _ ≤ ‖qPoly σL σR ρ z + ((ρ * σL * σR : ℝ) : ℂ) * z‖ + ‖((σL ^ 2 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖qPoly σL σR ρ z‖ + ‖((ρ * σL * σR : ℝ) : ℂ) * z‖ + ‖((σL ^ 2 / 2 : ℝ) : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
      _ = _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ σL ^ 2 / 2)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σR ^ 2 / 2),
    norm_pow] at h2
  linarith

/-- Once `ζ` lies in the ball of radius `‖r₁ - r₂‖/2` around the root `r₁`, `‖ζ - r₁‖` is controlled by
`‖q ζ‖`. -/
theorem norm_sub_le_of_ball {σL σR ρ : ℝ} (hσR : 0 < σR) {r₁ r₂ : ℂ}
    (hq : ∀ z, qPoly σL σR ρ z = ((σR ^ 2 / 2 : ℝ) : ℂ) * ((z - r₁) * (z - r₂))) (hd : 0 < ‖r₁ - r₂‖)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball r₁ (‖r₁ - r₂‖ / 2)) :
    ‖ζ - r₁‖ ≤ 4 / (σR ^ 2 * ‖r₁ - r₂‖) * ‖qPoly σL σR ρ ζ‖ := by
  have h1 : ‖ζ - r₁‖ < ‖r₁ - r₂‖ / 2 := by simpa [dist_eq_norm] using hζ
  have h2 : ‖r₁ - r₂‖ / 2 ≤ ‖ζ - r₂‖ := by
    have : ‖r₁ - r₂‖ ≤ ‖ζ - r₂‖ + ‖ζ - r₁‖ := by
      calc ‖r₁ - r₂‖ = ‖(ζ - r₂) - (ζ - r₁)‖ := by ring_nf
        _ ≤ ‖ζ - r₂‖ + ‖ζ - r₁‖ := norm_sub_le _ _
    linarith
  rw [hq ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σR ^ 2 / 2),
    norm_mul]
  have hσ2 : 0 < σR ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : ‖ζ - r₁‖ * (σR ^ 2 * ‖r₁ - r₂‖) ≤ ‖ζ - r₁‖ * (σR ^ 2 * (2 * ‖ζ - r₂‖)) := by
    gcongr; linarith
  nlinarith [norm_nonneg (ζ - r₁), norm_nonneg (ζ - r₂)]

/-- **Proposition 5.2, abstract core** (5.10).  See the module docstring. -/
theorem prop52_core {σL σR ρ η r : ℝ} (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hr : 0 < r) (u v : ℝ → ℂ)
    (hu : ContinuousOn u (Set.Ioo 0 r)) (hv : ContinuousOn v (Set.Ioo 0 r))
    (hv0 : ∀ t ∈ Set.Ioo 0 r, v t ≠ 0)
    (hut : Tendsto u (𝓝[>] 0) (𝓝 0)) (hvt : Tendsto v (𝓝[>] 0) (𝓝 0))
    (h5 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * u t ^ 2 - ((ρ * σL * σR : ℝ) : ℂ) * (u t * v t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * v t ^ 2) =o[𝓝[>] 0] fun t : ℝ => (‖u t‖ + ‖v t‖) ^ (2 + η)) :
    ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧
      (fun t : ℝ => u t / v t - lam) =o[𝓝[>] 0] fun t : ℝ => (‖u t‖ + ‖v t‖) ^ η := by
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 r := Ioo_mem_nhdsGT hr
  set a : ℝ → ℝ := fun t => ‖u t‖ + ‖v t‖ with ha
  have hapos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a t := by
    filter_upwards [hIoo] with t ht
    have := norm_pos_iff.2 (hv0 t ht)
    simp only [ha]; positivity
  have hat : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have := hut.norm.add hvt.norm
    simpa [ha] using this
  have haη : Tendsto (fun t => a t ^ η) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ η) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto
      rwa [Real.zero_rpow hη.ne'] at this
    exact h0.comp hat
  set ζ : ℝ → ℂ := fun t => u t / v t with hζdef
  -- identity: E t = q(ζ t) v t ^ 2
  have hE : ∀ t ∈ Set.Ioo 0 r, ((σR ^ 2 / 2 : ℝ) : ℂ) * u t ^ 2 - ((ρ * σL * σR : ℝ) : ℂ) * (u t * v t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * v t ^ 2 = qPoly σL σR ρ (ζ t) * v t ^ 2 := by
    intro t ht
    have := hv0 t ht
    simp only [qPoly, hζdef]
    field_simp
  have hat' : ∀ t ∈ Set.Ioo 0 r, a t = ‖v t‖ * (1 + ‖ζ t‖) := by
    intro t ht
    have := norm_pos_iff.2 (hv0 t ht)
    simp only [ha, hζdef, norm_div]
    field_simp
    ring
  -- main bound
  have hbound : ∀ c : ℝ, 0 < c → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖qPoly σL σR ρ (ζ t)‖ ≤ c * ((1 + ‖ζ t‖) ^ 2 * a t ^ η) := by
    intro c hc
    have h5c := (isLittleO_iff.1 h5) hc
    filter_upwards [h5c, hIoo, hapos] with t ht hI hpos
    have hvn := norm_pos_iff.2 (hv0 t hI)
    rw [hE t hI, norm_mul, norm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at ht
    have hrp : a t ^ (2 + η) = a t ^ 2 * a t ^ η := by
      rw [Real.rpow_add hpos]; norm_cast
    rw [hrp, hat' t hI] at ht
    have h2 : ‖qPoly σL σR ρ (ζ t)‖ * ‖v t‖ ^ 2 ≤ (c * ((1 + ‖ζ t‖) ^ 2 * a t ^ η)) * ‖v t‖ ^ 2 := by
      calc _ ≤ _ := ht
        _ = _ := by rw [← hat' t hI]; ring_nf; rw [hat' t hI]; ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- `ζ` is bounded
  obtain ⟨M, hM⟩ := exists_bound_of_quad (α := 3 * σR ^ 2 / 8) (K := |ρ * σL * σR| + 2 * (σR ^ 2 / 8))
    (K' := σL ^ 2 / 2 + σR ^ 2 / 8) (by positivity) (by positivity) (by positivity)
  have hζM : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖ζ t‖ ≤ M := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, a t ^ η ≤ 1 := by
      exact (tendsto_order.1 haη).2 1 one_pos |>.mono fun t ht => ht.le
    filter_upwards [hbound (σR ^ 2 / 8) (by positivity), hsmall] with t ht hs
    refine hM _ (norm_nonneg _) ?_
    have h1 := norm_qPoly_ge (σL := σL) (σR := σR) (ρ := ρ) (ζ t)
    have h2 : (1 + ‖ζ t‖) ^ 2 * a t ^ η ≤ (1 + ‖ζ t‖) ^ 2 := by
      have : 0 ≤ (1 + ‖ζ t‖) ^ 2 := by positivity
      nlinarith
    have h3 : ‖qPoly σL σR ρ (ζ t)‖ ≤ σR ^ 2 / 8 * (1 + ‖ζ t‖) ^ 2 := by
      calc _ ≤ _ := ht
        _ ≤ σR ^ 2 / 8 * (1 + ‖ζ t‖) ^ 2 := by gcongr
    nlinarith
  -- `q ∘ ζ = o(a^η)`
  have hqlo : (fun t => qPoly σL σR ρ (ζ t)) =o[𝓝[>] 0] fun t => a t ^ η := by
    refine IsLittleO.of_bound fun c hc => ?_
    filter_upwards [hbound (c / (1 + M) ^ 2) (by
        have : 0 < 1 + M := by
          by_contra hneg
          push Not at hneg
          rcases hζM.exists with ⟨t, ht⟩
          nlinarith [norm_nonneg (ζ t)]
        positivity), hζM, hapos] with t ht hM' hpos
    have hM1 : 0 < 1 + M := by
      by_contra hneg
      push Not at hneg
      nlinarith [norm_nonneg (ζ t)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc ‖qPoly σL σR ρ (ζ t)‖ ≤ c / (1 + M) ^ 2 * ((1 + ‖ζ t‖) ^ 2 * a t ^ η) := ht
      _ ≤ c / (1 + M) ^ 2 * ((1 + M) ^ 2 * a t ^ η) := by
          gcongr
      _ = c * a t ^ η := by field_simp
  have hqt : Tendsto (fun t => qPoly σL σR ρ (ζ t)) (𝓝[>] 0) (𝓝 0) := by
    exact hqlo.trans_tendsto haη
  set l₁ := lamPlus σL σR ρ with hl₁
  set l₂ := lamMinus σL σR ρ with hl₂
  have hd : 0 < ‖l₁ - l₂‖ := norm_lamPlus_sub_lamMinus hσL hσR hρ0 hρ1
  have hq1 : ∀ z, qPoly σL σR ρ z = ((σR ^ 2 / 2 : ℝ) : ℂ) * ((z - l₁) * (z - l₂)) :=
    qPoly_eq hσR.ne' hρsq
  have hq2 : ∀ z, qPoly σL σR ρ z = ((σR ^ 2 / 2 : ℝ) : ℂ) * ((z - l₂) * (z - l₁)) := fun z => by
    rw [hq1]; ring
  have hd' : ‖l₂ - l₁‖ = ‖l₁ - l₂‖ := norm_sub_rev _ _
  have hA : 0 < σR ^ 2 / 2 := by positivity
  have hqn : Tendsto (fun t => ‖qPoly σL σR ρ (ζ t)‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 hqt
  have hball : ∀ᶠ t : ℝ in 𝓝[>] 0, (ζ t ∈ Metric.ball l₁ (‖l₁ - l₂‖ / 2) ∪ Metric.ball l₂ (‖l₁ - l₂‖ / 2))
      ∧ t ∈ Set.Ioo 0 r := by
    have hev := (tendsto_order.1 hqn).2 (σR ^ 2 / 2 * (‖l₁ - l₂‖ / 2) ^ 2) (by positivity)
    filter_upwards [hev, hIoo] with t ht hI
    refine ⟨?_, hI⟩
    by_contra hnot
    simp only [Set.mem_union, Metric.mem_ball, dist_eq_norm, not_or, not_lt] at hnot
    have e : ‖qPoly σL σR ρ (ζ t)‖ = σR ^ 2 / 2 * (‖ζ t - l₁‖ * ‖ζ t - l₂‖) := by
      rw [hq1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA.le, norm_mul]
    rw [e] at ht
    have : (‖l₁ - l₂‖ / 2) ^ 2 ≤ ‖ζ t - l₁‖ * ‖ζ t - l₂‖ := by
      rw [sq]; exact mul_le_mul hnot.1 hnot.2 (by positivity) (norm_nonneg _)
    nlinarith
  obtain ⟨w, hw0, hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hball
  have hw0' : (0 : ℝ) < w := hw0
  have hcont : ContinuousOn ζ (Set.Ioo 0 w) :=
    (hu.mono fun t ht => (hw ht).2).div (hv.mono fun t ht => (hw ht).2) fun t ht => hv0 t (hw ht).2
  have hpc : IsPreconnected (ζ '' Set.Ioo 0 w) := isPreconnected_Ioo.image _ hcont
  have hdisj : Disjoint (Metric.ball l₁ (‖l₁ - l₂‖ / 2)) (Metric.ball l₂ (‖l₁ - l₂‖ / 2)) :=
    Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith)
  have hsub : ζ '' Set.Ioo 0 w ⊆
      Metric.ball l₁ (‖l₁ - l₂‖ / 2) ∪ Metric.ball l₂ (‖l₁ - l₂‖ / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hw ht).1
  rcases hpc.subset_or_subset Metric.isOpen_ball Metric.isOpen_ball hdisj hsub with hc | hc
  · refine ⟨l₁, Or.inl rfl, ?_⟩
    have hbig : (fun t => ζ t - l₁) =O[𝓝[>] 0] fun t => qPoly σL σR ρ (ζ t) := by
      refine IsBigO.of_bound (4 / (σR ^ 2 * ‖l₁ - l₂‖)) ?_
      filter_upwards [Ioo_mem_nhdsGT hw0'] with t ht
      exact norm_sub_le_of_ball hσR hq1 hd (hc ⟨t, ht, rfl⟩)
    exact hbig.trans_isLittleO hqlo
  · refine ⟨l₂, Or.inr rfl, ?_⟩
    have hbig : (fun t => ζ t - l₂) =O[𝓝[>] 0] fun t => qPoly σL σR ρ (ζ t) := by
      refine IsBigO.of_bound (4 / (σR ^ 2 * ‖l₂ - l₁‖)) ?_
      filter_upwards [Ioo_mem_nhdsGT hw0'] with t ht
      refine norm_sub_le_of_ball hσR hq2 (by rw [hd']; exact hd) ?_
      rw [hd']; exact hc ⟨t, ht, rfl⟩
    exact hbig.trans_isLittleO hqlo

end BipolarUniversality.Sec5
