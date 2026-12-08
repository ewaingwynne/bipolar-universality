module

public import BipolarUniversality.Internal.Sec5.Lemma58

/-!
# The expansions (5.39), (5.40) of `ε(iy)` and `δ(iy)` (abstract core of Proposition 2.1)

Source: `paper.txt:L3341-L3380`, PDF p. 53 (proof of Proposition 2.1).

From `U₁(iy) → c₁` and `U₂(iy) → 0` one gets `ε(iy)² / y^{2θ/π} → e^{c₁} σ_L/σ_R` and
`δ(iy)² / y^{2θ/π} → e^{c₁} σ_R/σ_L`; a negative `θ` would force `ε(iy) → ∞`, impossible as `|ε| ≤ 2`, so
`λ = λ₊` and `θ/π = arccos ρ / π`.  `core_expansion` is the abstract core of Proposition 2.1.
-/

public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic InnerProductSpace

namespace BipolarUniversality.Sec5

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem sq_exp_aux {x : ℝ} (hx : 0 < x) : x ^ 2 = Real.exp (2 * Real.log x) := by
  rw [show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul, Real.exp_log hx]

theorem sq_rpow_aux {y : ℝ} (κ : ℝ) (hy : 0 < y) : (y ^ κ) ^ 2 = Real.exp (2 * κ * Real.log y) := by
  rw [Real.rpow_def_of_pos hy, show 2 * κ * Real.log y = ((2 : ℕ) : ℝ) * (Real.log y * κ) by push_cast; ring,
    Real.exp_nat_mul]

theorem ratio_sq_tendsto {e d : ℝ → ℝ} {κ L c : ℝ} (he : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < e y)
    (hd : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < d y)
    (hP : Tendsto (fun y => Real.log (e y) + Real.log (d y) - 2 * κ * Real.log y) (𝓝[>] 0) (𝓝 L))
    (hQ : Tendsto (fun y => Real.log (e y) - Real.log (d y) - c) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y => e y ^ 2 / (y ^ κ) ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (L + c))) ∧
      Tendsto (fun y => d y ^ 2 / (y ^ κ) ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (L - c))) := by
  constructor
  · have h1 : Tendsto (fun y => (Real.log (e y) + Real.log (d y) - 2 * κ * Real.log y) +
        (Real.log (e y) - Real.log (d y) - c) + c) (𝓝[>] 0) (𝓝 (L + 0 + c)) := (hP.add hQ).add_const c
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [he, self_mem_nhdsWithin] with y hey hy0
    have hy : 0 < y := hy0
    simp only [Function.comp]
    rw [sq_exp_aux hey, sq_rpow_aux κ hy, ← Real.exp_sub]
    congr 1
    ring
  · have h1 : Tendsto (fun y => (Real.log (e y) + Real.log (d y) - 2 * κ * Real.log y) -
        (Real.log (e y) - Real.log (d y) - c) - c) (𝓝[>] 0) (𝓝 (L - 0 - c)) := (hP.sub hQ).sub_const c
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hd, self_mem_nhdsWithin] with y hdy hy0
    have hy : 0 < y := hy0
    simp only [Function.comp]
    rw [sq_exp_aux hdy, sq_rpow_aux κ hy, ← Real.exp_sub]
    congr 1
    ring

theorem tendsto_div_of_sq {f : ℝ → ℝ} {g : ℝ → ℝ} {A : ℝ} (hf : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ f y)
    (hg : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < g y) (h : Tendsto (fun y => f y ^ 2 / g y ^ 2) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun y => f y / g y) (𝓝[>] 0) (𝓝 (√A)) := by
  have := (Real.continuous_sqrt.tendsto _).comp h
  refine this.congr' ?_
  filter_upwards [hf, hg] with y hfy hgy
  simp only [Function.comp]
  rw [← div_pow, Real.sqrt_sq (by positivity)]

theorem isLittleO_of_tendsto_div {f g : ℝ → ℝ} {K : ℝ} (hg : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < g y)
    (h : Tendsto (fun y => f y / g y) (𝓝[>] 0) (𝓝 K)) :
    (fun y => f y - K * g y) =o[𝓝[>] 0] g := by
  rw [Asymptotics.isLittleO_iff_tendsto' (hg.mono fun y hy h0 => absurd h0 hy.ne')]
  have := h.sub_const K
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [hg] with y hy
  field_simp

theorem arg_lamPlus (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) :
    (lamPlus σL σR ρ).arg = Real.arccos ρ := by
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hpos := lamPlus_im hσL hσR hρ0 (by linarith)
  have hne : lamPlus σL σR ρ ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  rw [Complex.arg_of_im_nonneg_of_ne_zero hpos.le hne, lamPlus_re, norm_lamPlus hσL hσR hρsq]
  congr 1
  have : σL / σR ≠ 0 := by positivity
  field_simp

theorem norm_pos_of_I_mul (h : CoreHyp σL σR ρ η qG qH) {y : ℝ} (hy : 0 < y) :
    0 < ‖lawDefect qG (I * y)‖ := by
  have hre : 0 < (lawDefect qG (I * y)).re := eps_re_pos h.hG0 h.hG1 h.hGs (by simpa using hy)
  exact hre.trans_le (Complex.re_le_norm _)

theorem norm_pos_of_I_mul' (h : CoreHyp σL σR ρ η qG qH) {y : ℝ} (hy : 0 < y) :
    0 < ‖lawDefect qH (I * y)‖ := by
  have hre : 0 < (lawDefect qH (I * y)).re := eps_re_pos h.hH0 h.hH1 h.hHs (by simpa using hy)
  exact hre.trans_le (Complex.re_le_norm _)

/-- **Abstract core of Proposition 2.1** (5.39), (5.40): with `κ = arccos ρ / π`, there is `c₁` with
`ε(iy) = √(σ_L/σ_R) e^{c₁/2} y^κ (1 + o(1))` and `δ(iy) = √(σ_R/σ_L) e^{c₁/2} y^κ (1 + o(1))`. -/
theorem core_expansion (h : CoreHyp σL σR ρ η qG qH) :
    ∃ c₁ : ℝ,
      (fun y : ℝ => lawDefect qG (I * y) -
          ((√(σL / σR) * Real.exp (c₁ / 2) * y ^ (Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (Real.arccos ρ / Real.pi)) ∧
      (fun y : ℝ => lawDefect qH (I * y) -
          ((√(σR / σL) * Real.exp (c₁ / 2) * y ^ (Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (Real.arccos ρ / Real.pi)) := by
  have hpi := Real.pi_pos
  obtain ⟨lam, hlam, r₀, hr₀, hr₀h, hz0, ⟨r₁, C, hr₁, hr₁r, hC, hg⟩, hS2⟩ := core_analysis h
  set θ := lam.arg with hθ
  set c := Real.log (σL / σR) with hc
  have hy : 0 < σL / σR := by have := h.hσL; have := h.hσR; positivity
  obtain ⟨L, hL⟩ := exists_tendsto_re_T1 h θ hr₁ (hr₁r.trans hr₀h) hg
  set e : ℝ → ℝ := fun y => ‖lawDefect qG (I * y)‖ with he
  set d : ℝ → ℝ := fun y => ‖lawDefect qH (I * y)‖ with hd
  have hepos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < e y :=
    eventually_nhdsWithin_of_forall fun y hy0 => norm_pos_of_I_mul h hy0
  have hdpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < d y :=
    eventually_nhdsWithin_of_forall fun y hy0 => norm_pos_of_I_mul' h hy0
  have hP : Tendsto (fun y => Real.log (e y) + Real.log (d y) - 2 * (θ / Real.pi) * Real.log y)
      (𝓝[>] 0) (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy0
    rw [T1_re_imag θ hy0]
    ring
  have hQ : Tendsto (fun y => Real.log (e y) - Real.log (d y) - c) (𝓝[>] 0) (𝓝 0) := by
    refine hS2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hne : (I * (y : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy0.ne')
    simp only [S2, hne, ite_false, T2_re]
    rfl
  obtain ⟨hE, hD⟩ := ratio_sq_tendsto (c := c) hepos hdpos hP hQ
  have hexpc : Real.exp c = σL / σR := Real.exp_log hy
  -- `θ > 0`
  have hθpos : 0 < θ := by
    rcases hlam with rfl | rfl
    · rw [hθ, arg_lamPlus h.hσL h.hσR h.hρ0 h.hρ1]
      exact Real.arccos_pos.2 (by linarith [h.hρ1])
    · exfalso
      have hθneg : θ < 0 := Complex.arg_neg_iff.2 (lamMinus_im h.hσL h.hσR h.hρ0 (by linarith [h.hρ1]))
      have hκ : 0 < -(θ / Real.pi) := by
        have : θ / Real.pi < 0 := div_neg_of_neg_of_pos hθneg hpi
        linarith
      have hz : Tendsto (fun y : ℝ => 4 * (y ^ (-(θ / Real.pi))) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (-(θ / Real.pi))) (𝓝 0) (𝓝 0) := by
          have := (Real.continuousAt_rpow_const 0 (-(θ / Real.pi)) (Or.inr hκ.le)).tendsto
          rwa [Real.zero_rpow hκ.ne'] at this
        have h1' : Tendsto (fun x : ℝ => x ^ (-(θ / Real.pi))) (𝓝[>] 0) (𝓝 0) :=
          h1.mono_left nhdsWithin_le_nhds
        have := (h1'.pow 2).const_mul 4
        simpa using this
      have hz0 : Tendsto (fun y => e y ^ 2 / (y ^ (θ / Real.pi)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ hz
        · exact Eventually.of_forall fun y => by positivity
        · filter_upwards [self_mem_nhdsWithin] with y hy0
          have hy0' : 0 < y := hy0
          have h2 : e y ≤ 2 := eps_norm_le_two h.hG0 h.hG1 h.hGs (by simpa using hy0'.le)
          have h2' : e y ^ 2 ≤ 4 := by nlinarith [norm_nonneg (lawDefect qG (I * y))]
          have : 0 < (y ^ (θ / Real.pi)) ^ 2 := by positivity
          rw [div_le_iff₀ this, Real.rpow_neg hy0'.le, inv_pow, mul_assoc]
          have h3 : ((y ^ (θ / Real.pi)) ^ 2)⁻¹ * (y ^ (θ / Real.pi)) ^ 2 = 1 := inv_mul_cancel₀ this.ne'
          calc e y ^ 2 ≤ 4 := h2'
            _ = 4 * (((y ^ (θ / Real.pi)) ^ 2)⁻¹ * (y ^ (θ / Real.pi)) ^ 2) := by rw [h3, mul_one]
      have := tendsto_nhds_unique hE hz0
      exact (Real.exp_pos _).ne' this
  have hlamPlus : θ = Real.arccos ρ := by
    rcases hlam with rfl | rfl
    · rw [hθ, arg_lamPlus h.hσL h.hσR h.hρ0 h.hρ1]
    · exfalso
      have : θ < 0 := Complex.arg_neg_iff.2 (lamMinus_im h.hσL h.hσR h.hρ0 (by linarith [h.hρ1]))
      linarith
  rw [← hlamPlus]
  have hg0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ^ (θ / Real.pi) :=
    eventually_nhdsWithin_of_forall fun y hy0 => Real.rpow_pos_of_pos hy0 _
  have hnn1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ e y := Eventually.of_forall fun y => norm_nonneg _
  have hnn2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ d y := Eventually.of_forall fun y => norm_nonneg _
  have hE' := tendsto_div_of_sq hnn1 hg0 hE
  have hD' := tendsto_div_of_sq hnn2 hg0 hD
  have hKe : √(Real.exp (L + c)) = √(σL / σR) * Real.exp (L / 2) := by
    rw [Real.exp_add, Real.sqrt_mul (Real.exp_pos _).le, hexpc, ← Real.exp_half, mul_comm]
  have hKd : √(Real.exp (L - c)) = √(σR / σL) * Real.exp (L / 2) := by
    rw [Real.exp_sub, Real.sqrt_div (Real.exp_pos _).le, hexpc, ← Real.exp_half]
    have h1 : σR / σL = (σL / σR)⁻¹ := (inv_div σL σR).symm
    rw [h1, Real.sqrt_inv]
    ring
  refine ⟨L, ?_, ?_⟩
  · have hlo := isLittleO_of_tendsto_div hg0 hE'
    rw [hKe] at hlo
    refine isLittleO_norm_left.1 ?_
    refine (hlo.norm_left).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hz := lawDefect_I_mul_eq h.hG0 h.hG1 h.hGs hy0
    rw [Real.norm_eq_abs]
    conv_rhs => rw [hz]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · have hlo := isLittleO_of_tendsto_div hg0 hD'
    rw [hKd] at hlo
    refine isLittleO_norm_left.1 ?_
    refine (hlo.norm_left).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy0
    have hz := lawDefect_I_mul_eq h.hH0 h.hH1 h.hHs hy0
    rw [Real.norm_eq_abs]
    conv_rhs => rw [hz]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end BipolarUniversality.Sec5
