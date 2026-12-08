module

public import BipolarUniversality.Internal.Sec5.Lemma54

/-!
# The auxiliary functions `T₁`, `T₂` of §5.3.1 and the boundary estimates (5.22)

Source: `paper.txt:L2900-L2990`, PDF pp. 46-47 ((5.18)-(5.22), Lemma 5.4).

`CoreHyp` is the package of hypotheses of the abstract §5 core: laws `qG, qH` on `ℤ≥1`
(`G(t) = lawChar qG t`, `H(t) = lawChar qH t`), the Lemma 5.1 relation (5.5) and the Lemma 5.3 bound.
It is shown to hold for the real objects in `Sec5/Prop21.lean` (`coreHyp_of_weights`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec5

/-- Hypotheses of the abstract core of §5.  The relation `h51` is the conclusion (5.5) of Lemma 5.1
(`lemma_5_1_expansion`), `h53` is Lemma 5.3. -/
structure CoreHyp (σL σR ρ η : ℝ) (qG qH : ℤ → ℝ) : Prop where
  hσL : 0 < σL
  hσR : 0 < σR
  hρ0 : -1 < ρ
  hρ1 : ρ < 0
  hη0 : 0 < η
  hη1 : η < 1
  hG0 : ∀ k, 0 ≤ qG k
  hG1 : HasSum qG 1
  hGs : ∀ k < 1, qG k = 0
  hGne : ∃ k l : ℤ, 0 < qG k ∧ 0 < qG l ∧ k ≠ l
  hH0 : ∀ k, 0 ≤ qH k
  hH1 : HasSum qH 1
  hHs : ∀ k < 1, qH k = 0
  hHne : ∃ k l : ℤ, 0 < qH k ∧ 0 < qH l ∧ k ≠ l
  h51 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar qG t)) ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * ((1 - (starRingEnd ℂ) (lawChar qG t)) * lawDefect qH t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * lawDefect qH t ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => (‖1 - (starRingEnd ℂ) (lawChar qG t)‖ + ‖lawDefect qH t‖) ^ (2 + η)
  h53 : ∃ C : ℝ, ∀ t : ℝ, ‖lawDefect qG t‖ ≤ C * √|t|

/-- `T₁(z) = Log ε(z) + Log δ(z) - (2θ/π) Log (-iz)` (5.18). -/
noncomputable def T1 (qG qH : ℤ → ℝ) (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (lawDefect qG z) + Complex.log (lawDefect qH z) -
    ((2 * θ / Real.pi : ℝ) : ℂ) * Complex.log (-I * z)

/-- `T₂(z) = Log ε(z) - Log δ(z) - log (σ_L/σ_R)` (5.19), with `c = log (σ_L/σ_R)`. -/
noncomputable def T2 (qG qH : ℤ → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  Complex.log (lawDefect qG z) - Complex.log (lawDefect qH z) - (c : ℂ)

/-- `V₁ = Im T₁`, with the value `0` at the origin (5.23). -/
noncomputable def S1 (qG qH : ℤ → ℝ) (θ : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else (T1 qG qH θ z).im

/-- `U₂ = Re T₂`, with the value `0` at the origin (5.23). -/
noncomputable def S2 (qG qH : ℤ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else (T2 qG qH c z).re

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem arg_neg_I_mul_real_pos {t : ℝ} (ht : 0 < t) : Complex.arg (-I * (t : ℂ)) = -(Real.pi / 2) := by
  have : -I * (t : ℂ) = (t : ℂ) * (-I) := by ring
  rw [this, Complex.arg_real_mul _ ht, Complex.arg_neg_I]

theorem arg_neg_I_mul_real_neg {t : ℝ} (ht : t < 0) : Complex.arg (-I * (t : ℂ)) = Real.pi / 2 := by
  have : -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.arg_real_mul _ (by linarith), Complex.arg_I]

theorem T1_im_real_pos (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    (T1 qG qH θ t).im = (lawDefect qG t).arg + (lawDefect qH t).arg + θ := by
  have hpi := Real.pi_pos
  simp only [T1, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.im_ofReal_mul]
  rw [arg_neg_I_mul_real_pos ht]
  field_simp
  ring

theorem T1_im_real_neg (θ : ℝ) {t : ℝ} (ht : t < 0) :
    (T1 qG qH θ t).im = (lawDefect qG t).arg + (lawDefect qH t).arg - θ := by
  have hpi := Real.pi_pos
  simp only [T1, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.im_ofReal_mul]
  rw [arg_neg_I_mul_real_neg ht]
  field_simp

theorem T2_re (c : ℝ) (z : ℂ) :
    (T2 qG qH c z).re = Real.log ‖lawDefect qG z‖ - Real.log ‖lawDefect qH z‖ - c := by
  simp [T2, Complex.log_re]

theorem arg_eps_neg (hq0 : ∀ k, 0 ≤ qG k) (hq1 : HasSum qG 1) (t : ℝ) :
    (lawDefect qG ((-t : ℝ) : ℂ)).arg = -(lawDefect qG t).arg := by
  rw [eps_neg_real t]
  exact arg_conj_eq_neg (Or.inr (eps_re_nonneg_real hq0 hq1 t))

theorem norm_eps_neg (t : ℝ) : ‖lawDefect qG ((-t : ℝ) : ℂ)‖ = ‖lawDefect qG t‖ := by
  rw [eps_neg_real t, Complex.norm_conj]

/-- The boundary estimates (5.22): for small real `t ≠ 0`, `|V₁(t)| ≤ C |t|^{η/2}` and
`|U₂(t)| ≤ C |t|^{η/2}`. -/
theorem boundary_bounds (h : CoreHyp σL σR ρ η qG qH) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < |t| → |t| < r₁ →
        lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
        |(T1 qG qH lam.arg t).im| ≤ C * |t| ^ (η / 2) ∧
        |(T2 qG qH (Real.log (σL / σR)) t).re| ≤ C * |t| ^ (η / 2) := by
  obtain ⟨r₁, hr₁, lam, hlam, C₁, K, hC₁, hK, hb⟩ := lemma54_pos h.hσL h.hσR h.hρ0 h.hρ1 h.hη0
    h.hG0 h.hG1 h.hGne h.hH0 h.hH1 h.hHne h.h51
  obtain ⟨C53, h53⟩ := h.h53
  set B : ℝ := (1 + K) * max C53 0 with hB
  have hB0 : 0 ≤ B := by positivity
  -- the bound for `0 < t`
  have key : ∀ t : ℝ, 0 < t → t < r₁ →
      lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
      |(lawDefect qG t).arg + (lawDefect qH t).arg + lam.arg| ≤ (C₁ * B ^ η + 1) * t ^ (η / 2) ∧
      |Real.log ‖lawDefect qG t‖ - Real.log ‖lawDefect qH t‖ - Real.log (σL / σR)| ≤
        (C₁ * B ^ η + 1) * t ^ (η / 2) := by
    intro t ht0 htr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb t ⟨ht0, htr⟩
    have hε : ‖lawDefect qG t‖ ≤ max C53 0 * √t := by
      have := h53 t
      rw [abs_of_pos ht0] at this
      exact this.trans (by gcongr; exact le_max_left _ _)
    have ha : ‖lawDefect qG t‖ + ‖lawDefect qH t‖ ≤ B * √t := by
      calc _ ≤ ‖lawDefect qG t‖ + K * ‖lawDefect qG t‖ := by linarith
        _ = (1 + K) * ‖lawDefect qG t‖ := by ring
        _ ≤ (1 + K) * (max C53 0 * √t) := by gcongr
        _ = B * √t := by rw [hB]; ring
    have hapow : (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ≤ B ^ η * t ^ (η / 2) := by
      calc _ ≤ (B * √t) ^ η := Real.rpow_le_rpow (by positivity) ha h.hη0.le
        _ = B ^ η * (√t) ^ η := Real.mul_rpow hB0 (Real.sqrt_nonneg _)
        _ = B ^ η * t ^ (η / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; ring_nf
    have hmono : C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ≤ (C₁ * B ^ η + 1) * t ^ (η / 2) := by
      have : 0 ≤ t ^ (η / 2) := Real.rpow_nonneg ht0.le _
      calc _ ≤ C₁ * (B ^ η * t ^ (η / 2)) := by gcongr
        _ ≤ (C₁ * B ^ η + 1) * t ^ (η / 2) := by nlinarith
    refine ⟨h1, h2, h3.trans hmono, ?_⟩
    rw [← Real.log_div (norm_pos_iff.2 h1).ne' (norm_pos_iff.2 h2).ne']
    exact h4.trans hmono
  refine ⟨r₁, hr₁, lam, hlam, C₁ * B ^ η + 1, by positivity, fun t ht0 htr => ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.1 ht0) with hneg | hpos
  · -- `t < 0`
    have hs0 : 0 < -t := by linarith
    have hsr : -t < r₁ := by rwa [abs_of_neg hneg] at htr
    obtain ⟨h1, h2, h3, h4⟩ := key (-t) hs0 hsr
    have e1 : lawDefect qG t = lawDefect qG ((-(-t) : ℝ) : ℂ) := by rw [neg_neg]
    have e2 : lawDefect qH t = lawDefect qH ((-(-t) : ℝ) : ℂ) := by rw [neg_neg]
    have hnz1 : lawDefect qG t ≠ 0 := by
      rw [e1, eps_neg_real]; simpa using h1
    have hnz2 : lawDefect qH t ≠ 0 := by
      rw [e2, eps_neg_real]; simpa using h2
    refine ⟨hnz1, hnz2, ?_, ?_⟩
    · rw [T1_im_real_neg _ hneg, e1, e2, arg_eps_neg h.hG0 h.hG1, arg_eps_neg h.hH0 h.hH1,
        abs_of_neg hneg]
      calc _ = |(lawDefect qG (-t : ℝ)).arg + (lawDefect qH (-t : ℝ)).arg + lam.arg| := by
            rw [← abs_neg]; ring_nf
        _ ≤ _ := h3
    · have n1 : ‖lawDefect qG t‖ = ‖lawDefect qG ((-t : ℝ) : ℂ)‖ := by
        have := norm_eps_neg (qG := qG) (-t); rwa [neg_neg] at this
      have n2 : ‖lawDefect qH t‖ = ‖lawDefect qH ((-t : ℝ) : ℂ)‖ := by
        have := norm_eps_neg (qG := qH) (-t); rwa [neg_neg] at this
      rw [T2_re, n1, n2, abs_of_neg hneg]
      exact h4
  · have htp : 0 < t := hpos
    rw [abs_of_pos htp] at htr ⊢
    obtain ⟨h1, h2, h3, h4⟩ := key t htp htr
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [T1_im_real_pos _ htp]; exact h3
    · rw [T2_re]; exact h4

end BipolarUniversality.Sec5
