module

public import BipolarUniversality.Internal.Sec5.Lemma54
public import BipolarUniversality.Infrastructure.Sec6Aux.ExplicitLog

/-!
# Proposition 6.2 / (6.12) for the SDP case, by reflection

Source: `paper.txt:L3620-L3660` (Proposition 6.2) and L3790-L3800 ((6.12), (6.13)), PDF pp. 57, 60.

With `refl q k = q (-k)` one has `lawChar (refl q) t = conj (lawChar q t)` for real `t`, so Lemma 6.1 for `(qG, qH)` is
Lemma 5.1 for `(refl qG, refl qH)`.  The one-sided Lemma 5.4 (`lemma54_pos`, valid for arbitrary laws)
then gives: there are `λ ∈ {λ₊, λ₋}` and `C₁ > 0` with, for small `t > 0`,
`|arg ε(t) + arg δ(t) - arg λ| ≤ C₁ a(t)^η` and `|log (|ε|/|δ|) - log (σ_L/σ_R)| ≤ C₁ a(t)^η`,
where `ε = lawDefect qG`, `δ = lawDefect qH` (here `δ(t) = 1 - H(t)`, the complex conjugate of the paper's `δ̄(t)`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics
open BipolarUniversality.CharFun BipolarUniversality.Sec5 BipolarUniversality.Sec6Aux

namespace BipolarUniversality.Sec6

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

/-- Lemma 6.1 in the form delivered by `lemma_6_1_expansion`. -/
def Rel61 (σL σR ρ η : ℝ) (qG qH : ℤ → ℝ) : Prop :=
  (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * lawDefect qG t ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * (lawDefect qG t * (1 - (starRingEnd ℂ) (lawChar qH t)))
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar qH t)) ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
    fun t : ℝ => (‖lawDefect qG t‖ + ‖1 - (starRingEnd ℂ) (lawChar qH t)‖) ^ (2 + η)

theorem sdp_ratio (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hG : SdpLaw qG) (hH : SdpLaw qH) (h61 : Rel61 σL σR ρ η qG qH) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t ∈ Set.Ioo 0 r₁,
        lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
        |(lawDefect qG t).arg + (lawDefect qH t).arg - lam.arg| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ∧
        |Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖) - Real.log (σL / σR)| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η := by
  have e1 : ∀ t : ℝ, 1 - (starRingEnd ℂ) (lawChar (refl qG) t) = lawDefect qG t := fun t => by
    rw [lawChar_refl_real, Complex.conj_conj]; rfl
  have e2 : ∀ t : ℝ, lawDefect (refl qH) t = 1 - (starRingEnd ℂ) (lawChar qH t) := fun t => by
    unfold lawDefect; rw [lawChar_refl_real]
  have h51 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar (refl qG) t)) ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * ((1 - (starRingEnd ℂ) (lawChar (refl qG) t)) *
            lawDefect (refl qH) t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * lawDefect (refl qH) t ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => (‖1 - (starRingEnd ℂ) (lawChar (refl qG) t)‖ + ‖lawDefect (refl qH) t‖) ^ (2 + η) := by
    simp only [e1, e2]
    exact h61
  obtain ⟨r₁, hr₁, lam, hlam, C₁, K, hC₁, hK, hb⟩ := lemma54_pos hσL hσR hρ0 hρ1 hη0
    (refl_nonneg hG.nonneg) (hasSum_refl hG.sum_one) (refl_two_pos hG.two_pos)
    (refl_nonneg hH.nonneg) (hasSum_refl hH.sum_one) (refl_two_pos hH.two_pos) h51
  refine ⟨r₁, hr₁, lam, hlam, C₁, hC₁, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hb t ht
  simp only [lawDefect_refl_real] at h1 h2 h3 h4
  have hre1 : 0 ≤ (lawDefect qG t).re := lawDefect_re_nonneg qG hG.nonneg hG.sum_one t
  have hre2 : 0 ≤ (lawDefect qH t).re := lawDefect_re_nonneg qH hH.nonneg hH.sum_one t
  refine ⟨fun h0 => h1 (by rw [h0]; simp), fun h0 => h2 (by rw [h0]; simp), ?_, ?_⟩
  · rw [arg_conj_eq_neg (Or.inr hre1), arg_conj_eq_neg (Or.inr hre2)] at h3
    simp only [Complex.norm_conj] at h3
    rw [← abs_neg]
    convert h3 using 2; ring
  · simpa only [Complex.norm_conj] using h4

end BipolarUniversality.Sec6
