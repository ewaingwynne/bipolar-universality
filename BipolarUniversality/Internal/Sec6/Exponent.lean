module

public import BipolarUniversality.Internal.Sec6.Core
public import BipolarUniversality.Infrastructure.Sec6Aux.ExponentRange

/-!
# The abstract SDP expansion with the exponent `2 - arccos ρ / π`

Source: `paper.txt:L4125-L4200`, PDF pp. 66-67 (end of the proof of Proposition 2.3).

`sdp_core` gives `ε(iy) = -K y^α (1 + o(1))` with `α = (m - n) - arccos ρ / π`.  Since `1 ≤ α ≤ 2`
(`one_le_alpha`, `alpha_le_two`) and `arccos ρ / π ∈ (1/2, 1)`, the integer `m - n` equals `2`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Sec6Aux

namespace BipolarUniversality.Sec6

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

/-- **Abstract SDP expansion**: `ε(iy) = -√(σ_L/σ_R) e^{c₁/2} y^{2 - arccos ρ/π} (1 + o(1))`,
`δ(iy) = -√(σ_R/σ_L) e^{c₁/2} y^{2 - arccos ρ/π} (1 + o(1))`. -/
theorem sdp_expansion (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hη1 : η < 1) (hG : SdpLaw qG) (hH : SdpLaw qH) (h61 : Rel61 σL σR ρ η qG qH) :
    ∃ c₁ : ℝ,
      (fun y : ℝ => lawDefect qG (I * y) +
          ((√(σL / σR) * Real.exp (c₁ / 2) * y ^ (2 - Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (2 - Real.arccos ρ / Real.pi)) ∧
      (fun y : ℝ => lawDefect qH (I * y) +
          ((√(σR / σL) * Real.exp (c₁ / 2) * y ^ (2 - Real.arccos ρ / Real.pi) : ℝ) : ℂ))
        =o[𝓝[>] 0] (fun y : ℝ => y ^ (2 - Real.arccos ρ / Real.pi)) := by
  have hpi := Real.pi_pos
  obtain ⟨n, m, c₁, h1, h2⟩ := sdp_core hσL hσR hρ0 hρ1 hη0 hη1 hG hH h61
  have hK : 0 < √(σL / σR) * Real.exp (c₁ / 2) := by
    have : 0 < σL / σR := by positivity
    positivity
  have hα1 := one_le_alpha hG hK h1
  have hα2 := alpha_le_two hG h1
  have hθ1 : Real.pi / 2 < Real.arccos ρ := by
    have : ¬ Real.arccos ρ ≤ Real.pi / 2 := fun h => by
      have := Real.arccos_le_pi_div_two.1 h; linarith
    exact not_le.1 this
  have hθ2 : Real.arccos ρ < Real.pi := Real.arccos_lt_pi.2 hρ0
  have hq1 : 1 / 2 < Real.arccos ρ / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
  have hq2 : Real.arccos ρ / Real.pi < 1 := by rw [div_lt_one hpi]; exact hθ2
  have hN1 : (1 : ℝ) < ((m - n : ℤ) : ℝ) := by linarith
  have hN2 : ((m - n : ℤ) : ℝ) < 3 := by linarith
  have hN : m - n = 2 := by
    have a : (1 : ℤ) < m - n := by exact_mod_cast hN1
    have b : m - n < 3 := by exact_mod_cast hN2
    omega
  have hcast : ((m - n : ℤ) : ℝ) = 2 := by rw [hN]; norm_num
  rw [hcast] at h1 h2
  exact ⟨c₁, h1, h2⟩

end BipolarUniversality.Sec6
