module

public import BipolarUniversality.Infrastructure.StableFCLT.LevyConstant.Laplace
public import BipolarUniversality.Infrastructure.StableFCLT.LevyConstant.TailSwap

/-!
# The damped Lévy integral

For `Re z > 0`, `0 < α < 2`, `α ≠ 1`:
`∫₀^∞ (e^{-zy} - 1 + z y 1_{α>1}) y^{-α-1} dy = -(1/α) Γ(1-α) z^α`.
-/

open MeasureTheory Set Filter Complex
open scoped Topology

namespace BipolarUniversality.StableFCLT

public section

lemma mul_one_div_cpow {z : ℂ} (hz : 0 < z.re) (β : ℝ) :
    z * (1 / z) ^ (((1 - β : ℝ)) : ℂ) = z ^ (β : ℂ) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have harg : z.arg ≠ Real.pi := by
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
    intro h
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  rw [one_div, Complex.inv_cpow _ _ harg]
  push_cast
  rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  have : z ^ (β : ℂ) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp [hz0]
  field_simp

/-- The case `0 < β < 1`. -/
lemma levyF_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ => (Complex.exp (-(z * (y : ℂ))) - 1) * ((y ^ (-β - 1) : ℝ) : ℂ))
      (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), (Complex.exp (-(z * (y : ℂ))) - 1) * ((y ^ (-β - 1) : ℝ) : ℂ) =
      -((1 / β : ℝ) : ℂ) * Complex.Gamma ((1 - β : ℝ) : ℂ) * z ^ (β : ℂ) := by
  have ha : 0 < 1 - β := by linarith
  let h : ℝ → ℂ := fun s => -z * Complex.exp (-(z * (s : ℂ)))
  have hc : Continuous h := by fun_prop
  have hG : ∀ y : ℝ, ∫ s in (0 : ℝ)..y, h s = Complex.exp (-(z * (y : ℂ))) - 1 := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Complex.exp (-(z * (s : ℂ))))]
    · simp
    · intro s _
      have h0 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
      have h1 : HasDerivAt (fun s : ℝ => -(z * (s : ℂ))) (-z) s := h0.neg
      simpa [h, mul_comm] using h1.cexp
    · exact hc.intervalIntegrable _ _
  have hint : IntegrableOn (fun s : ℝ => h s * ((s ^ (-β) : ℝ) : ℂ)) (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => -z * (((s ^ (1 - β - 1) : ℝ) : ℂ) *
        Complex.exp (-(z * (s : ℂ))))) (Ioi 0) := (integrableOn_laplacePow ha hz).const_mul (-z)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [h]
    rw [show 1 - β - 1 = -β by ring]
    ring
  obtain ⟨hI, hV⟩ := tail_swap hβ0 hc hint
  simp_rw [hG] at hI hV
  refine ⟨hI, ?_⟩
  rw [hV]
  have h2 : ∫ s in Ioi (0 : ℝ), h s * ((s ^ (-β) : ℝ) : ℂ) = -z * laplacePow (1 - β) z := by
    unfold laplacePow
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [h]
    rw [show 1 - β - 1 = -β by ring]
    ring
  rw [h2, laplacePow_eq ha hz]
  have := mul_one_div_cpow hz β
  calc ((1 / β : ℝ) : ℂ) * (-z * ((1 / z) ^ (((1 - β : ℝ)) : ℂ) * Complex.Gamma ((1 - β : ℝ) : ℂ)))
      = -((1 / β : ℝ) : ℂ) * Complex.Gamma ((1 - β : ℝ) : ℂ) *
          (z * (1 / z) ^ (((1 - β : ℝ)) : ℂ)) := by ring
    _ = _ := by rw [this]

/-- The case `1 < α < 2`. -/
lemma levyF_gt_one {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ =>
      (Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ)) * ((y ^ (-α - 1) : ℝ) : ℂ)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ),
      (Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ)) * ((y ^ (-α - 1) : ℝ) : ℂ) =
      -((1 / α : ℝ) : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ) * z ^ (α : ℂ) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨hI1, hV1⟩ := levyF_lt_one (β := α - 1) (by linarith) (by linarith) hz
  have hexp : -(α - 1) - 1 = -α := by ring
  rw [hexp] at hI1 hV1
  let h : ℝ → ℂ := fun s => -z * (Complex.exp (-(z * (s : ℂ))) - 1)
  have hc : Continuous h := by fun_prop
  have hG : ∀ y : ℝ, ∫ s in (0 : ℝ)..y, h s =
      Complex.exp (-(z * (y : ℂ))) - 1 + z * (y : ℂ) := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Complex.exp (-(z * (s : ℂ))) - 1 + z * (s : ℂ))]
    · simp
    · intro s _
      have h0 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
      have h1 : HasDerivAt (fun s : ℝ => -(z * (s : ℂ))) (-z) s := h0.neg
      have h2 := ((h1.cexp.sub_const 1).add h0)
      convert h2 using 1
      simp only [h]
      ring
    · exact hc.intervalIntegrable _ _
  have hint : IntegrableOn (fun s : ℝ => h s * ((s ^ (-α) : ℝ) : ℂ)) (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => -z * ((Complex.exp (-(z * (s : ℂ))) - 1) *
        ((s ^ (-α) : ℝ) : ℂ))) (Ioi 0) := hI1.const_mul (-z)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    simp only [h]
    ring
  obtain ⟨hI, hV⟩ := tail_swap (by linarith : 0 < α) hc hint
  simp_rw [hG] at hI hV
  refine ⟨hI, ?_⟩
  rw [hV]
  have h2 : ∫ s in Ioi (0 : ℝ), h s * ((s ^ (-α) : ℝ) : ℂ) =
      -z * ∫ s in Ioi (0 : ℝ), (Complex.exp (-(z * (s : ℂ))) - 1) * ((s ^ (-α) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [h]
    ring
  rw [h2, hV1]
  have hg : Complex.Gamma ((1 - (α - 1) : ℝ) : ℂ) =
      ((1 - α : ℝ) : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ) := by
    have hne : ((1 - α : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    have := Complex.Gamma_add_one ((1 - α : ℝ) : ℂ) hne
    rw [show ((1 - (α - 1) : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) + 1 by push_cast; ring]
    exact this
  rw [hg]
  have hzz : z * z ^ ((α - 1 : ℝ) : ℂ) = z ^ (α : ℂ) := by
    rw [show ((α - 1 : ℝ) : ℂ) = (α : ℂ) - 1 by push_cast; ring, Complex.cpow_sub _ _ hz0,
      Complex.cpow_one]
    have : z ^ (α : ℂ) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp [hz0]
    field_simp
  have hα0 : (α : ℂ) ≠ 0 := by norm_cast; linarith
  have hα1' : ((α - 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  rw [← hzz]
  push_cast at hα1' ⊢
  field_simp
  ring

/-- **The damped Lévy integral.**  For `Re z > 0`, `0 < α < 2`, `α ≠ 1`. -/
theorem levyF_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ =>
      (Complex.exp (-(z * (y : ℂ))) - 1 + (if 1 < α then z * (y : ℂ) else 0)) *
        ((y ^ (-α - 1) : ℝ) : ℂ)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ),
      (Complex.exp (-(z * (y : ℂ))) - 1 + (if 1 < α then z * (y : ℂ) else 0)) *
        ((y ^ (-α - 1) : ℝ) : ℂ) =
      -((1 / α : ℝ) : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ) * z ^ (α : ℂ) := by
  rcases lt_or_gt_of_ne hα1 with h | h
  · simpa [not_lt.2 h.le] using levyF_lt_one hα0 h hz
  · simpa [h] using levyF_gt_one h hα2 hz

end

end BipolarUniversality.StableFCLT
