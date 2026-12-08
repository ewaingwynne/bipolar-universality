module

public import BipolarUniversality.Infrastructure.StableFCLT.Tail.AbelianPos
public import DirectedDistances.Probability.ScaledWindowModulusGtOne

/-!
# Stable FCLT packet P3: the window tightness input

The DLQG1 window tightness theorems `scaledPartialSumWindow_isTight_lt_one'` and
`scaledPartialSumWindow_isTight_gt_one` take a global bound `P(|ζ₀| > x) ≤ C x^{-α}` for `x ≥ 1`.
Here the hypothesis is stated by the two one-sided regular-variation tails, in both regimes
`α < 1` and `1 < α < 2` (design `review/plans/fclt-design.md`, §3.4, packet P3).
-/

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- Two one-sided regularly varying tails give a global two-sided power bound
`P(|Z| > x) ≤ C x^{-α}` for `x ≥ 1`, with `C > 0`. -/
theorem exists_abs_tail_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {α Cp Cm : ℝ} (hα0 : 0 < α)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -Z ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Z ω|} ≤ C * x ^ (-α) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_tail_bound P hα0 hup
  obtain ⟨K₂, hK₂, h₂⟩ := exists_tail_bound P hα0 hlow
  refine ⟨K₁ + K₂, by positivity, fun x hx => ?_⟩
  have hsub : {ω | x < |Z ω|} ⊆ {ω | x < Z ω} ∪ {ω | x < -Z ω} := by
    intro ω h
    simp only [mem_ofPred_eq, mem_union] at h ⊢
    rcases lt_abs.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc P.real {ω | x < |Z ω|} ≤ P.real ({ω | x < Z ω} ∪ {ω | x < -Z ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | x < Z ω} + P.real {ω | x < -Z ω} := measureReal_union_le _ _
    _ ≤ K₁ * x ^ (-α) + K₂ * x ^ (-α) := add_le_add (h₁ x hx) (h₂ x hx)
    _ = (K₁ + K₂) * x ^ (-α) := by ring

/-- **(tightness input)** The DLQG1 window tightness in both regimes, with hypotheses stated by
tails. -/
theorem halfWindow_isTight_of_regularTails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (hi : iIndepFun ζ P) (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < ζ 0 ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -ζ 0 ω} - Cm * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable (ζ 0) P ∧ ∫ ω, ζ 0 ω ∂P = 0) {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ α n hT)) := by
  obtain ⟨C, hC, hTail⟩ := exists_abs_tail_bound P hα0 hup hlow
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact scaledPartialSumWindow_isTight_lt_one' P ζ hm hi hd hα0 hlt hC hTail hT
  · obtain ⟨hint, hm0⟩ := hmean hgt
    exact scaledPartialSumWindow_isTight_gt_one P ζ hm hi hd hgt hα2 hC hTail hint hm0 hT

end

end

end BipolarUniversality.StableFCLT
