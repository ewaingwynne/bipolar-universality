module

public import BipolarUniversality.Internal.Sec5.Prop21
public import BipolarUniversality.Infrastructure.CharFun.TailBound

/-!
# Lemma 5.3, Step 0: from a tail bound for `-X(1)` to the Hölder bound `|1 - G(t)| ≤ C √|t|`

The paper (proof of Lemma 5.3, first paragraph) reduces `|ε(t)| ≤ C √|t|` to `P(X(1) ≤ -n) ≤ C' n^{-1/2}`
by Lemma A.2 (`BipolarUniversality.CharFun.lawChar_sub_one_le`, `α = 1/2`).  Here the reduction is carried
out for the real objects: `charFunG W ldp X = lawChar (qGOf W X)` on the real axis, and the tail sum of
`qGOf W X` is `P(X(1) - X(0) ≤ -n)`, which equals `P(X(1) ≤ -n)` because `X(0) = 0` almost surely.

The main result of this file is `lemma_5_3_bound_of_tail`, a conditional helper (distinct name from the
final `lemma_5_3_bound`): the hypothesis is exactly the tail estimate of the paper.
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Complex
open BipolarUniversality.CharFun BipolarUniversality.Sec5

/-- The mass of `{x ≤ -n}` for the law of an integer variable is the tail sum of its mass function
`pmfNeg`. -/
theorem tsum_pmfNeg_eq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℤ} (hD : Measurable D) (n : ℕ) :
    ∑' k : ℕ, pmfNeg P D ((n : ℤ) + k) = P.real {ω | D ω ≤ -(n : ℤ)} := by
  have hP : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  set μ := P.map D with hμ
  have hind : Integrable (fun x : ℤ => (Set.Iic (-(n : ℤ))).indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h1 := Sec5Aux.hasSum_measureReal_smul hind
  have hint : ∫ x : ℤ, (Set.Iic (-(n : ℤ))).indicator (fun _ => (1 : ℝ)) x ∂μ =
      P.real {ω | D ω ≤ -(n : ℤ)} := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, hμ, Measure.real,
      Measure.map_apply hD measurableSet_Iic]
    rfl
  rw [hint] at h1
  let g : ℕ → ℤ := fun k => -((n : ℤ) + k)
  have hg : Function.Injective g := fun a b h => by simp only [g] at h; omega
  have h2 : HasSum ((fun x : ℤ => μ.real {x} • (Set.Iic (-(n : ℤ))).indicator
      (fun _ => (1 : ℝ)) x) ∘ g) (P.real {ω | D ω ≤ -(n : ℤ)}) := by
    rw [hg.hasSum_iff]
    · exact h1
    · intro x hx
      have : ¬ x ≤ -(n : ℤ) := fun hle => hx ⟨(-x - n).toNat, by simp only [g]; omega⟩
      simp [this]
  rw [← h2.tsum_eq]
  refine tsum_congr fun k => ?_
  have hle : g k ∈ Set.Iic (-(n : ℤ)) := by simp only [g, Set.mem_Iic]; omega
  simp only [Function.comp, Set.indicator_of_mem hle, smul_eq_mul, mul_one, pmfNeg, hμ, g]

/-- Lemma 5.3, Step 0 (conditional helper): the tail estimate `P(X(1) ≤ -n) ≤ C n^{-1/2}` implies the
bound `|1 - G(t)| ≤ C' √|t|` for all real `t`.  The binders `W X hX hBX` are those of `prop_2_1`. -/
theorem lemma_5_3_bound_of_tail (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (C : ℝ) (hC : 0 < C)
    (htail : ∀ n : ℕ, 1 ≤ n → W.lawZ.real {ξ | X ξ 1 ≤ -(n : ℤ)} ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ C' : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C' * √|t| := by
  obtain ⟨C₁, -, hC₁⟩ := lawChar_sub_one_le (1 / 2) C (by norm_num) (by norm_num) hC
  refine ⟨C₁, fun t => ?_⟩
  have hG : charFunG W XDPKind.ldp X (t : ℂ) = lawChar (qGOf W X) t :=
    charFunG_eq_lawChar hX hBX _ (by simp)
  have htl : ∀ n : ℕ, 1 ≤ n → ∑' k : ℕ, qGOf W X ((n : ℤ) + k) ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    have h1 : ∑' k : ℕ, qGOf W X ((n : ℤ) + k) =
        W.lawZ.real {ξ | X ξ 1 - X ξ 0 ≤ -(n : ℤ)} := tsum_pmfNeg_eq_real (measurable_incrX hX) n
    have h2 : W.lawZ.real {ξ | X ξ 1 - X ξ 0 ≤ -(n : ℤ)} = W.lawZ.real {ξ | X ξ 1 ≤ -(n : ℤ)} := by
      refine measureReal_congr ?_
      filter_upwards [X_zero_ae hBX] with ξ h
      simp [h]
    rw [h1, h2]
    exact htail n hn
  have := hC₁ (qGOf W X) qGOf_nonneg (hasSum_qGOf hX) (fun k hk => qGOf_supp hX hBX k (by omega)) htl t
  rw [hG, norm_sub_rev, Real.sqrt_eq_rpow]
  exact this

end BipolarUniversality.Lemma53
