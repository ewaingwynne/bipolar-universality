module

public import BipolarUniversality.Infrastructure.StableFCLT.Decomposition
public import BipolarUniversality.Infrastructure.StableFCLT.Glue
public import BipolarUniversality.Infrastructure.StableFCLT.Slutsky
public import BipolarUniversality.Infrastructure.StableFCLT.HalfLine
public import BipolarUniversality.Frozen.Defs.LevyPartitionLaw

/-!
# Whole-line stable FCLT (packet P6)

Ported from directed-distance-ust (author's project),
`DirectedUST/Infrastructure/LimitTheory/HeavyTail/TwoSided.lean`; changes: the exponent `3/2` is
replaced by a general `α ∈ (0,2) \ {1}`, the single upward-jump law by two independent halves with
Lévy-form exponents `levyExponent α CRp CRm` and `levyExponent α CLm CLp` (the left half is
`ζ^L_j = -ξ_{-(j+1)}`, hence the swap), the tail and mean hypotheses are the two-sided regular
variation ones of `halfLine_fclt_stable`, and the integer-valued corollaries are dropped.

* `wholeLine_fclt_stable`: the rescaled whole-line path of the two-sided walk of an independent
  family, identically distributed on `k ≥ 1` and on `k ≤ 0`, with regularly varying two-sided tails
  converges in the local J1 topology to the glue of two independent half-line limits.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Identically distributed variables have the same upper tail function. -/
theorem real_lt_eq_of_identDistrib {P : Measure Ω} {A B : Ω → ℝ} (h : IdentDistrib A B P P)
    (x : ℝ) : P.real {ω | x < A ω} = P.real {ω | x < B ω} := by
  have := h.measure_mem_eq (measurableSet_Ioi (a := x))
  simpa [measureReal_def, Set.preimage] using congrArg ENNReal.toReal this

/-- Independence of the positive half `ζ⁺ j = ξ (j + 1)`. -/
theorem posHalf_iIndepFun (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (hind : iIndepFun ξ P) :
    iIndepFun (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω) P :=
  hind.precomp (g := fun j : ℕ => (j : ℤ) + 1) (fun a b h => by simpa using h)

/-- Identical distribution of the positive half. -/
theorem posHalf_identDistrib (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P) (j : ℕ) :
    IdentDistrib (fun ω => ξ ((j : ℤ) + 1) ω) (fun ω => ξ (((0 : ℕ) : ℤ) + 1) ω) P P := by
  have e : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
  rw [e]
  exact hidPos _ (by omega)

/-- Independence of the negative half `ζ⁻ j = -ξ (-(j + 1))`. -/
theorem negHalf_iIndepFun (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (hind : iIndepFun ξ P) :
    iIndepFun (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω) P :=
  (hind.precomp (g := fun j : ℕ => -((j : ℤ) + 1)) (fun a b h => by simpa using h)).comp
    (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)

/-- Identical distribution of the negative half. -/
theorem negHalf_identDistrib (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P) (j : ℕ) :
    IdentDistrib (fun ω => -ξ (-((j : ℤ) + 1)) ω) (fun ω => -ξ (-(((0 : ℕ) : ℤ) + 1)) ω) P P :=
  ((hidNeg (-((j : ℤ) + 1)) (by omega)).comp measurable_neg).trans
    ((hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).comp measurable_neg).symm

/-- Integrability of the negative half. -/
theorem negHalf_integrable (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintNeg : Integrable (ξ 0) P) :
    Integrable (fun ω => -ξ (-(((0 : ℕ) : ℤ) + 1)) ω) P :=
  (((hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).integrable_iff.mpr hintNeg)).neg

/-- The negative half has mean zero. -/
theorem negHalf_mean (P : Measure Ω)
    (ξ : ℤ → Ω → ℝ) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0) :
    ∫ ω, -ξ (-(((0 : ℕ) : ℤ) + 1)) ω ∂P = 0 := by
  rw [integral_neg, (hidNeg (-(((0 : ℕ) : ℤ) + 1)) (by omega)).integral_eq, hmeanNeg, neg_zero]

/-- The two-sided walk is measurable at each site. -/
theorem measurable_twoSidedWalk (ξ : ℤ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (l : ℤ) :
    Measurable (twoSidedWalk ξ l) := by
  unfold twoSidedWalk
  split_ifs
  · exact Finset.measurable_sum _ fun j _ => hm j
  · exact (Finset.measurable_sum _ fun j _ => hm j).neg

/-- **Whole-line stable FCLT** (design `review/plans/fclt-design.md`, §3.4, packet P6).  The
rescaled path `t ↦ (k+1)^{-1/α} S ⌊(k+1) t⌋` of the two-sided walk `S = twoSidedWalk ξ` of an
independent family `ξ`, identically distributed on `k ≥ 1` and on `k ≤ 0`, with regularly varying
two-sided tails (mean zero if `α > 1`), converges in distribution in the whole-line local J1
topology to the glue of two independent half-line limits with Lévy exponents
`levyExponent α CRp CRm` (right half `ξ_{j+1}`) and `levyExponent α CLm CLp` (left half
`-ξ_{-(j+1)}`). -/
theorem wholeLine_fclt_stable (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hidR : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidL : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    {α CRp CRm CLp CLm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hRup : (fun x : ℝ => P.real {ω | x < ξ 1 ω} - CRp * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hRlow : (fun x : ℝ => P.real {ω | x < -ξ 1 ω} - CRm * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hLup : (fun x : ℝ => P.real {ω | x < ξ 0 ω} - CLp * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hLlow : (fun x : ℝ => P.real {ω | x < -ξ 0 ω} - CLm * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hmeanR : 1 < α → Integrable (ξ 1) P ∧ ∫ ω, ξ 1 ω ∂P = 0)
    (hmeanL : 1 < α → Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P = 0) :
    ∃ μR μL : ProbabilityMeasure CadlagLocalZero,
      LevyPartitionLaw (levyExponent α CRp CRm) μR ∧
      LevyPartitionLaw (levyExponent α CLm CLp) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ω : Ω) => scalingPathR α (fun j => twoSidedWalk ξ j ω) k) atTop
        wholeLineGlueZero (fun _ => P)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  have e1 : ξ (((0 : ℕ) : ℤ) + 1) = ξ 1 := by simp
  have hidN := hidL (-(((0 : ℕ) : ℤ) + 1)) (by omega)
  obtain ⟨μR, hμR, h1⟩ := halfLine_fclt_stable P (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω)
    (fun j => hm _) (posHalf_iIndepFun P ξ hind) (posHalf_identDistrib P ξ hidR) hα0 hα2 hα1
    (Cp := CRp) (Cm := CRm) (by simpa [e1] using hRup) (by simpa [e1] using hRlow)
    (fun h => by simpa [e1] using hmeanR h)
  obtain ⟨μL, hμL, h2⟩ := halfLine_fclt_stable P (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω)
    (fun j => (hm _).neg) (negHalf_iIndepFun P ξ hind) (negHalf_identDistrib P ξ hidL) hα0 hα2
    hα1 (Cp := CLm) (Cm := CLp)
    (by
      refine (hLlow.congr_left fun x => ?_)
      have := (real_lt_eq_of_identDistrib (hidN.comp measurable_neg) x).symm
      simp only [Function.comp_apply] at this
      rw [this])
    (by
      refine (hLup.congr_left fun x => ?_)
      simp only [neg_neg]
      rw [(real_lt_eq_of_identDistrib hidN x).symm])
    (fun h => ⟨negHalf_integrable P ξ hidL (hmeanL h).1, negHalf_mean P ξ hidL (hmeanL h).2⟩)
  refine ⟨μR, μL, hμR, hμL, ?_⟩
  have hglue := tendstoInDistribution_glue P
    (halfPathZero α (fun (j : ℕ) ω => ξ ((j : ℤ) + 1) ω))
    (halfPathZero α (fun (j : ℕ) ω => -ξ (-((j : ℤ) + 1)) ω)) μR μL h1 h2
    (indepFun_halfPathZero_halves α P ξ hm hind)
  have hwalk : ∀ k, Measurable (fun ω => scalingPathR α (fun j => twoSidedWalk ξ j ω) k) :=
    fun k => (measurable_scalingPathR hα0 k).comp
      (measurable_pi_iff.mpr fun j => measurable_twoSidedWalk ξ hm j)
  have hδm : ∀ k : ℕ, Measurable (fun ω => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * |ξ 0 ω|) :=
    fun k => measurable_const.mul (continuous_abs.measurable.comp (hm 0))
  refine tendstoInDistribution_of_dist_le P _ _ _ _ hglue (fun k => (hwalk k).aemeasurable)
    (fun k ω => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * |ξ 0 ω|) (fun k ω => ?_)
    (fun k => (hδm k).aemeasurable) ?_
  · rw [dist_comm]
    exact dist_scalingPathR_glue_le α ξ ω k
  · have hK : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / α)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun (k : ℕ) ω => min 1 ((((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * |ξ 0 ω|))
      (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (fun k => (measurable_const.min (hδm k)).aestronglyMeasurable) (integrable_const 1)
      (fun k => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _)
      (ae_of_all _ fun ω => by
        have h0 := (hK.mul_const |ξ 0 ω|)
        rw [zero_mul] at h0
        have := (tendsto_const_nhds (x := (1 : ℝ))).min h0
        simpa using this)
    simpa using this

end

end

end BipolarUniversality.StableFCLT
