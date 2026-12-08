/- Ported from directed-distance-ust (author's project),
DirectedUST/Infrastructure/LimitTheory/HeavyTail/HalfLinePair.lean; changes: single-law version
(`halfLine_local_single`; the second sequence and `halfWindow_tendsto_pair` removed), exponent
`3/2 -> α`, `tailKappa c`/`psiKappa (tailKappa c)` -> `levyKappa α Cp Cm`/`levyExponent α Cp Cm`,
`halfLine_local_single_of_regularTails` and `halfLine_fclt_stable` are new (derived from
`charFun_expansion_of_regularTails` and `halfWindow_isTight_of_regularTails`, transfer to
`CadlagLocalZero` and the frozen `LevyPartitionLaw`), namespace
`DirectedUST.Infrastructure.HeavyTail -> BipolarUniversality.StableFCLT`. -/
module

public import BipolarUniversality.Infrastructure.StableFCLT.HalfPathPartition
public import BipolarUniversality.Infrastructure.StableFCLT.LocalContinuity
public import BipolarUniversality.Infrastructure.StableFCLT.LocalZero
public import BipolarUniversality.Infrastructure.StableFCLT.HalfPathWindow
public import BipolarUniversality.Infrastructure.StableFCLT.Tail.CharFun
public import BipolarUniversality.Infrastructure.StableFCLT.Tail.TightnessInput
public import BipolarUniversality.Frozen.Defs.LevyPartitionLaw

/-!
# Stable FCLT packet P4: the half-line FCLT in the local J1 topology

* `halfLine_local_single`, `halfLine_local_single_of_regularTails`: the half-line paths
  `halfPath α ζ k` of an i.i.d. sequence converge in distribution on `CadlagLocal` to a law `ν`
  that vanishes at `0`, has no fixed discontinuity, and has the partition characteristic function
  with exponent `levyExponent α Cp Cm`.
* `halfLine_fclt_stable`: the same on `CadlagLocalZero`, with the frozen predicate
  `BipolarUniversality.LevyPartitionLaw (levyExponent α Cp Cm)` (design
  `review/plans/fclt-design.md`, §3.4, packet P4).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- Increments of the limit: the `n = 1` instance of the partition formula. -/
theorem increments_of_partition (ψ : ℝ → ℂ) (ν : Measure CadlagLocal)
    (hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
          u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ)) ∂ν =
        ∏ j : Fin n, Complex.exp (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * ψ (u j))))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((u * (x.1 ⟨b, ha.trans hab⟩ - x.1 ⟨a, ha⟩) : ℝ) : ℂ)) ∂ν =
      Complex.exp (-(((b - a : ℝ) : ℂ) * ψ u)) := by
  have := hpart 1 ![a, b] (by simpa using ha) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) ![u]
  simpa [evalLocal_of_nonneg ha, evalLocal_of_nonneg (ha.trans hab)] using this

section Single

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **F5, single-law form** (`hexp`/tightness form).  An i.i.d. sequence whose characteristic
function has the expansion `hexp` and whose windows are tight has half-line paths converging to a
law `ν` on `CadlagLocal`; `ν` vanishes at `0`, has no fixed discontinuity, and has the partition
characteristic function `∏ j, exp (-(t (j+1) - t j) ψ(u j))`, `ψ = levyExponent α Cp Cm`, at all
monotone times `t`. -/
theorem halfLine_local_single (P : Measure Ω) [IsProbabilityMeasure P]
    (α Cp Cm : ℝ) (hα0 : 0 < α) (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (hi : iIndepFun ζ P) (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) *
          ((|t| ^ α : ℝ) : ℂ))) =o[𝓝 0] fun t : ℝ => |t| ^ α)
    (htight : ∀ {T : ℝ} (hT : 0 < T),
      IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ α n hT))) :
    ∃ ν : ProbabilityMeasure CadlagLocal,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath α ζ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal) ∧
      (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1 ∧
      (∀ t : Set.Ici (0 : ℝ), ∀ᵐ x ∂(ν : Measure CadlagLocal), ContinuousAt x.1 t) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
            u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
            ∂(ν : Measure CadlagLocal) =
          ∏ j : Fin n, Complex.exp
            (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * levyExponent α Cp Cm (u j))) := by
  have hT : ∀ N : ℕ, (N : ℝ) + 1 < (N : ℝ) + 2 := fun N => by linarith
  have hlim := fun N : ℕ => halfWindow_limit P α Cp Cm hα0 ζ hm hi hd hexp
    (T := (N : ℝ) + 2) (pos_of_cutoff_lt (hT N)) (htight _)
  choose νW hWl hWF hW0 hWc using hlim
  let L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N) :=
    fun N => (νW N).map (cutoffFactor N (hT N))
  have hW : ∀ N, TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => scaledPartialSumWindow ζ α n (pos_of_cutoff_lt (hT N)) ω) atTop
      (id : J1WindowD ((N : ℝ) + 2) (pos_of_cutoff_lt (hT N)) →
        J1WindowD ((N : ℝ) + 2) (pos_of_cutoff_lt (hT N)))
      (fun _ => P) (νW N : Measure (J1WindowD ((N : ℝ) + 2) (pos_of_cutoff_lt (hT N)))) :=
    fun N => tendstoInDistribution_halfWindow α P ζ hm _ (νW N) (hWl N)
  have hL : ∀ N, TendstoInDistribution
      (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath α ζ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P) (L N : Measure _) :=
    fun N => tendstoInDistribution_cutoff_halfPath P α ζ hm N (hT N) (νW N) (hW N)
      (fun t ht => hWc N t ht)
  obtain ⟨ν, hν, hconv⟩ := halfLine_local_fclt P ζ hm L hL
  have hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
      ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
          u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
          ∂(ν : Measure CadlagLocal) =
        ∏ j : Fin n, Complex.exp
          (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * levyExponent α Cp Cm (u j))) := by
    intro n t h0 ht u
    obtain ⟨N, hN⟩ := exists_nat_ge (t (Fin.last n))
    exact partition_of_window (hT N) (levyExponent α Cp Cm) (levyExponent_zero hα0.ne' Cp Cm)
      ν (νW N) (hν N)
      (fun m t ht0 ht u => (hWF N).integral_partition (hW0 N) m t ht0 ht u) n t h0 ht hN u
  refine ⟨ν, hconv, ?_, ?_, hpart⟩
  · -- vanishing at `0`
    have hs0 : ∀ i : Fin 1, 0 ≤ (fun _ => (0 : ℝ)) i := fun _ => le_rfl
    have hsN : ∀ i : Fin 1, (fun _ => (0 : ℝ)) i ≤ ((0 : ℕ) : ℝ) := fun _ => by simp
    have hmap := map_eval_eq_of_marginal (hT 0) ν (νW 0) (hν 0) _ hs0 hsN
    have hA : MeasurableSet {v : Fin 1 → ℝ | v 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hV : Measurable (fun x : CadlagLocal => fun i : Fin 1 => x.1 ⟨(0 : ℝ), le_rfl⟩) :=
      measurable_pi_iff.mpr fun i => measurable_cadlagLocal_eval _
    have hW' : Measurable (fun ξ : J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)) =>
        fun i : Fin 1 => ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩) :=
      measurable_pi_iff.mpr fun i => measurable_j1WindowD_eval _ _
    have hset : MeasurableSet {ξ : J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)) |
        ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩ = 0} :=
      measurableSet_eq_fun (measurable_j1WindowD_eval _ _) measurable_const
    have h1 : (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} =
        (νW 0 : Measure (J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0))))
          {ξ | ξ.path.1 ⟨(0 : ℝ), le_rfl, by norm_num⟩ = 0} := by
      have e1 := Measure.map_apply hV hA (μ := (ν : Measure CadlagLocal))
      have e2 := Measure.map_apply hW' hA
        (μ := (νW 0 : Measure (J1WindowD ((0 : ℕ) + 2) (pos_of_cutoff_lt (hT 0)))))
      rw [hmap] at e1
      exact e1.symm.trans e2
    rw [h1]
    exact (prob_compl_eq_zero_iff hset).mp (by
      have := hW0 0
      rw [ae_iff] at this
      exact this)
  · intro t
    exact ae_continuousAt_of_increments (ν : Measure CadlagLocal) (levyExponent α Cp Cm)
      (increments_of_partition _ ν hpart) t

/-- **F5, single-law form from the tail hypotheses**: `hexp` and the window tightness are derived
from `charFun_expansion_of_regularTails` and `halfWindow_isTight_of_regularTails`. -/
theorem halfLine_local_single_of_regularTails (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (hi : iIndepFun ζ P) (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < ζ 0 ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -ζ 0 ω} - Cm * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable (ζ 0) P ∧ ∫ ω, ζ 0 ω ∂P = 0) :
    ∃ ν : ProbabilityMeasure CadlagLocal,
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath α ζ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal) ∧
      (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1 ∧
      (∀ t : Set.Ici (0 : ℝ), ∀ᵐ x ∂(ν : Measure CadlagLocal), ContinuousAt x.1 t) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
        ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
            u j * (evalLocal (t j.succ) x - evalLocal (t j.castSucc) x) : ℝ) : ℂ))
            ∂(ν : Measure CadlagLocal) =
          ∏ j : Fin n, Complex.exp
            (-((((t j.succ - t j.castSucc : ℝ)) : ℂ) * levyExponent α Cp Cm (u j))) :=
  halfLine_local_single P α Cp Cm hα0 ζ hm hi hd
    (charFun_expansion_of_regularTails P (ζ 0) (hm 0) hα0 hα2 hα1 hup hlow hmean)
    (fun hT => halfWindow_isTight_of_regularTails P ζ hm hi hd hα0 hα2 hα1 hup hlow hmean hT)

/-- **Half-line stable FCLT** (design `review/plans/fclt-design.md`, §3.4, packet P4).  The
half-line rescaled partial-sum paths of an i.i.d. sequence with regularly varying two-sided tails
converge in distribution in the local J1 topology on `CadlagLocalZero` to a law with the Lévy
partition characteristic function with exponent `levyExponent α Cp Cm`. -/
theorem halfLine_fclt_stable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (hi : iIndepFun ζ P) (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < ζ 0 ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -ζ 0 ω} - Cm * x ^ (-α)) =o[atTop]
      fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable (ζ 0) P ∧ ∫ ω, ζ 0 ω ∂P = 0) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      LevyPartitionLaw (levyExponent α Cp Cm) μ ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPathZero α ζ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (μ : Measure CadlagLocalZero) := by
  obtain ⟨ν, hconv, h0, -, hpart⟩ :=
    halfLine_local_single_of_regularTails P ζ hm hi hd hα0 hα2 hα1 hup hlow hmean
  obtain ⟨μ, hmap, hμ⟩ := tendstoInDistribution_zero_of_local P (halfPathZero α ζ) ν h0 hconv
  refine ⟨μ, ?_, hμ⟩
  intro k t ht0 htm u
  have hmeas : Measurable (Subtype.val : CadlagLocalZero → CadlagLocal) := measurable_subtype_coe
  have hG : Measurable (fun x : CadlagLocal => Complex.exp (Complex.I * ((∑ j : Fin k,
      u j * (evalLocal ((t j.succ : Set.Ici (0 : ℝ)) : ℝ) x -
        evalLocal ((t j.castSucc : Set.Ici (0 : ℝ)) : ℝ) x) : ℝ) : ℂ))) := by
    refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    exact (measurable_evalLocal _).sub (measurable_evalLocal _)
  have key := hpart k (fun j => ((t j : Set.Ici (0 : ℝ)) : ℝ)) (by rw [ht0])
    (fun i j hij => htm hij) u
  rw [← key, ← hmap, integral_map hmeas.aemeasurable hG.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [mul_comm Complex.I]
  refine congrArg (fun z : ℂ => Complex.exp (z * Complex.I)) (congrArg Complex.ofReal ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalLocal_of_nonneg (t j.succ).2, evalLocal_of_nonneg (t j.castSucc).2]

end Single

end

end

end BipolarUniversality.StableFCLT
