/- Ported from directed-distance-ust (author's project),
DirectedUST/Infrastructure/LimitTheory/HeavyTail/WindowTight.lean; changes: exponent `3/2 -> α`
(`α` is an explicit argument), `tailKappa c`/`psiKappa (tailKappa c)` -> `levyKappa α Cp Cm`/
`levyExponent α Cp Cm`, hypothesis `0 < α` added where DLQG1 needs it, `halfWindow_tight`
dropped (its generic replacement is `halfWindow_isTight_of_regularTails`), namespace
`DirectedUST.Infrastructure.HeavyTail -> BipolarUniversality.StableFCLT`. -/
module

public import BipolarUniversality.Infrastructure.StableFCLT.HalfLineRealization
public import DirectedDistances.Probability.SkewedStableProcessFdd
public import DirectedDistances.Probability.SkorokhodJ1WindowConvergence
public import DirectedDistances.Probability.SkorokhodJ1WindowContinuityTimes
public import DirectedDistances.Probability.SkorokhodJ1WindowCylinder
public import DirectedDistances.Probability.SkorokhodJ1WindowBorel

/-!
# Stable FCLT packet P4: finite-dimensional convergence of the half-line windows

Generic-exponent limit-theory infrastructure for Theorem 1.6 (design `review/plans/fclt-design.md`,
§3.4, packet P4).  For i.i.d. `ζ j` whose characteristic function satisfies the expansion
`1 - κ_± |t|^α + o(|t|^α)` at `0` (`hexp`, supplied by `charFun_expansion_of_regularTails`), the
half-line scaled windows `scaledPartialSumWindow ζ α n hT` on `[0, T]`:

* `halfWindowLaw`: their laws as probability measures on the window carrier (tightness is
  `halfWindow_isTight_of_regularTails`);
* `halfWindow_fdd`: for monotone times `t 0 = 0 ≤ t 1 ≤ ⋯` the window laws evaluated at
  `t 1, …, t m` converge to the cumulative sum of a vector with characteristic function
  `θ ↦ ∏ i, exp (-(t (i+1) - t i) ψ(θ i))`, `ψ = levyExponent α Cp Cm`;
* `halfWindow_tendsto_eval`: the same convergence at an arbitrary finite tuple of times.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the half-line scaled window, as a probability measure on the window carrier. -/
def halfWindowLaw (α : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ProbabilityMeasure (J1WindowD T hT) :=
  ⟨P.map (scaledPartialSumWindow ζ α n hT),
    inferInstance⟩

theorem halfWindowLaw_coe (α : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (halfWindowLaw α P ζ n hT : Measure (J1WindowD T hT)) =
      P.map (scaledPartialSumWindow ζ α n hT) := rfl

theorem halfWindowLaw_map_eval (α : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (ζ j)) (n : ℕ) {T : ℝ} (hT : 0 < T) {ι : Type*}
    (t : ι → J1Window T) :
    ((halfWindowLaw α P ζ n hT).map (windowEvalVec t) : Measure (ι → ℝ)) =
      P.map (fun ω i => ((n + 1 : ℕ) : ℝ) ^ (-(1 / α)) *
        partialSumZ ζ ω ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋) := by
  rw [ProbabilityMeasure.toMeasure_map _,
    halfWindowLaw_coe, Measure.map_map (measurable_windowEvalVec t)
      (measurable_scaledPartialSumWindow ζ hm α n hT)]
  rfl

/-- B1b: finite-dimensional convergence of the half-line scaled windows.  For monotone times
`t 0 = 0 ≤ t 1 ≤ ⋯` in the window, the vector `(x(t 1), …, x(t m))` of the window laws converges
to the cumulative sum of a vector with characteristic function
`θ ↦ ∏ i, exp (-(t (i+1) - t i) ψ_κ (θ i))`, `κ = levyKappa α Cp Cm`. -/
theorem halfWindow_fdd (P : Measure Ω) [IsProbabilityMeasure P]
    (α Cp Cm : ℝ) (hα0 : 0 < α) (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) * ((|t| ^ α : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ α)
    {T : ℝ} (hT : 0 < T) {m : ℕ} {t : ℕ → J1Window T} (ht0 : (t 0 : ℝ) = 0) (ht : Monotone t) :
    ∃ L : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      (∀ θ : EuclideanSpace ℝ (Fin m), charFun (L : Measure (EuclideanSpace ℝ (Fin m))) θ =
        ∏ i : Fin m, Complex.exp
          (-((((t (i.val + 1) : ℝ) - (t i.val : ℝ) : ℝ) : ℂ) * levyExponent α Cp Cm (θ i)))) ∧
      Tendsto (fun n : ℕ => (halfWindowLaw α P ζ n hT).map
          (windowEvalVec (fun i : Fin m => t (i.val + 1)))) atTop
        (𝓝 ((L.map (cumulativeSum (k := m))).map WithLp.ofLp)) := by
  obtain ⟨L, hchar, hlim⟩ := tendsto_skewStable_processVector_law (P := P) hi hd hm
    (κp := levyKappa α Cp Cm) (κm := star (levyKappa α Cp Cm)) (ν := α) hα0 hexp (k := m)
    (t := fun j => (t j : ℝ)) (by rw [ht0]) (fun i j hij => ht hij)
  refine ⟨L, fun θ => by simpa [levyExponent] using hchar θ, ?_⟩
  have hv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  have hn := hv.comp (tendsto_add_atTop_nat 1)
  have hproc : ∀ (n : ℕ) (ω : Ω) (i : Fin m),
      (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := α) ζ n ω).ofLp i =
        (n : ℝ) ^ (-1 / α) * ∑ j ∈ Finset.range ⌊(n : ℝ) * (t (i.val + 1) : ℝ)⌋₊,
          ζ j ω := by
    intro n ω i
    rw [show (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := α) ζ n ω).ofLp i
      = skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := α) ζ n ω i from rfl,
      skewStableProcessVector_apply ζ n ω i (fun i j hij => ht hij), ht0]
    simp
  have hmeas : ∀ n : ℕ, Measurable
      (skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := α) ζ n) := by
    intro n
    have : skewStableProcessVector (k := m) (t := fun j => (t j : ℝ)) (ν := α) ζ n =
        fun ω => WithLp.toLp 2 (fun i : Fin m => (n : ℝ) ^ (-1 / α) *
          ∑ j ∈ Finset.range ⌊(n : ℝ) * (t (i.val + 1) : ℝ)⌋₊, ζ j ω) := by
      funext ω
      ext i
      exact hproc n ω i
    rw [this]
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (Finset.measurable_fun_sum _ (fun j _ ↦ hm j)).const_mul _)
  have key : ∀ n : ℕ, (halfWindowLaw α P ζ n hT).map
      (windowEvalVec (fun i : Fin m => t (i.val + 1))) =
      ProbabilityMeasure.map (⟨P.map (skewStableProcessVector (k := m)
        (t := fun j => (t j : ℝ)) (ν := α) ζ (n + 1)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) WithLp.ofLp := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [halfWindowLaw_map_eval α P ζ hm n hT]
    erw [ProbabilityMeasure.toMeasure_map]
    change _ = Measure.map _ (P.map _)
    rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable (hmeas _)]
    congr 1
    funext ω i
    rw [Function.comp_apply, hproc]
    rw [neg_div]
    congr 1
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * (t (i.val + 1) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (t (i.val + 1)).property.1
    rw [← Int.natCast_floor_eq_floor hnn]
    unfold partialSumZ
    split_ifs with h
    · simp
    · have : ⌊((n + 1 : ℕ) : ℝ) * (t (i.val + 1) : ℝ)⌋₊ = 0 := by omega
      rw [this]; simp
  simp only [Function.comp_def] at hn
  exact hn.congr (fun n => (key n).symm)

/-- Any finite tuple of window times is read off a monotone sequence starting at `0`. -/
theorem exists_monotone_enum {T : ℝ} (hT : 0 < T) {ι : Type*} [Finite ι] (t : ι → J1Window T) :
    ∃ (m : ℕ) (q : ℕ → J1Window T) (r : ι → Fin m), (q 0 : ℝ) = 0 ∧ Monotone q ∧
      ∀ i, q ((r i).val + 1) = t i := by
  classical
  have := Fintype.ofFinite ι
  let z : J1Window T := ⟨0, le_rfl, hT.le⟩
  let s : Finset (J1Window T) := insert z (Finset.univ.image t)
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let q : ℕ → J1Window T := fun j => if j = 0 then z else
    (e ⟨min (j - 1) (s.card - 1), by omega⟩).val
  have hq0 : (q 0 : ℝ) = 0 := by simp only [q, ↓reduceIte, z]
  have hqmono : Monotone q := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      change (q 0 : ℝ) ≤ (q j : ℝ)
      rw [hq0]
      exact (q j).property.1
    · have hj : j ≠ 0 := by omega
      simp only [q, hi, hj, ite_false]
      exact e.monotone (show (⟨min (i - 1) (s.card - 1), by omega⟩ : Fin s.card) ≤
        ⟨min (j - 1) (s.card - 1), by omega⟩ from by
          change min (i - 1) (s.card - 1) ≤ min (j - 1) (s.card - 1)
          omega)
  have hq (j : Fin s.card) : q (j.val + 1) = (e j).val := by
    have hj : j.val + 1 ≠ 0 := by omega
    simp only [q, hj, ite_false]
    congr 2
    apply Fin.ext
    have := j.isLt
    simp only [Nat.add_sub_cancel]
    omega
  let r : ι → Fin s.card := fun i => e.symm ⟨t i,
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨s.card, q, r, hq0, hqmono, fun i => ?_⟩
  rw [hq]
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- Finite-dimensional convergence of the window laws at an arbitrary finite tuple of times
(not necessarily ordered). -/
theorem halfWindow_tendsto_eval (P : Measure Ω) [IsProbabilityMeasure P]
    (α Cp Cm : ℝ) (hα0 : 0 < α) (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) * ((|t| ^ α : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ α)
    {T : ℝ} (hT : 0 < T) {ι : Type*} [Finite ι] (t : ι → J1Window T) :
    ∃ L : ProbabilityMeasure (ι → ℝ),
      Tendsto (fun n : ℕ => (halfWindowLaw α P ζ n hT).map (windowEvalVec t)) atTop (𝓝 L) := by
  obtain ⟨m, q, r, hq0, hqmono, hr⟩ := exists_monotone_enum hT t
  obtain ⟨L, -, hL⟩ := halfWindow_fdd P α Cp Cm hα0 ζ hm hi hd hexp hT (m := m) hq0 hqmono
  let p : (Fin m → ℝ) → ι → ℝ := fun v i => v (r i)
  have hp : Continuous p := continuous_pi fun i => continuous_apply (r i)
  refine ⟨((L.map (cumulativeSum (k := m))).map WithLp.ofLp).map p, ?_⟩
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL hp
  have heq (n : ℕ) :
      ((halfWindowLaw α P ζ n hT).map (windowEvalVec (fun i : Fin m => q (i.val + 1)))).map p =
      (halfWindowLaw α P ζ n hT).map (windowEvalVec t) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hp.measurable (measurable_windowEvalVec _)]
    congr 1
    funext x i
    change x.path.1 (q ((r i).val + 1)) = x.path.1 (t i)
    rw [hr]
  simpa only [heq] using hh

end
end
end BipolarUniversality.StableFCLT
