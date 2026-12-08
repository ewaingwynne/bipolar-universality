/- Vendored in part from directed-distance-ust (author's project),
DirectedUST/Infrastructure/LimitTheory/HeavyTail/Basic.lean (`isCadlag_restrict_Ici`, `halfPath`,
`halfPathZero`, `scalingPathR`, `twoSidedWalk_telescope`) and Decomposition.lean (the local J1
distance estimates, `continuous_scalingPathR`, `measurable_scalingPathR`) and HalfPathWindow.lean
(`localWindow_halfPath`, `finiteCutoffWindows_halfPath`, `measurable_halfPath`); changes: exponent
`3/2 -> α`, `2/3 -> 1/α` (the paths carry the exponent `α` as first argument);
`DirectedUST.evalAt` and `scalingPath` replaced by a local `evalAt` and `scalingPathR α`;
`tailKappa`, `psiKappa`, `StablePartitionChar` removed (replaced by the new `levyJ`, `levyKappa`,
`levyExponent`); namespace `DirectedUST.Infrastructure.HeavyTail -> BipolarUniversality.StableFCLT`. -/
module

public import BipolarUniversality.Infrastructure.StableFCLT.Cutoff
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.TwoSidedFluctuation
public import DirectedDistances.Probability.ScaledPartialSumWindow
public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedDistances.Probability.SkorokhodJ1WindowBorel

import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import Mathlib.Tactic.Positivity

/-!
# Stable FCLT infrastructure: basic definitions

Generic-exponent limit-theory infrastructure for Theorem 1.6 (design `review/plans/fclt-design.md`,
§3.1-§3.4, packet P1).  Contents:

* `evalAt`: the value at time `t` of a path in the zero-at-zero local carrier;
* `scalingPathR α x k`: the whole-line rescaled floor path `t ↦ (k+1)^{-1/α} x ⌊(k+1) t⌋` as an
  element of `WholeLineCadlag`; it is continuous (hence measurable) in `x : ℤ → ℝ`;
* `halfPath α ζ k`, `halfPathZero α ζ k`: the half-line rescaled partial-sum paths
  `t ↦ (k+1)^{-1/α} ∑_{j < ⌊(k+1) t⌋} ζ j` in the local J1 carriers, and `measurable_halfPath`;
* `levyJ`, `levyKappa`, `levyExponent`: the Lévy-form constants of a stable law with two-sided
  power tails `Cp x^{-α}`, `Cm x^{-α}` (`α ∈ (0,2)`, `α ≠ 1`);
* `twoSidedWalk_telescope`: the two-sided walk of the increments of `x` is `x` when `x 0 = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- The value at time `t` of a path in the zero-at-zero local carrier (`t < 0` is read as `0`, so
that this is a total function; only `t ≥ 0` is observed). -/
def evalAt (t : ℝ) (x : CadlagLocalZero) : ℝ :=
  x.1.1 ⟨max t 0, le_max_right _ _⟩

/-- The real-valued rescaled floor path `t ↦ (k+1)^{-1/α} x ⌊(k+1) t⌋` as a càdlàg path on `ℝ`. -/
def scalingPathR (α : ℝ) (x : ℤ → ℝ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * x ⌊((k + 1 : ℕ) : ℝ) * t⌋,
    floorStep_isCadlag x _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

/-- Restricting a càdlàg function on `ℝ` to the nonnegative half-line gives a càdlàg function. -/
theorem isCadlag_restrict_Ici {f : ℝ → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Set.Ici (0 : ℝ) => f (t : ℝ)) := by
  constructor
  · intro a
    have hi : Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ)) (𝓝[Set.Ioi a] a)
        (𝓝[Set.Ioi (a : ℝ)] (a : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      apply eventually_nhdsWithin_of_forall
      intro u hu
      exact Set.mem_Ioi.mpr hu
    exact (hf.isRightContinuous (a : ℝ)).tendsto.comp hi
  · intro a
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (a : ℝ)
    have hi : Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ)) (𝓝[Set.Iio a] a)
        (𝓝[Set.Iio (a : ℝ)] (a : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      apply eventually_nhdsWithin_of_forall
      intro u hu
      exact Set.mem_Iio.mpr hu
    exact ⟨l, hl.comp hi⟩

/-- The half-line rescaled partial-sum path `t ↦ (k+1)^{-1/α} ∑_{j < ⌊(k+1) t⌋} ζ j` in the local
J1 carrier of càdlàg paths on `[0, ∞)`. -/
def halfPath (α : ℝ) {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocal :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * (t : ℝ)⌋,
    isCadlag_restrict_Ici
      (f := fun t : ℝ => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * t⌋)
      (floorStep_isCadlag (partialSumZ ζ ω) _ ((k + 1 : ℕ) : ℝ) (by positivity))⟩

/-- `halfPath α ζ k ω` vanishes at time `0`. -/
theorem halfPath_zero (α : ℝ) {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (halfPath α ζ k ω).1 ⟨0, le_rfl⟩ = 0 := by
  simp [halfPath, partialSumZ]

/-- The same half-line path as an element of the zero-at-zero carrier. -/
def halfPathZero (α : ℝ) {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocalZero :=
  ⟨halfPath α ζ k ω, halfPath_zero α ζ k ω⟩

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The window of `halfPath α ζ k ω` on `[0, T]` is the DLQG1 scaled partial-sum window. -/
theorem localWindow_halfPath (α : ℝ) (ζ : ℕ → Ω → ℝ) (k : ℕ) {T : ℝ} (hT : 0 < T) (ω : Ω) :
    localWindow T hT (halfPath α ζ k ω) = scaledPartialSumWindow ζ α k hT ω := by
  apply congrArg J1WindowD.mk
  apply Subtype.ext
  funext t
  exact (scaledPartialSumWindow_apply ζ α k hT ω t).symm

omit [MeasurableSpace Ω] in
/-- The cutoff tuple of a half-line path is the cutoff factor of its window path. -/
theorem finiteCutoffWindows_halfPath (α : ℝ) (ζ : ℕ → Ω → ℝ) (k N : ℕ) {T : ℝ}
    (hT : (N : ℝ) + 1 < T) (ω : Ω) :
    finiteCutoffWindows N (halfPath α ζ k ω) =
      cutoffFactor N hT (scaledPartialSumWindow ζ α k (pos_of_cutoff_lt hT) ω) := by
  rw [← localWindow_halfPath α ζ k (pos_of_cutoff_lt hT) ω, cutoffFactor_localWindow]

theorem nat_add_two_gt (N : ℕ) : (N : ℝ) + 1 < ((N : ℝ) + 2) := by linarith

/-- `halfPath α ζ k` is Borel measurable into the local carrier. -/
theorem measurable_halfPath (α : ℝ) (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (k : ℕ) :
    Measurable (halfPath α ζ k) := by
  apply measurable_of_measurable_finiteCutoffWindows
  intro N
  have hT := nat_add_two_gt N
  have : (fun ω => finiteCutoffWindows N (halfPath α ζ k ω)) =
      cutoffFactor N hT ∘ (fun ω => scaledPartialSumWindow ζ α k (pos_of_cutoff_lt hT) ω) :=
    funext fun ω => finiteCutoffWindows_halfPath α ζ k N hT ω
  rw [this]
  exact (measurable_cutoffFactor N hT).comp
    (measurable_scaledPartialSumWindow ζ hm α k (pos_of_cutoff_lt hT))

end Measurability

/-! ### Distance estimates and measurability of the whole-line scaling path -/

/-- The whole-line local J1 distance is bounded by the uniform distance. -/
theorem dist_wholeLine_le_of_forall {f g : WholeLineCadlag} {δ : ℝ}
    (h : ∀ t, |f.1 t - g.1 t| ≤ δ) : dist f g ≤ δ := by
  change wholeLineLocalJ1Distance f g ≤ δ
  unfold wholeLineLocalJ1Distance
  have hterm : ∀ m : ℕ, wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) * δ := by
    intro m
    unfold wholeLineLocalJ1Term
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
    unfold wholeLineJ1WindowDistance
    refine (j1WindowDist_le_sup_dist _ _ _).trans ?_
    have : Nonempty (J1Window (2 * ((m : ℝ) + 1))) := ⟨⟨0, le_rfl, by positivity⟩⟩
    refine ciSup_le fun u => ?_
    show |wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * f.1 ((u : ℝ) - ((m : ℝ) + 1)) -
      wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| ≤ δ
    rw [← mul_sub, abs_mul]
    have h0 : 0 ≤ wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) := by
      unfold wholeLineJ1Cutoff; exact le_max_left _ _
    have h1 : wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) ≤ 1 := by
      unfold wholeLineJ1Cutoff
      exact max_le (by norm_num) ((min_le_left _ _))
    rw [abs_of_nonneg h0]
    calc _ ≤ 1 * δ := mul_le_mul h1 (h _) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  have hnn : ∀ m : ℕ, 0 ≤ wholeLineLocalJ1Term m f g := fun m => by
    unfold wholeLineLocalJ1Term
    refine mul_nonneg (by positivity) (le_min (by norm_num) ?_)
    exact j1WindowDist_nonneg _ _ _
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
  calc ∑' m, wholeLineLocalJ1Term m f g ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * δ := by
        refine Summable.tsum_le_tsum hterm ?_ ?_
        · exact Summable.of_nonneg_of_le hnn hterm (hgeo.mul_right δ)
        · exact hgeo.mul_right δ
    _ = δ := by
        rw [tsum_mul_right, hsum, one_mul]


/-- Partial sums of the geometric weights. -/
theorem sum_range_half_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The `m`th local J1 term is at most `(1/2)^{m+1} δ` when the paths are `δ`-close on `|t| ≤ m + 1`. -/
theorem wholeLineLocalJ1Term_le {f g : WholeLineCadlag} {δ : ℝ} (m : ℕ)
    (h : ∀ t : ℝ, |t| < (m : ℝ) + 1 → |f.1 t - g.1 t| ≤ δ) (hδ : 0 ≤ δ) :
    wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) * δ := by
  unfold wholeLineLocalJ1Term
  refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
  unfold wholeLineJ1WindowDistance
  refine (j1WindowDist_le_sup_dist _ _ _).trans ?_
  have : Nonempty (J1Window (2 * ((m : ℝ) + 1))) := ⟨⟨0, le_rfl, by positivity⟩⟩
  refine ciSup_le fun u => ?_
  show |wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * f.1 ((u : ℝ) - ((m : ℝ) + 1)) -
    wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| ≤ δ
  rw [← mul_sub, abs_mul]
  have h0 : 0 ≤ wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) := by
    unfold wholeLineJ1Cutoff; exact le_max_left _ _
  have h1 : wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) ≤ 1 := by
    unfold wholeLineJ1Cutoff
    exact max_le (by norm_num) ((min_le_left _ _))
  rw [abs_of_nonneg h0]
  by_cases hu : |(u : ℝ) - ((m : ℝ) + 1)| < (m : ℝ) + 1
  · calc _ ≤ 1 * δ := mul_le_mul h1 (h _ hu) (abs_nonneg _) (by norm_num)
      _ = δ := one_mul δ
  · rw [wholeLineJ1Cutoff_eq_zero (not_lt.mp hu)]; simpa using hδ

/-- The `m`th local J1 term is at most `(1/2)^{m+1}`. -/
theorem wholeLineLocalJ1Term_le_geom (f g : WholeLineCadlag) (m : ℕ) :
    wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  unfold wholeLineLocalJ1Term
  calc _ ≤ (1 / 2 : ℝ) ^ (m + 1) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := mul_one _

/-- The `m`th local J1 term is nonnegative. -/
theorem wholeLineLocalJ1Term_nonneg (f g : WholeLineCadlag) (m : ℕ) :
    0 ≤ wholeLineLocalJ1Term m f g := by
  unfold wholeLineLocalJ1Term
  refine mul_nonneg (by positivity) (le_min (by norm_num) ?_)
  exact j1WindowDist_nonneg _ _ _

/-- Local J1 distance bound from closeness on a finite window `|t| < N + 1`. -/
theorem dist_wholeLine_le_of_window {f g : WholeLineCadlag} {δ : ℝ} (N : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |t| < (N : ℝ) + 1 → |f.1 t - g.1 t| ≤ δ) :
    dist f g ≤ δ + (1 / 2 : ℝ) ^ (N + 1) := by
  change wholeLineLocalJ1Distance f g ≤ _
  unfold wholeLineLocalJ1Distance
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : Summable (fun m => wholeLineLocalJ1Term m f g) :=
    Summable.of_nonneg_of_le (wholeLineLocalJ1Term_nonneg f g) (wholeLineLocalJ1Term_le_geom f g) hgeo
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  have h1 : ∑ i ∈ Finset.range (N + 1), wholeLineLocalJ1Term i f g ≤ δ := by
    calc _ ≤ ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1) * δ := by
          refine Finset.sum_le_sum fun i hi => wholeLineLocalJ1Term_le i ?_ hδ
          intro t ht
          refine h t (ht.trans_le ?_)
          have : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact_mod_cast Nat.add_le_add_right this 1
      _ = (∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1)) * δ := by rw [Finset.sum_mul]
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          rw [sum_range_half_pow]; have : (0 : ℝ) ≤ (1 / 2) ^ (N + 1) := by positivity
          linarith
      _ = δ := one_mul δ
  have h2 : ∑' i, wholeLineLocalJ1Term (i + (N + 1)) f g ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    calc _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
          refine Summable.tsum_le_tsum (fun i => ?_) ?_ ?_
          · refine (wholeLineLocalJ1Term_le_geom f g _).trans (le_of_eq ?_)
            ring
          · exact (summable_nat_add_iff (N + 1)).mpr hsum
          · exact hgeo.mul_left _
      _ = (1 / 2 : ℝ) ^ (N + 1) := by
          rw [tsum_mul_left]
          have : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
          rw [this, mul_one]
  linarith

/-- The map `x ↦ scalingPathR α x k` is continuous for the product topology on `ℤ → ℝ`. -/
theorem continuous_scalingPathR {α : ℝ} (hα : 0 < α) (k : ℕ) : Continuous (fun x : ℤ → ℝ => scalingPathR α x k) := by
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hKpos : 0 < K := by linarith
  have ha : K ^ (-(1 / α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK1 (neg_nonpos.mpr (by positivity))
  have ha0 : 0 ≤ K ^ (-(1 / α)) := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  set Jn : ℤ := ⌈K * ((N : ℝ) + 1)⌉ with hJ
  have hev : ∀ᶠ y : ℤ → ℝ in 𝓝 x0, ∀ j ∈ Finset.Icc (-Jn) Jn, |y j - x0 j| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro j _
    have := (continuous_apply j).tendsto x0
    have h2 := Metric.tendsto_nhds.mp this (ε / 4) (by positivity)
    filter_upwards [h2] with y hy
    simpa [Real.dist_eq] using hy
  filter_upwards [hev] with y hy
  have hbound : dist (scalingPathR α y k) (scalingPathR α x0 k) ≤ ε / 4 + (1 / 2 : ℝ) ^ (N + 1) := by
    refine dist_wholeLine_le_of_window N (by positivity) fun t ht => ?_
    have hmem : ⌊K * t⌋ ∈ Finset.Icc (-Jn) Jn := by
      have h1 : |K * t| < K * ((N : ℝ) + 1) := by
        rw [abs_mul, abs_of_pos hKpos]; exact mul_lt_mul_of_pos_left ht hKpos
      have h2 : K * ((N : ℝ) + 1) ≤ (Jn : ℝ) := Int.le_ceil _
      rw [Finset.mem_Icc]
      constructor
      · have := neg_lt_of_abs_lt h1
        refine Int.le_floor.mpr ?_
        push_cast
        linarith
      · have := (abs_lt.mp h1).2
        have : ⌊K * t⌋ < Jn := Int.floor_lt.mpr (by linarith)
        omega
    have := hy _ hmem
    show |K ^ (-(1 / α)) * y ⌊K * t⌋ - K ^ (-(1 / α)) * x0 ⌊K * t⌋| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
    calc _ ≤ 1 * |y ⌊K * t⌋ - x0 ⌊K * t⌋| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ ε / 4 := by rw [one_mul]; exact this.le
  have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  linarith

/-- The real-valued rescaled floor path is a measurable function of the sequence `x : ℤ → ℝ`
(product σ-algebra) into the whole-line local J1 space. -/
theorem measurable_scalingPathR {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Measurable (fun x : ℤ → ℝ => scalingPathR α x k) :=
  (continuous_scalingPathR hα k).measurable


/-! ### The Lévy-form constants -/

/-- `J(α) = ∫₀^∞ (e^{iy} - 1 - i y 1_{α>1}) y^{-α-1} dy`. -/
def levyJ (α : ℝ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    (Complex.exp (Complex.I * (y : ℂ)) - 1 - (if 1 < α then Complex.I * (y : ℂ) else 0)) *
      ((y ^ (-α - 1) : ℝ) : ℂ)

/-- `κ(α, Cp, Cm) = -α (Cp J + Cm conj J)`: the exponent at `u > 0` of the Lévy measure
`α Cp x^{-α-1} dx` on `(0,∞)` and `α Cm |x|^{-α-1} dx` on `(-∞,0)`. -/
def levyKappa (α Cp Cm : ℝ) : ℂ := -(α : ℂ) * ((Cp : ℂ) * levyJ α + (Cm : ℂ) * star (levyJ α))

/-- The Lévy exponent `ψ(u) = κ |u|^α` for `u ≥ 0` and `conj κ |u|^α` for `u < 0`. -/
def levyExponent (α Cp Cm : ℝ) (u : ℝ) : ℂ :=
  (if 0 ≤ u then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) * ((|u| ^ α : ℝ) : ℂ)

/-- The Lévy exponent vanishes at `0`. -/
theorem levyExponent_zero {α : ℝ} (hα : α ≠ 0) (Cp Cm : ℝ) : levyExponent α Cp Cm 0 = 0 := by
  simp [levyExponent, Real.zero_rpow hα]

/-- Telescoping: the two-sided walk of the increments of `x` is `x` itself when `x 0 = 0`. -/
theorem twoSidedWalk_telescope {Ω : Type*} (x : ℤ → Ω → ℝ) (ω : Ω) (h0 : x 0 ω = 0) (l : ℤ) :
    twoSidedWalk (fun k ω' => x k ω' - x (k - 1) ω') l ω = x l ω := by
  unfold twoSidedWalk
  split_ifs with hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ) (Finset.Ioc 0 (n : ℤ)) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      rw [ih (by omega)]
      push_cast
      simp only [add_sub_cancel_right]
      ring
  · push Not at hl
    obtain ⟨n, hn⟩ : ∃ n : ℕ, l = -((n : ℤ) + 1) := ⟨(-l - 1).toNat, by omega⟩
    subst hn
    induction n with
    | zero =>
      have : Finset.Ioc (-(((0 : ℕ) : ℤ) + 1)) 0 = {0} := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; push_cast; omega
      rw [this]; simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (-(((n + 1 : ℕ) : ℤ) + 1)) 0 =
          insert (-(((n + 1 : ℕ) : ℤ) + 1) + 1) (Finset.Ioc (-((n : ℤ) + 1)) 0) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
      rw [hs, Finset.sum_insert (by simp)]
      have ih' := ih (by omega)
      push_cast at ih' ⊢
      have e1 : -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) := by ring
      have e2 : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 1 + 1) := by ring
      rw [e1, e2]
      linarith

end

end

end BipolarUniversality.StableFCLT
