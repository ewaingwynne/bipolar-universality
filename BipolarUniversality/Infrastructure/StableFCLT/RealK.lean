module

public import BipolarUniversality.Infrastructure.StableFCLT.Dilate
public import BipolarUniversality.Infrastructure.StableFCLT.WholeLine
public import BipolarUniversality.Frozen.Defs.busemannScalingPath

import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import Mathlib.Tactic.Positivity

/-!
# Whole-line stable FCLT along a real scale (packet P10)

New file (the UST project only treats integer scales).  The frozen scaling path
`busemannScalingPath` uses a real scale `k` and the path `t ↦ k^{-2/d} X ⌊k t⌋`.  With
`α = d / 2` this is `scalingPathReal α x k`, and for `K = k ≥ 1` and `N = ⌊K⌋` one has
`scalingPathReal α x K = (K/N)^{-1/α} (scalingPathR α x (N-1))(K/N · ·)`.  The dilation estimate of
`StableFCLT.Dilate` and tightness (portmanteau for the open sets `boundedOnWindow T R`) give that
`scalingPathReal` and `scalingPathR` along `N → ∞` are close in probability, hence
`wholeLine_fclt_stable_real`.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Topology
open DirectedDistances.Probability

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- The real-scale path `t ↦ (max K 1)^{-1/α} x ⌊max K 1 · t⌋` (for `K < 1` the junk path for
`max K 1`, as in the frozen `busemannScalingPath`). -/
def scalingPathReal (α : ℝ) (x : ℤ → ℝ) (K : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max K 1) ^ (-(1 / α)) * x ⌊max K 1 * t⌋,
    floorStep_isCadlag x _ (max K 1) (by positivity)⟩

/-- The frozen `busemannScalingPath` is `scalingPathReal` for `α = d / 2`. -/
theorem busemannScalingPath_eq_scalingPathReal (d : ℝ) (X : ℤ → ℤ) (k : ℝ) :
    BipolarUniversality.busemannScalingPath d X k = scalingPathReal (d / 2) (fun j => (X j : ℝ)) k := by
  apply Subtype.ext
  funext t
  simp only [BipolarUniversality.busemannScalingPath, scalingPathReal]
  rw [show 1 / (d / 2) = 2 / d by field_simp]

/-- The map `x ↦ scalingPathReal α x K` is continuous for the product topology on `ℤ → ℝ`. -/
theorem continuous_scalingPathReal {α : ℝ} (hα : 0 < α) (K₀ : ℝ) :
    Continuous (fun x : ℤ → ℝ => scalingPathReal α x K₀) := by
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  set K : ℝ := max K₀ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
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
  have hbound : dist (scalingPathReal α y K₀) (scalingPathReal α x0 K₀) ≤
      ε / 4 + (1 / 2 : ℝ) ^ (N + 1) := by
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
    change |K ^ (-(1 / α)) * y ⌊K * t⌋ - K ^ (-(1 / α)) * x0 ⌊K * t⌋| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
    calc _ ≤ 1 * |y ⌊K * t⌋ - x0 ⌊K * t⌋| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ ε / 4 := by rw [one_mul]; exact this.le
  have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  have : dist (scalingPathReal α y K₀) (scalingPathReal α x0 K₀) < ε := by linarith
  exact this

/-- Dilation identity: for `K ≥ 1` and `N = ⌊K⌋₊ ≥ 1`, the real-scale path at `K` is the dilation
by `a = K / N` of the integer-scale path with `N` steps per unit time. -/
theorem scalingPathReal_apply_eq_dilate (α : ℝ) (x : ℤ → ℝ) {K : ℝ} (hK : 1 ≤ K) (t : ℝ) :
    (scalingPathReal α x K).1 t =
      (K / (⌊K⌋₊ : ℝ)) ^ (-(1 / α)) *
        (scalingPathR α x (⌊K⌋₊ - 1)).1 ((K / (⌊K⌋₊ : ℝ)) * t) := by
  have hN : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK)
  have hNpos : (0 : ℝ) < (⌊K⌋₊ : ℝ) := by exact_mod_cast hN
  have hKpos : 0 < K := by linarith
  have hc : ((⌊K⌋₊ - 1 + 1 : ℕ) : ℝ) = (⌊K⌋₊ : ℝ) := by
    rw [Nat.sub_add_cancel hN]
  change (max K 1) ^ (-(1 / α)) * x ⌊max K 1 * t⌋ =
    (K / (⌊K⌋₊ : ℝ)) ^ (-(1 / α)) *
      ((((⌊K⌋₊ - 1 + 1 : ℕ) : ℝ)) ^ (-(1 / α)) *
        x ⌊(((⌊K⌋₊ - 1 + 1 : ℕ) : ℝ)) * ((K / (⌊K⌋₊ : ℝ)) * t)⌋)
  rw [hc, max_eq_left hK, ← mul_assoc, ← Real.mul_rpow (by positivity) hNpos.le,
    div_mul_cancel₀ _ hNpos.ne', show (⌊K⌋₊ : ℝ) * (K / (⌊K⌋₊ : ℝ) * t) = K * t by
      field_simp]

section Tightness

/-- Paths bounded by some `R' < R` on a window `[-T', T']` with `T' > T`. -/
def boundedOnWindow (T R : ℝ) : Set WholeLineCadlag :=
  {f | ∃ T' : ℝ, T < T' ∧ ∃ R' : ℝ, R' < R ∧ ∀ s : ℝ, |s| ≤ T' → |f.1 s| ≤ R'}

theorem isOpen_boundedOnWindow (T R : ℝ) : IsOpen (boundedOnWindow T R) := by
  rw [Metric.isOpen_iff]
  rintro f0 ⟨T', hT', R', hR', hf0⟩
  set η : ℝ := min ((T' - T) / 2) ((R - R') / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ (T' - T) / 2 := min_le_left _ _
  have hη2 : η ≤ (R - R') / 2 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_ge T'
  refine ⟨(1 / 2 : ℝ) ^ (m + 1) * min 1 η, by positivity, fun f hf => ?_⟩
  have hdist : dist f0 f < (1 / 2 : ℝ) ^ (m + 1) * min 1 η := by rw [dist_comm]; exact hf
  have hterm := (wholeLineLocalJ1Term_le_dist m f0 f).trans_lt hdist
  have hmin : min 1 (wholeLineJ1WindowDistance m f0 f) < min 1 η := by
    unfold wholeLineLocalJ1Term at hterm
    exact lt_of_mul_lt_mul_left hterm (by positivity)
  have hD : wholeLineJ1WindowDistance m f0 f < η := by
    by_contra hge
    push Not at hge
    have : min 1 η ≤ min 1 (wholeLineJ1WindowDistance m f0 f) := min_le_min le_rfl hge
    linarith
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timeChange_of_windowDistance_lt m f0 f hD
  refine ⟨T' - η, by linarith, R' + η, by linarith, fun t ht => ?_⟩
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmt : |t| ≤ (m : ℝ) := ht.trans (by linarith)
  have htr := abs_le.mp hmt
  let u : J1Window (2 * ((m : ℝ) + 1)) := ⟨t + ((m : ℝ) + 1), by linarith [htr.1],
    by linarith [htr.2]⟩
  have h1 := hφ1 u
  have h2 := hφ2 u
  have e1 : (u : ℝ) - ((m : ℝ) + 1) = t := by simp [u]
  rw [e1, wholeLineJ1Cutoff_eq_one hmt, one_mul] at h2
  set t' : ℝ := (φ u : ℝ) - ((m : ℝ) + 1) with ht'
  have ht'u : |t' - t| < η := by
    have : t' - t = (φ u : ℝ) - (u : ℝ) := by rw [ht']; simp only [u]; ring
    rw [this]; exact h1
  have ht'T : |t'| ≤ T' := by
    have := abs_le.mp ht
    have := abs_lt.mp ht'u
    rw [abs_le]; constructor <;> linarith
  have hct' : wholeLineJ1Cutoff m t' = 1 :=
    wholeLineJ1Cutoff_eq_one (ht'T.trans hm)
  rw [hct', one_mul] at h2
  have hf0t := hf0 t' ht'T
  have : |f.1 t| ≤ |f0.1 t'| + |f0.1 t' - f.1 t| := by
    calc |f.1 t| = |f0.1 t' - (f0.1 t' - f.1 t)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

theorem exists_mem_boundedOnWindow (T : ℝ) (f : WholeLineCadlag) :
    ∃ n : ℕ, f ∈ boundedOnWindow T (n : ℝ) := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact f.2
    (isCompact_Icc (a := -(|T| + 1)) (b := |T| + 1))).exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, |T| + 1, by linarith [le_abs_self T], C, hn, fun s hs => ?_⟩
  have := hC (f.1 s) ⟨s, abs_le.mp hs, rfl⟩
  simpa using this

end Tightness

section Convergence

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Convergence in distribution gives tightness for the sets `boundedOnWindow T R`
(portmanteau for the open sets `boundedOnWindow T R`, which exhaust the space). -/
theorem tight_boundedOnWindow_aux (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Ω') [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (xs : Ω → ℤ → ℝ)
    (hxs : Measurable xs) (Z : Ω' → WholeLineCadlag)
    (hT : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR α (xs ω) k) atTop Z
      (fun _ => P) ν) (T : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, ∀ᶠ k : ℕ in atTop,
      P.real {ω | scalingPathR α (xs ω) k ∉ boundedOnWindow T R} ≤ ε := by
  have hXm : ∀ k : ℕ, Measurable (fun ω => scalingPathR α (xs ω) k) :=
    fun k => (measurable_scalingPathR hα k).comp hxs
  set ν' : ProbabilityMeasure WholeLineCadlag := ⟨ν.map Z, inferInstance⟩ with hν'
  have hmono : Monotone (fun n : ℕ => boundedOnWindow T (n : ℝ)) := by
    intro n n' hnn' f hf
    obtain ⟨T', hT', R', hR', h⟩ := hf
    exact ⟨T', hT', R', hR'.trans_le (by exact_mod_cast hnn'), h⟩
  have hunion : (⋃ n : ℕ, boundedOnWindow T (n : ℝ)) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨n, hn⟩ := exists_mem_boundedOnWindow T f
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := (ν' : Measure WholeLineCadlag)) hmono
  rw [hunion, measure_univ] at hlim
  have hlimr : Tendsto (fun n : ℕ => ((ν' : Measure WholeLineCadlag) (boundedOnWindow T n)).toReal)
      atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    rw [ENNReal.toReal_one] at this
    exact this
  obtain ⟨n₀, hn₀⟩ := (hlimr.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
  refine ⟨n₀, ?_⟩
  have hlt : ENNReal.ofReal (1 - ε) < (ν' : Measure WholeLineCadlag) (boundedOnWindow T n₀) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν' : Measure WholeLineCadlag) _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hn₀
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT.tendsto
    (isOpen_boundedOnWindow T (n₀ : ℝ))
  have hev := eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hport)
  filter_upwards [hev] with k hk
  have hk' : ENNReal.ofReal (1 - ε) <
      P ((fun ω => scalingPathR α (xs ω) k) ⁻¹' boundedOnWindow T n₀) := by
    simpa [Measure.map_apply (hXm k) (isOpen_boundedOnWindow T _).measurableSet] using hk
  have hmeas : MeasurableSet ((fun ω => scalingPathR α (xs ω) k) ⁻¹' boundedOnWindow T n₀) :=
    (hXm k) (isOpen_boundedOnWindow T _).measurableSet
  have hr : P.real ((fun ω => scalingPathR α (xs ω) k) ⁻¹' boundedOnWindow T n₀) > 1 - ε := by
    rw [measureReal_def]
    have := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).mp hk'
    exact this
  have hc : {ω | scalingPathR α (xs ω) k ∉ boundedOnWindow T n₀} =
      ((fun ω => scalingPathR α (xs ω) k) ⁻¹' boundedOnWindow T n₀)ᶜ := rfl
  rw [hc, probReal_compl_eq_one_sub hmeas]
  linarith

/-- Convergence in distribution gives tightness for the sets `boundedOnWindow T R`. -/
theorem tight_boundedOnWindow (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Ω') [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (xs : Ω → ℤ → ℝ)
    (hxs : Measurable xs) (Z : Ω' → WholeLineCadlag)
    (hT : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR α (xs ω) k) atTop Z
      (fun _ => P) ν) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ k : ℕ in atTop,
      P.real {ω | scalingPathR α (xs ω) k ∉ boundedOnWindow T R} ≤ ε := by
  obtain ⟨R, hR⟩ := tight_boundedOnWindow_aux P ν hα xs hxs Z hT T
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  exact ⟨R, hR.mono fun k hk => hk.trans (min_le_left _ _)⟩

/-- For `K ≥ 1`, `K / ⌊K⌋₊ ∈ [1, 2]`. -/
theorem one_le_div_floor {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ K / (⌊K⌋₊ : ℝ) ∧ K / (⌊K⌋₊ : ℝ) ≤ 2 := by
  have hN : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK)
  have hNpos : (0 : ℝ) < (⌊K⌋₊ : ℝ) := by exact_mod_cast hN
  have h1 : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  have h2 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
  have h3 : (1 : ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast hN
  constructor
  · rw [le_div_iff₀ hNpos]; linarith
  · rw [div_le_iff₀ hNpos]; linarith

/-- The real-scale path and the integer-scale path with `⌊K⌋₊` steps per unit time are close in
probability when `K → ∞`. -/
theorem tendsto_integral_min_dist_scalingPathReal (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Ω') [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (xs : Ω → ℤ → ℝ)
    (hxs : Measurable xs) (Z : Ω' → WholeLineCadlag)
    (hT : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR α (xs ω) k) atTop Z
      (fun _ => P) ν) (K : ℕ → ℝ) (hK1 : ∀ j, 1 ≤ K j) (hKtop : Tendsto K atTop atTop) :
    Tendsto (fun j => ∫ ω, min 1 (dist (scalingPathReal α (xs ω) (K j))
        (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) ∂P) atTop (𝓝 0) := by
  have hXm : ∀ k : ℕ, Measurable (fun ω => scalingPathR α (xs ω) k) :=
    fun k => (measurable_scalingPathR hα k).comp hxs
  have hYm : ∀ j, Measurable (fun ω => scalingPathReal α (xs ω) (K j)) :=
    fun j => (continuous_scalingPathReal hα (K j)).measurable.comp hxs
  have hδm : ∀ j, Measurable (fun ω => dist (scalingPathReal α (xs ω) (K j))
      (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) := fun j =>
    (((continuous_scalingPathReal hα (K j)).dist (continuous_scalingPathR hα _)).measurable).comp
      hxs
  have hfl : Tendsto (fun j => ⌊K j⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hKtop
  have hn : Tendsto (fun j => ⌊K j⌋₊ - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hfl
  have hNtop : Tendsto (fun j => (⌊K j⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hfl
  have hlow := fun j => (one_le_div_floor (hK1 j)).1
  have hup := fun j => (one_le_div_floor (hK1 j)).2
  have ha : Tendsto (fun j => K j / (⌊K j⌋₊ : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => 1 + 1 / (⌊K j⌋₊ : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp hNtop)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hlow fun j => ?_
    have hN : 1 ≤ ⌊K j⌋₊ := Nat.le_floor (by exact_mod_cast hK1 j)
    have hNpos : (0 : ℝ) < (⌊K j⌋₊ : ℝ) := by exact_mod_cast hN
    have h2 : K j < (⌊K j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (K j)
    rw [div_le_iff₀ hNpos, add_mul, one_div, inv_mul_cancel₀ hNpos.ne']
    linarith
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun j =>
    lt_of_lt_of_le hb (integral_nonneg fun ω => le_min zero_le_one dist_nonneg), fun b hb => ?_⟩
  set ε : ℝ := b / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε0 (by norm_num : (1 / 2 : ℝ) < 1)
  have hN' : (1 / 2 : ℝ) ^ (N + 1) < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)) hN
  obtain ⟨R, hR⟩ := tight_boundedOnWindow P ν hα xs hxs Z hT (2 * ((N : ℝ) + 1)) hε0
  set M : ℝ := max R 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hcont : ContinuousAt (fun a : ℝ => (6 * (a - 1) * ((N : ℝ) + 1) + (1 - a ^ (-(1 / α)))) *
      (1 + M)) 1 := by
    have : ContinuousAt (fun a : ℝ => a ^ (-(1 / α))) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    fun_prop
  have hcont0 : (6 * ((1 : ℝ) - 1) * ((N : ℝ) + 1) + (1 - (1 : ℝ) ^ (-(1 / α)))) * (1 + M) = 0 := by
    simp
  have hsmall := (hcont.tendsto.comp ha).eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε0) |>
    fun h => by rwa [← hcont0] at h)
  filter_upwards [hn.eventually hR, hsmall] with j hj hs
  set bad : Set Ω := {ω | scalingPathR α (xs ω) (⌊K j⌋₊ - 1) ∉
    boundedOnWindow (2 * ((N : ℝ) + 1)) R} with hbad
  have hbad_meas : MeasurableSet bad :=
    (hXm (⌊K j⌋₊ - 1)) (isOpen_boundedOnWindow _ _).measurableSet.compl
  have hind : Integrable (bad.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hbad_meas
  have hpt : ∀ ω, min 1 (dist (scalingPathReal α (xs ω) (K j))
      (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) ≤ 2 * ε + bad.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      linarith [min_le_left 1 (dist (scalingPathReal α (xs ω) (K j))
        (scalingPathR α (xs ω) (⌊K j⌋₊ - 1)))]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hω' : scalingPathR α (xs ω) (⌊K j⌋₊ - 1) ∈ boundedOnWindow (2 * ((N : ℝ) + 1)) R := by
        simpa [hbad] using hω
      obtain ⟨T', hT', R', hR', hf⟩ := hω'
      have hfM : ∀ s : ℝ, |s| ≤ 2 * ((N : ℝ) + 1) → |(scalingPathR α (xs ω) (⌊K j⌋₊ - 1)).1 s| ≤ M :=
        fun s hs => (hf s (hs.trans hT'.le)).trans ((hR'.le).trans (le_max_left _ _))
      have hd := dist_dilate_le N (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))
        (scalingPathReal α (xs ω) (K j)) (hlow j) (hup j) (by positivity : 0 ≤ 1 / α) hM0
        (fun t => scalingPathReal_apply_eq_dilate α (xs ω) (hK1 j) t) hfM
      rw [dist_comm] at hd
      refine (min_le_right _ _).trans ?_
      have : (6 * (K j / (⌊K j⌋₊ : ℝ) - 1) * ((N : ℝ) + 1) +
          (1 - (K j / (⌊K j⌋₊ : ℝ)) ^ (-(1 / α)))) * (1 + M) < ε := hs
      linarith
  calc ∫ ω, min 1 (dist (scalingPathReal α (xs ω) (K j)) (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) ∂P
      ≤ ∫ ω, (2 * ε + bad.indicator (fun _ => (1 : ℝ)) ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => le_min zero_le_one dist_nonneg)
          ((integrable_const _).add hind) (ae_of_all _ hpt)
    _ = 2 * ε + P.real bad := by
        rw [integral_add (integrable_const _) hind, integral_const,
          integral_indicator_const _ hbad_meas]
        simp
    _ < b := by linarith

/-- Passing from integer scales `k + 1` to real scales `K → ∞`: if the integer-scale paths of a
random sequence converge in distribution, so do the real-scale paths. -/
theorem tendstoInDistribution_scalingPathReal (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Ω') [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (xs : Ω → ℤ → ℝ)
    (hxs : Measurable xs) (Z : Ω' → WholeLineCadlag)
    (hT : TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR α (xs ω) k) atTop Z
      (fun _ => P) ν) :
    TendstoInDistribution (fun (K : ℝ) (ω : Ω) => scalingPathReal α (xs ω) K) atTop Z
      (fun _ => P) ν := by
  have hYm : ∀ K : ℝ, Measurable (fun ω => scalingPathReal α (xs ω) K) :=
    fun K => (continuous_scalingPathReal hα K).measurable.comp hxs
  refine ⟨fun K => (hYm K).aemeasurable, hT.aemeasurable_limit, ?_⟩
  refine tendsto_of_seq_tendsto fun x hx => ?_
  set K : ℕ → ℝ := fun j => max (x j) 1 with hK
  have hK1 : ∀ j, 1 ≤ K j := fun j => le_max_right _ _
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono (fun j => le_max_left _ _) hx
  have hfl : Tendsto (fun j => ⌊K j⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hKtop
  have hn : Tendsto (fun j => ⌊K j⌋₊ - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hfl
  have hX' : TendstoInDistribution
      (fun (j : ℕ) (ω : Ω) => scalingPathR α (xs ω) (⌊K j⌋₊ - 1)) atTop Z (fun _ => P) ν :=
    ⟨fun j => hT.forall_aemeasurable _, hT.aemeasurable_limit, hT.tendsto.comp hn⟩
  have hKK : ∀ (y : ℤ → ℝ) (j : ℕ), scalingPathReal α y (x j) = scalingPathReal α y (K j) := by
    intro y j
    apply Subtype.ext
    funext t
    simp only [scalingPathReal, hK, max_assoc, max_self]
  have hδm : ∀ j, Measurable (fun ω => dist (scalingPathReal α (xs ω) (x j))
      (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) := fun j =>
    (((continuous_scalingPathReal hα (x j)).dist (continuous_scalingPathR hα _)).measurable).comp
      hxs
  have hδ0 := tendsto_integral_min_dist_scalingPathReal P ν hα xs hxs Z hT K hK1 hKtop
  have key : TendstoInDistribution (fun (j : ℕ) (ω : Ω) => scalingPathReal α (xs ω) (x j))
      atTop Z (fun _ => P) ν := by
    refine tendstoInDistribution_of_dist_le P ν _ _ Z hX' (fun j => (hYm (x j)).aemeasurable)
      (fun j ω => dist (scalingPathReal α (xs ω) (x j))
        (scalingPathR α (xs ω) (⌊K j⌋₊ - 1))) (fun j ω => le_rfl)
      (fun j => (hδm j).aemeasurable) ?_
    simpa only [hKK] using hδ0
  exact key.tendsto

end Convergence

/-- **Whole-line stable FCLT along a real scale** (design `review/plans/fclt-design.md`, §2.2
variant R and packet P10): the statement of `wholeLine_fclt_stable` for the paths
`t ↦ K^{-1/α} S ⌊K t⌋` (`scalingPathReal`, the shape of the frozen `busemannScalingPath`) along real
`K → ∞`. -/
theorem wholeLine_fclt_stable_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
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
        (fun (K : ℝ) (ω : Ω) => scalingPathReal α (fun j => twoSidedWalk ξ j ω) K) atTop
        wholeLineGlueZero (fun _ => P)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨μR, μL, hR, hL, hT⟩ := wholeLine_fclt_stable P ξ hm hind hidR hidL hα0 hα2 hα1 hRup
    hRlow hLup hLlow hmeanR hmeanL
  refine ⟨μR, μL, hR, hL, ?_⟩
  exact tendstoInDistribution_scalingPathReal P _ hα0 (fun ω j => twoSidedWalk ξ j ω)
    (measurable_pi_iff.mpr fun j => measurable_twoSidedWalk ξ hm j) _ hT

/-- The same for an integer-valued walk `X ω` almost surely equal to the two-sided walk of `ξ`,
in the form of the frozen `busemannScalingPath` with `d = 2 α`. -/
theorem wholeLine_fclt_stable_busemannScalingPath {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ) (X : Ω → ℤ → ℤ)
    (hX : ∀ᵐ ω ∂P, ∀ j : ℤ, ((X ω j : ℤ) : ℝ) = twoSidedWalk ξ j ω)
    (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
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
        (fun (K : ℝ) (ω : Ω) => BipolarUniversality.busemannScalingPath (2 * α) (X ω) K) atTop
        wholeLineGlueZero (fun _ => P)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨μR, μL, hR, hL, hT⟩ := wholeLine_fclt_stable_real P ξ hm hind hidR hidL hα0 hα2 hα1 hRup
    hRlow hLup hLlow hmeanR hmeanL
  refine ⟨μR, μL, hR, hL, ?_⟩
  refine TendstoInDistribution.congr (fun K => ?_) (Filter.EventuallyEq.refl _ _) hT
  filter_upwards [hX] with ω hω
  rw [busemannScalingPath_eq_scalingPathReal, mul_div_cancel_left₀ _ (two_ne_zero)]
  congr 1
  funext j
  exact (hω j).symm

end

end

end BipolarUniversality.StableFCLT
