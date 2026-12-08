module

public import Mathlib
public import BipolarBusemann.Infrastructure.Brownian.KilledBM
public import BipolarBusemann.Infrastructure.Brownian.WienerProduct
public import BipolarBusemann.Frozen.Diffusive.conditionedLimitPath

/-!
# Section 7: survival of a Brownian motion above a level, and the tail of the conditioned limit path

* `hatMeasure_alive_le`: for a standard Brownian motion `B`, `x > 0` and `T > 0`,
  `P(x + B_v > 0 for all v ≤ T) ≤ 2 x / sqrt (2 π T)` (from `killed_marginal`, the reflection principle).
* `hat_w4_lowerGE_le`: for `ρ ≤ 0`, `ρ² < 1`, `c > 0`, the conditioned limit path of `lemma_3_11`
  (`(A, ρ A + sqrt (1 - ρ²) B)`) satisfies `P(second coordinate ≥ -c on [0, A]) ≤ C(c, ρ) / sqrt A`, since
  `ρ A ≤ 0`; this tends to `0` as `A → ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Brownian

theorem hatGaussianPDFReal_le (T : ℝ≥0) (hT : T ≠ 0) (y : ℝ) :
    gaussianPDFReal 0 T y ≤ (Real.sqrt (2 * Real.pi * T))⁻¹ := by
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(y - 0) ^ 2 / (2 * T)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have : 0 ≤ (y - 0) ^ 2 / (2 * (T:ℝ)) := by positivity
    have e : -(y - 0) ^ 2 / (2 * (T:ℝ)) = -((y - 0) ^ 2 / (2 * T)) := by ring
    linarith
  simpa using mul_le_of_le_one_right (by positivity) h1

theorem hatLintegral_killed_le (T : ℝ≥0) (hT : T ≠ 0) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (killedDens T x y) ≤
      ENNReal.ofReal (2 * x * (Real.sqrt (2 * Real.pi * T))⁻¹) := by
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (gaussianPDFReal 0 T z) with hF
  have hFm : Measurable F := by
    simp only [hF, gaussianPDFReal_def]; fun_prop
  have hFfin : ∫⁻ z, F z < ⊤ := by
    have := integrable_gaussianPDFReal 0 T
    have h2 := this.lintegral_lt_top
    simpa [hF] using h2
  have e1 : ∫⁻ y in Ioi (0:ℝ), F (y - x) = ∫⁻ z in Ioi (-x), F z := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rw [← lintegral_sub_right_eq_self (fun z => (Ioi (-x)).indicator F z) x]
    congr 1; ext y
    by_cases hy : 0 < y
    · simp [indicator, hy, show -x < y - x by linarith]
    · simp [indicator, hy, show ¬ (-x < y - x) by linarith]
  have e2 : ∫⁻ y in Ioi (0:ℝ), F (y + x) = ∫⁻ z in Ioi x, F z := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rw [← lintegral_add_right_eq_self (fun z => (Ioi x).indicator F z) x]
    congr 1; ext y
    by_cases hy : 0 < y
    · simp [indicator, hy, show x < y + x by linarith]
    · simp [indicator, hy, show ¬ (x < y + x) by linarith]
  have hsplit : ∫⁻ z in Ioi (-x), F z = (∫⁻ z in Ioc (-x) x, F z) + ∫⁻ z in Ioi x, F z := by
    have : Ioi (-x) = Ioc (-x) x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [this]
    have hd : Disjoint (Ioc (-x) x) (Ioi x) := Set.disjoint_left.2 fun a (ha : a ∈ Ioc (-x) x) (hb : a ∈ Ioi x) =>
      absurd ha.2 (not_le.2 hb)
    exact lintegral_union (μ := volume) (f := F) measurableSet_Ioi hd
  have hpt : ∀ y ∈ Ioi (0:ℝ), ENNReal.ofReal (killedDens T x y) + F (y + x) = F (y - x) := by
    intro y hy
    have hy' : 0 < y := hy
    simp only [killedDens, hF]
    rw [← ENNReal.ofReal_add]
    · congr 1; ring
    · have : gaussianPDFReal 0 T (y + x) ≤ gaussianPDFReal 0 T (y - x) := by
        simp only [gaussianPDFReal_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hT' : (0:ℝ) < T := by positivity
        have : (y - 0 - x) ^ 2 ≤ (y + x - 0) ^ 2 := by nlinarith
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      linarith
    · exact gaussianPDFReal_nonneg _ _ _
  have hfin2 : ∫⁻ z in Ioi x, F z ≠ ⊤ := ne_top_of_le_ne_top hFfin.ne (setLIntegral_le_lintegral _ _)
  have hsum : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (killedDens T x y)) + ∫⁻ z in Ioi x, F z =
      (∫⁻ z in Ioc (-x) x, F z) + ∫⁻ z in Ioi x, F z := by
    have h0 : ∫⁻ y in Ioi (0:ℝ), (ENNReal.ofReal (killedDens T x y) + F (y + x)) =
        ∫⁻ y in Ioi (0:ℝ), F (y - x) := setLIntegral_congr_fun measurableSet_Ioi (fun y hy => hpt y hy)
    have hA := lintegral_add_right (μ := volume.restrict (Ioi (0:ℝ)))
      (fun y => ENNReal.ofReal (killedDens T x y)) (g := fun y => F (y + x))
      (hFm.comp (measurable_id.add_const x))
    rw [hA, e2, e1, hsplit] at h0
    exact h0
  have h3 : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (killedDens T x y)) = ∫⁻ z in Ioc (-x) x, F z :=
    (ENNReal.add_left_inj hfin2).1 hsum
  rw [h3]
  calc ∫⁻ z in Ioc (-x) x, F z ≤ ∫⁻ z in Ioc (-x) x, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * T))⁻¹) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hatGaussianPDFReal_le T hT z)
    _ = ENNReal.ofReal (2 * x * (Real.sqrt (2 * Real.pi * T))⁻¹) := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul (p := x - -x) (by linarith)]
        congr 1; ring

theorem hatMeasure_alive_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {x : ℝ} (hx : 0 < x) {T : ℝ≥0} (hT : 0 < T) :
    P {ω | ∀ v ≤ T, 0 < x + B v ω} ≤
      ENNReal.ofReal (2 * x * (Real.sqrt (2 * Real.pi * T))⁻¹) := by
  have h := killed_marginal hB hm hc hx hT (G := Ioi 0) measurableSet_Ioi subset_rfl
  have hsub : {ω | ∀ v ≤ T, 0 < x + B v ω} ⊆
      {ω | (T : WithTop ℝ≥0) < hitLE B (-x) 0 ω} ∩ {ω | x + B T ω ∈ Ioi 0} := by
    intro ω hω
    exact ⟨(alive_iff_tau hc x T ω).1 hω, hω T le_rfl⟩
  exact (measure_mono hsub).trans (h.le.trans (hatLintegral_killed_le T hT.ne' hx))

theorem hat_w4_lowerGE_le {ρ : ℝ} (hρ0 : ρ ≤ 0) (hρ1 : ρ ^ 2 < 1) {c : ℝ} (hc : 0 < c) {A : ℝ≥0}
    (hA : 0 < A) :
    w4Measure {ω | ∀ t ∈ Set.Icc (0 : ℝ≥0) A, -c ≤ (conditionedLimitPath ρ w4B ω t).2} ≤
      ENNReal.ofReal (2 * (c / Real.sqrt (1 - ρ ^ 2) + 1) * (Real.sqrt (2 * Real.pi * A))⁻¹) := by
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  refine le_trans (measure_mono ?_) (hatMeasure_alive_le (isBrownianReal_w4B 3)
    (fun t => (measurable_w4B 3 t).stronglyMeasurable) (continuous_w4B 3)
    (x := c / Real.sqrt (1 - ρ ^ 2) + 1) (by positivity) hA)
  intro ω hω v hv
  have h1 := hω v ⟨bot_le, hv⟩
  simp only [conditionedLimitPath] at h1
  have h2 : ρ * Real.sqrt (w4B 0 v ω ^ 2 + w4B 1 v ω ^ 2 + w4B 2 v ω ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hρ0 (Real.sqrt_nonneg _)
  have h3 : -c / Real.sqrt (1 - ρ ^ 2) ≤ w4B 3 v ω := by
    rw [div_le_iff₀ hs]; linarith
  have : -c / Real.sqrt (1 - ρ ^ 2) = -(c / Real.sqrt (1 - ρ ^ 2)) := by ring
  linarith

end BipolarUniversality.Section7

end
