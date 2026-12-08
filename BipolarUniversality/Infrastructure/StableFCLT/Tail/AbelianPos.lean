module

public import BipolarUniversality.Infrastructure.StableFCLT.Tail.AbelianMiddle
public import DirectedDistances.Probability.PowerTailBounds

/-!
# Stable FCLT tail packet P2: the three-range Abelian lemma

For `Z` with `P(Z > x) = C x^{-α} + o(x^{-α})` and `α ∈ (0,1) ∪ (1,2)`:

* `abelian_small`: `|E[g_α(sZ); 0 < Z ≤ A/s]| ≤ M A^p s^α` with `p = 1-α` (`α<1`) resp. `2-α`
  (`α>1`), from the DLQG1 truncated-moment bounds applied to `Z⁺`;
* `abelian_large`: `|E[g_α(sZ); Z > B/s]| ≤ M B^q s^α` with `q = -α` resp. `1-α`;
* `abelian_pos`: `s^{-α} E[g_α(sZ); Z > 0] → C α ∫₀^∞ g_α(y) y^{-α-1} dy` as `s ↓ 0`, by the
  three-range argument (small, middle = `abelian_middle`, large) and an `ε`-argument
  (design `review/plans/fclt-design.md`, §3.4, packet P2).
-/

open MeasureTheory Filter Set
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

section SmallLarge

open Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A global one-sided power-tail bound `P(Z > x) ≤ K x^{-α}` for `x ≥ 1`, from the asymptotics. -/
theorem exists_tail_bound (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} {α C : ℝ}
    (hα0 : 0 < α)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | x < Z ω} ≤ K * x ^ (-α) := by
  obtain ⟨X₀, hX₀, hXb⟩ := exists_tail_bound_atTop hup
  refine ⟨|C| + 1 + X₀ ^ α, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hnn : 0 ≤ P.real {ω | x < Z ω} := measureReal_nonneg
  have e : P.real {ω | x < Z ω} = x ^ (-α) * (x ^ α * P.real {ω | x < Z ω}) := by
    rw [Real.rpow_neg hx0.le]; field_simp
  have hpow : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx0.le _
  by_cases h : X₀ ≤ x
  · have := hXb x h
    calc P.real {ω | x < Z ω} = x ^ (-α) * (x ^ α * P.real {ω | x < Z ω}) := e
      _ ≤ x ^ (-α) * (|C| + 1) := mul_le_mul_of_nonneg_left this hpow
      _ ≤ x ^ (-α) * (|C| + 1 + X₀ ^ α) := by
          apply mul_le_mul_of_nonneg_left _ hpow
          have : 0 ≤ X₀ ^ α := Real.rpow_nonneg hX₀.le _
          linarith
      _ = _ := mul_comm _ _
  · push Not at h
    have h1 : P.real {ω | x < Z ω} ≤ 1 := measureReal_le_one
    have h2 : x ^ α ≤ X₀ ^ α := Real.rpow_le_rpow hx0.le h.le hα0.le
    have hy : x ^ α * P.real {ω | x < Z ω} ≤ X₀ ^ α := by
      calc _ ≤ x ^ α * 1 := mul_le_mul_of_nonneg_left h1 hxa.le
        _ = x ^ α := mul_one _
        _ ≤ X₀ ^ α := h2
    calc P.real {ω | x < Z ω} = x ^ (-α) * (x ^ α * P.real {ω | x < Z ω}) := e
      _ ≤ x ^ (-α) * (|C| + 1 + X₀ ^ α) := by
          apply mul_le_mul_of_nonneg_left _ hpow
          linarith [abs_nonneg C]
      _ = _ := mul_comm _ _

/-- A set-integral norm is bounded by the integral of any integrable nonnegative dominating
function. -/
theorem norm_setIntegral_le_integral_of_bound {P : Measure Ω} {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ℂ} {h : Ω → ℝ} (hh : Integrable h P) (hnn : ∀ ω, 0 ≤ h ω)
    (hf : ∀ ω ∈ S, ‖f ω‖ ≤ h ω) : ‖∫ ω in S, f ω ∂P‖ ≤ ∫ ω, h ω ∂P :=
  (norm_integral_le_of_norm_le hh.integrableOn (ae_restrict_of_forall_mem hS hf)).trans
    (setIntegral_le_integral hh (Eventually.of_forall hnn))

/-- `s^r (A/s)^p = A^p s^{r-p}`. -/
theorem rpow_mul_div_rpow {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (r p : ℝ) :
    s ^ r * (A / s) ^ p = A ^ p * s ^ (r - p) := by
  rw [Real.div_rpow hA.le hs.le, Real.rpow_sub hs]
  field_simp

/-- The positive part `max Z 0` inherits the tail bound (stated for `|Y|`, as in DLQG1). -/
theorem tail_abs_posPart {P : Measure Ω} {Z : Ω → ℝ} {α K : ℝ}
    (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < Z ω} ≤ K * x ^ (-α)) :
    ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |max (Z ω) 0|} ≤ K * x ^ (-α) := by
  intro x hx
  have : {ω | x < |max (Z ω) 0|} = {ω | x < Z ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg (le_max_right _ _), lt_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · intro h; exact Or.inl h
  rw [this]; exact hTail x hx

theorem measurableSet_pos_le {Z : Ω → ℝ} (hZ : Measurable Z) (a : ℝ) :
    MeasurableSet {ω | 0 < Z ω ∧ Z ω ≤ a} :=
  (measurableSet_lt measurable_const hZ).inter (measurableSet_le hZ measurable_const)

/-- **(T1-small)** The contribution of `0 < Z ≤ A/s` is `O(A^p s^α)`, `p = 1-α` for `α < 1` and
`p = 2-α` for `α > 1`. -/
theorem abelian_small (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    {α K : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hK : 0 < K)
    (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < Z ω} ≤ K * x ^ (-α)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A s : ℝ, 0 < A → 0 < s → s ≤ A →
      ‖∫ ω in {ω | 0 < Z ω ∧ Z ω ≤ A / s}, gAlpha α (s * Z ω) ∂P‖ ≤
        M * A ^ (if α < 1 then 1 - α else 2 - α) * s ^ α := by
  set Y : Ω → ℝ := fun ω => max (Z ω) 0 with hYdef
  have hY : Measurable Y := hZ.max measurable_const
  have hTY := tail_abs_posPart hTail
  have habs : Measurable fun ω => |Y ω| := continuous_abs.measurable.comp hY
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hden : 0 < (2 : ℝ) ^ (1 - α) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
    refine ⟨1 + 2 * K * (2 : ℝ) ^ (1 - α) / ((2 : ℝ) ^ (1 - α) - 1), by positivity, ?_⟩
    intro A s hA hs hsA
    have ha : 1 ≤ A / s := (one_le_div hs).mpr hsA
    have hmom := DirectedDistances.Probability.truncated_first_moment_power_tail_bound
      (P := P) hY hα0 hlt hK hTY (A / s) ha
    set ind : Ω → ℝ := Set.indicator {ω | |Y ω| ≤ A / s} (fun _ => (1 : ℝ)) with hind
    have hindm : Measurable ind :=
      measurable_const.indicator (measurableSet_le habs measurable_const)
    have hind01 : ∀ ω, 0 ≤ ind ω ∧ ind ω ≤ 1 := fun ω => by
      by_cases h : |Y ω| ≤ A / s <;> simp [hind, h]
    have hint : Integrable (fun ω => s * (|Y ω| * ind ω)) P := by
      refine Integrable.of_bound (C := s * (A / s)) ?_ ?_
      · exact (measurable_const.mul (habs.mul hindm)).aestronglyMeasurable
      · refine Eventually.of_forall fun ω => ?_
        have hnn : 0 ≤ |Y ω| * ind ω := mul_nonneg (abs_nonneg _) (hind01 ω).1
        rw [Real.norm_of_nonneg (mul_nonneg hs.le hnn)]
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        by_cases h : |Y ω| ≤ A / s
        · simp [hind, h]
        · simp [hind, h]; positivity
    have hbd := norm_setIntegral_le_integral_of_bound (measurableSet_pos_le hZ (A / s)) hint
      (fun ω => mul_nonneg hs.le (mul_nonneg (abs_nonneg _) (hind01 ω).1))
      (f := fun ω => gAlpha α (s * Z ω)) (fun ω hω => by
        have hz : 0 < Z ω := hω.1
        have hY' : Y ω = Z ω := max_eq_left hz.le
        have hi : ind ω = 1 := by simp [hind, hY', abs_of_pos hz, hω.2]
        have := norm_gAlpha_le_of_le_one hlt.le (s * Z ω)
        rw [abs_of_pos (mul_pos hs hz)] at this
        calc ‖gAlpha α (s * Z ω)‖ ≤ s * Z ω := this.trans (min_le_left _ _)
          _ = s * (|Y ω| * ind ω) := by rw [hi, hY', abs_of_pos hz]; ring)
    rw [integral_const_mul] at hbd
    refine hbd.trans ?_
    have e := rpow_mul_div_rpow hA hs 1 (1 - α)
    rw [Real.rpow_one, show (1 : ℝ) - (1 - α) = α by ring] at e
    have hp : (if α < 1 then 1 - α else 2 - α) = 1 - α := by simp [hlt]
    rw [hp]
    calc s * ∫ ω, |Y ω| * ind ω ∂P ≤
          s * ((1 + 2 * K * (2 : ℝ) ^ (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) * (A / s) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hmom hs.le
      _ = _ := by rw [← mul_assoc, mul_comm s, mul_assoc, e]; ring
  · have hden : 0 < (2 : ℝ) ^ (2 - α) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
    refine ⟨3 * (1 + 4 * K * (2 : ℝ) ^ (2 - α) / ((2 : ℝ) ^ (2 - α) - 1)), by positivity, ?_⟩
    intro A s hA hs hsA
    have ha : 1 ≤ A / s := (one_le_div hs).mpr hsA
    have hmom := DirectedDistances.Probability.truncated_second_moment_power_tail_bound
      (P := P) hY hgt hα2 hK hTY (A / s) ha
    set ind : Ω → ℝ := Set.indicator {ω | |Y ω| ≤ A / s} (fun _ => (1 : ℝ)) with hind
    have hindm : Measurable ind :=
      measurable_const.indicator (measurableSet_le habs measurable_const)
    have hind01 : ∀ ω, 0 ≤ ind ω ∧ ind ω ≤ 1 := fun ω => by
      by_cases h : |Y ω| ≤ A / s <;> simp [hind, h]
    have hint : Integrable (fun ω => 3 * s ^ 2 * (Y ω ^ 2 * ind ω)) P := by
      refine Integrable.of_bound (C := 3 * s ^ 2 * (A / s) ^ 2) ?_ ?_
      · exact (measurable_const.mul ((hY.pow_const 2).mul hindm)).aestronglyMeasurable
      · refine Eventually.of_forall fun ω => ?_
        have hnn : 0 ≤ Y ω ^ 2 * ind ω := mul_nonneg (sq_nonneg _) (hind01 ω).1
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases h : |Y ω| ≤ A / s
        · simp only [hind, Set.indicator_of_mem (show ω ∈ {ω | |Y ω| ≤ A / s} from h), mul_one]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · simp [hind, h]; positivity
    have hbd := norm_setIntegral_le_integral_of_bound (measurableSet_pos_le hZ (A / s)) hint
      (fun ω => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hind01 ω).1))
      (f := fun ω => gAlpha α (s * Z ω)) (fun ω hω => by
        have hz : 0 < Z ω := hω.1
        have hY' : Y ω = Z ω := max_eq_left hz.le
        have hi : ind ω = 1 := by simp [hind, hY', abs_of_pos hz, hω.2]
        have := norm_gAlpha_le_of_one_lt hgt (s * Z ω)
        calc ‖gAlpha α (s * Z ω)‖ ≤ 3 * (s * Z ω) ^ 2 :=
              this.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
          _ = 3 * s ^ 2 * (Y ω ^ 2 * ind ω) := by rw [hi, hY']; ring)
    rw [integral_const_mul] at hbd
    refine hbd.trans ?_
    have e := rpow_mul_div_rpow hA hs 2 (2 - α)
    rw [Real.rpow_two, show (2 : ℝ) - (2 - α) = α by ring] at e
    have hp : (if α < 1 then 1 - α else 2 - α) = 2 - α := by simp [not_lt.mpr hgt.le]
    rw [hp]
    calc 3 * s ^ 2 * ∫ ω, Y ω ^ 2 * ind ω ∂P ≤
          3 * s ^ 2 * ((1 + 4 * K * (2 : ℝ) ^ (2 - α) / ((2 : ℝ) ^ (2 - α) - 1)) *
            (A / s) ^ (2 - α)) :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = _ := by
          rw [show 3 * s ^ 2 * ((1 + 4 * K * (2 : ℝ) ^ (2 - α) / ((2 : ℝ) ^ (2 - α) - 1)) *
            (A / s) ^ (2 - α)) = 3 * (1 + 4 * K * (2 : ℝ) ^ (2 - α) /
              ((2 : ℝ) ^ (2 - α) - 1)) * (s ^ 2 * (A / s) ^ (2 - α)) by ring, e]
          ring

/-- **(T1-large)** The contribution of `Z > B/s` is `O(B^q s^α)`, `q = -α` for `α < 1` and
`q = 1-α` for `α > 1`. -/
theorem abelian_large (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    {α K : ℝ} (hα1 : α ≠ 1) (hK : 0 < K)
    (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < Z ω} ≤ K * x ^ (-α)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B s : ℝ, 0 < B → 0 < s → s ≤ B →
      ‖∫ ω in {ω | B / s < Z ω}, gAlpha α (s * Z ω) ∂P‖ ≤
        M * B ^ (if α < 1 then -α else 1 - α) * s ^ α := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · refine ⟨2 * K, by positivity, ?_⟩
    intro B s hB hs hsB
    have ha : 1 ≤ B / s := (one_le_div hs).mpr hsB
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := P) (s := {ω | B / s < Z ω})
      (f := fun ω => gAlpha α (s * Z ω)) (C := 2) (measure_lt_top _ _) (fun ω _ =>
        (norm_gAlpha_le_of_le_one hlt.le _).trans (min_le_right _ _))
    have h2 := hTail (B / s) ha
    have e := rpow_mul_div_rpow hB hs 0 (-α)
    rw [Real.rpow_zero, one_mul, show (0 : ℝ) - -α = α by ring] at e
    have hp : (if α < 1 then -α else 1 - α) = -α := by simp [hlt]
    rw [hp]
    calc _ ≤ 2 * P.real {ω | B / s < Z ω} := h1
      _ ≤ 2 * (K * (B / s) ^ (-α)) := by linarith
      _ = _ := by rw [e]; ring
  · have hden : 0 < 1 - (2 : ℝ) ^ (1 - α) := by
      have : (2 : ℝ) ^ (1 - α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    refine ⟨3 * (2 * K / (1 - (2 : ℝ) ^ (1 - α))), by positivity, ?_⟩
    intro B s hB hs hsB
    have ha : 1 ≤ B / s := (one_le_div hs).mpr hsB
    set Y : Ω → ℝ := fun ω => max (Z ω) 0 with hYdef
    have hY : Measurable Y := hZ.max measurable_const
    have habs : Measurable fun ω => |Y ω| := continuous_abs.measurable.comp hY
    have hTY := tail_abs_posPart hTail
    obtain ⟨hYint, hmom⟩ :=
      DirectedDistances.Probability.tail_first_moment_power_tail_bound (P := P) hY hgt hK hTY
    have hmom' := hmom (B / s) ha
    have hhm : Measurable fun ω => (if B / s < |Y ω| then |Y ω| else 0) :=
      Measurable.ite (measurableSet_lt measurable_const habs) habs measurable_const
    have hhn : ∀ ω, 0 ≤ (if B / s < |Y ω| then |Y ω| else 0) := fun ω => by
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hint : Integrable (fun ω => 3 * s * (if B / s < |Y ω| then |Y ω| else 0)) P := by
      refine Integrable.mono' (hYint.norm.const_mul (3 * s))
        (measurable_const.mul hhm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hhn ω))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · rw [Real.norm_eq_abs]
      · exact norm_nonneg _
    have hbd := norm_setIntegral_le_integral_of_bound (S := {ω | B / s < Z ω})
      (measurableSet_lt measurable_const hZ) hint
      (fun ω => mul_nonneg (by positivity) (hhn ω))
      (f := fun ω => gAlpha α (s * Z ω)) (fun ω hω => by
        have hz : B / s < Z ω := hω
        have hz0 : 0 < Z ω := lt_of_lt_of_le (by positivity) hz.le
        have hY' : Y ω = Z ω := max_eq_left hz0.le
        have := norm_gAlpha_le_of_one_lt hgt (s * Z ω)
        rw [abs_of_pos (mul_pos hs hz0)] at this
        have hif : (if B / s < |Y ω| then |Y ω| else 0) = Z ω := by
          rw [hY', abs_of_pos hz0]
          simp [hz]
        rw [hif]
        calc ‖gAlpha α (s * Z ω)‖ ≤ 3 * (s * Z ω) :=
              this.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
          _ = 3 * s * Z ω := by ring)
    rw [integral_const_mul] at hbd
    refine hbd.trans ?_
    have e := rpow_mul_div_rpow hB hs 1 (1 - α)
    rw [Real.rpow_one, show (1 : ℝ) - (1 - α) = α by ring] at e
    have hp : (if α < 1 then -α else 1 - α) = 1 - α := by simp [not_lt.mpr hgt.le]
    rw [hp]
    calc 3 * s * ∫ ω, (if B / s < |Y ω| then |Y ω| else 0) ∂P ≤
          3 * s * ((2 * K / (1 - (2 : ℝ) ^ (1 - α))) * (B / s) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hmom' (by positivity)
      _ = 3 * (2 * K / (1 - (2 : ℝ) ^ (1 - α))) * (s * (B / s) ^ (1 - α)) := by ring
      _ = _ := by rw [e]; ring

/-- `g_α(sZ)` is integrable on `{Z > 0}` under a one-sided power-tail bound. -/
theorem integrableOn_gAlpha_comp (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ)
    (hZ : Measurable Z) {α K : ℝ} (hα1 : α ≠ 1) (hK : 0 < K)
    (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x < Z ω} ≤ K * x ^ (-α)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ω => gAlpha α (s * Z ω)) {ω | 0 < Z ω} P := by
  have hm : Measurable fun ω => gAlpha α (s * Z ω) :=
    (continuous_gAlpha α).measurable.comp (hZ.const_mul s)
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · refine Integrable.of_bound (C := 2) hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact (norm_gAlpha_le_of_le_one hlt.le _).trans (min_le_right _ _)
  · set Y : Ω → ℝ := fun ω => max (Z ω) 0 with hYdef
    have hY : Measurable Y := hZ.max measurable_const
    obtain ⟨hYint, -⟩ :=
      DirectedDistances.Probability.tail_first_moment_power_tail_bound (P := P) hY hgt hK
        (tail_abs_posPart hTail)
    refine Integrable.mono' ((hYint.integrableOn (s := {ω | 0 < Z ω})).norm.const_mul (3 * s))
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_lt measurable_const hZ)).mpr
      (Eventually.of_forall fun ω hω => ?_)
    have hz : 0 < Z ω := hω
    have := norm_gAlpha_le_of_one_lt hgt (s * Z ω)
    have hY' : Y ω = Z ω := max_eq_left hz.le
    calc ‖gAlpha α (s * Z ω)‖ ≤ 3 * (|s * Z ω|) :=
          this.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      _ = 3 * s * ‖Y ω‖ := by
          rw [abs_mul, abs_of_pos hs, hY', Real.norm_eq_abs, abs_of_pos hz]; ring

/-- Splitting `{Z > 0}` into the three ranges `(0, A/s]`, `(A/s, B/s]`, `(B/s, ∞)`. -/
theorem setIntegral_pos_split (P : Measure Ω) (Z : Ω → ℝ) (hZ : Measurable Z) (f : Ω → ℂ)
    (hf : IntegrableOn f {ω | 0 < Z ω} P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ ω in {ω | 0 < Z ω}, f ω ∂P =
      ∫ ω in {ω | 0 < Z ω ∧ Z ω ≤ a}, f ω ∂P +
        ∫ ω in {ω | a < Z ω ∧ Z ω ≤ b}, f ω ∂P + ∫ ω in {ω | b < Z ω}, f ω ∂P := by
  have h1 : {ω | 0 < Z ω} = {ω | 0 < Z ω ∧ Z ω ≤ a} ∪ ({ω | a < Z ω ∧ Z ω ≤ b} ∪ {ω | b < Z ω}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h
      by_cases h1 : Z ω ≤ a
      · exact Or.inl ⟨h, h1⟩
      · push Not at h1
        by_cases h2 : Z ω ≤ b
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (not_le.mp h2))
    · rintro (h | h | h)
      · exact h.1
      · exact ha.trans h.1
      · exact lt_of_lt_of_le ha (hab.trans h.le)
  have hm1 := measurableSet_pos_le hZ a
  have hm2 : MeasurableSet {ω | a < Z ω ∧ Z ω ≤ b} :=
    (measurableSet_lt measurable_const hZ).inter (measurableSet_le hZ measurable_const)
  have hm3 : MeasurableSet {ω | b < Z ω} := measurableSet_lt measurable_const hZ
  have hs1 : {ω | 0 < Z ω ∧ Z ω ≤ a} ⊆ {ω | 0 < Z ω} := fun ω h => h.1
  have hs2 : {ω | a < Z ω ∧ Z ω ≤ b} ⊆ {ω | 0 < Z ω} := fun ω h => ha.trans h.1
  have hs3 : {ω | b < Z ω} ⊆ {ω | 0 < Z ω} := fun ω h =>
    lt_of_lt_of_le ha (hab.trans h.le)
  have hd23 : Disjoint {ω | a < Z ω ∧ Z ω ≤ b} {ω | b < Z ω} := by
    refine Set.disjoint_left.mpr fun ω h h' => ?_
    exact absurd h.2 (not_le.mpr h')
  have hd1 : Disjoint {ω | 0 < Z ω ∧ Z ω ≤ a}
      ({ω | a < Z ω ∧ Z ω ≤ b} ∪ {ω | b < Z ω}) := by
    refine Set.disjoint_left.mpr fun ω h h' => ?_
    rcases h' with h' | h'
    · exact absurd h.2 (not_le.mpr h'.1)
    · exact absurd (h.2.trans hab) (not_le.mpr h')
  have hf1 := hf.mono_set hs1
  have hf2 := hf.mono_set hs2
  have hf3 := hf.mono_set hs3
  rw [h1, setIntegral_union hd1 (hm2.union hm3) hf1 (hf2.union hf3),
    setIntegral_union hd23 hm3 hf2 hf3]
  ring

end SmallLarge

/-! ### The `ε`-argument -/

/-- Approximation criterion: if for every `ε` there is a convergent family `W` with limit within
`ε` of `L` and eventually within `ε` of `V`, then `V → L`. -/
theorem tendsto_of_approx {l : Filter ℝ} {V : ℝ → ℂ} {L : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (W : ℝ → ℂ) (ℓ : ℂ), Tendsto W l (𝓝 ℓ) ∧ ‖ℓ - L‖ ≤ ε ∧
      ∀ᶠ s in l, ‖V s - W s‖ ≤ ε) :
    Tendsto V l (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨W, ℓ, hW, hℓ, hV⟩ := h (ε / 3) (by positivity)
  have hW' := Metric.tendsto_nhds.mp hW (ε / 3) (by positivity)
  filter_upwards [hW', hV] with s h1 h2
  rw [dist_eq_norm] at h1 ⊢
  calc ‖V s - L‖ = ‖(V s - W s) + (W s - ℓ) + (ℓ - L)‖ := by ring_nf
    _ ≤ ‖V s - W s‖ + ‖W s - ℓ‖ + ‖ℓ - L‖ := norm_add₃_le
    _ < ε := by linarith

/-- `∫_{(0,A]} ‖f‖ → 0` as `A ↓ 0` for `f` integrable on `(0, ∞)`. -/
theorem tendsto_integral_Ioc_zero_norm {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun A : ℝ => ∫ y in Ioc 0 A, ‖f y‖) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ A : ℝ, ∫ y in Ioc 0 A, ‖f y‖ =
      ∫ y in Ioi (0 : ℝ), (Ioc 0 A).indicator (fun y => ‖f y‖) y := fun A => by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  simp_rw [key]
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := 𝓝[>] (0 : ℝ)) (F := fun A y => (Ioc 0 A).indicator (fun y => ‖f y‖) y)
    (f := fun _ => 0) (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · simpa using this
  · refine Eventually.of_forall fun A => ?_
    exact (hf.norm.1.indicator measurableSet_Ioc)
  · refine Eventually.of_forall fun A => Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)]
    exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) y
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy' : (0 : ℝ) < y := hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy'] with A hA
    simp [Set.indicator_of_notMem (show y ∉ Ioc 0 A from fun h => absurd h.2 (not_le.mpr hA.2))]

/-- `∫_{(B,∞)} ‖f‖ → 0` as `B → ∞` for `f` integrable on `(0, ∞)`. -/
theorem tendsto_integral_Ioi_norm {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun B : ℝ => ∫ y in Ioi B, ‖f y‖) atTop (𝓝 0) := by
  have key : ∀ B : ℝ, 0 ≤ B → ∫ y in Ioi B, ‖f y‖ =
      ∫ y in Ioi (0 : ℝ), (Ioi B).indicator (fun y => ‖f y‖) y := fun B hB => by
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hB)]
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := atTop) (F := fun B y => (Ioi B).indicator (fun y => ‖f y‖) y)
    (f := fun _ => 0) (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · simp only [integral_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
    exact (key B hB).symm
  · refine Eventually.of_forall fun B => ?_
    exact (hf.norm.1.indicator measurableSet_Ioi)
  · refine Eventually.of_forall fun B => Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)]
    exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) y
  · refine Eventually.of_forall fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y] with B hB
    simp [Set.indicator_of_notMem (show y ∉ Ioi B from fun h => absurd h (not_lt.mpr hB))]

/-- The tail integral differs from the window integral by the two end pieces. -/
theorem norm_integral_Ioi_sub_Ioc_le {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    ‖(∫ y in Ioi 0, f y) - ∫ y in Ioc A B, f y‖ ≤
      (∫ y in Ioc 0 A, ‖f y‖) + ∫ y in Ioi B, ‖f y‖ := by
  have h1 : Ioi (0 : ℝ) = Ioc 0 A ∪ (Ioc A B ∪ Ioi B) := by
    rw [Ioc_union_Ioi_eq_Ioi hAB, Ioc_union_Ioi_eq_Ioi hA.le]
  have hd1 : Disjoint (Ioc (0 : ℝ) A) (Ioc A B ∪ Ioi B) := by
    refine Set.disjoint_left.mpr fun y h h' => ?_
    rcases h' with h' | h'
    · exact absurd h.2 (not_le.mpr h'.1)
    · exact absurd (h.2.trans hAB) (not_le.mpr h')
  have hd2 : Disjoint (Ioc A B) (Ioi B) := by
    refine Set.disjoint_left.mpr fun y h h' => ?_
    exact absurd h.2 (not_le.mpr h')
  have hs1 : Ioc (0 : ℝ) A ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hs2 : Ioc A B ⊆ Ioi (0 : ℝ) := fun y h => hA.trans h.1
  have hs3 : Ioi B ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (hA.le.trans hAB)
  have hf1 := hf.mono_set hs1
  have hf2 := hf.mono_set hs2
  have hf3 := hf.mono_set hs3
  have e : (∫ y in Ioi 0, f y) =
      (∫ y in Ioc 0 A, f y) + ((∫ y in Ioc A B, f y) + ∫ y in Ioi B, f y) := by
    conv_lhs => rw [h1]
    rw [setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi) hf1 (hf2.union hf3),
      setIntegral_union hd2 measurableSet_Ioi hf2 hf3]
  have : (∫ y in Ioi 0, f y) - ∫ y in Ioc A B, f y =
      (∫ y in Ioc 0 A, f y) + ∫ y in Ioi B, f y := by rw [e]; ring
  rw [this]
  calc _ ≤ ‖∫ y in Ioc 0 A, f y‖ + ‖∫ y in Ioi B, f y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)


/-- **(T1-one-sided)** The Abelian limit on `Z > 0`:
`s^{-α} E[g_α(sZ); Z > 0] → C α ∫₀^∞ g_α(y) y^{-α-1} dy` as `s ↓ 0`, for `α ∈ (0,1) ∪ (1,2)`.
(No integrability hypothesis on `Z` is needed: it follows from the tail asymptotics.) -/
theorem abelian_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {α C : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α)) :
    Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) * ∫ ω in {ω | 0 < Z ω}, gAlpha α (s * Z ω) ∂P)
      (𝓝[>] 0)
      (𝓝 (((C * α : ℝ) : ℂ) * ∫ y in Ioi 0, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ))) := by
  obtain ⟨K, hK, hTail⟩ := exists_tail_bound P hα0 hup
  obtain ⟨Ms, hMs0, hsmall⟩ := abelian_small P Z hZ hα0 hα2 hα1 hK hTail
  obtain ⟨Ml, hMl0, hlarge⟩ := abelian_large P Z hZ hα1 hK hTail
  set pe : ℝ := if α < 1 then 1 - α else 2 - α with hpe
  set qe : ℝ := if α < 1 then -α else 1 - α with hqe
  have hp : 0 < pe := by rw [hpe]; split_ifs <;> linarith
  have hq : 0 < -qe := by
    rcases lt_or_gt_of_ne hα1 with h | h
    · simp [hqe, h]; linarith
    · simp [hqe, not_lt.mpr h.le]; linarith
  set f : ℝ → ℂ := fun y => gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ) with hf
  have hI : IntegrableOn f (Ioi 0) := integrableOn_gAlpha_rpow hα0 hα2 hα1
  have hmid_int := fun (s : ℝ) (hs : 0 < s) =>
    integrableOn_gAlpha_comp P Z hZ hα1 hK hTail hs
  refine tendsto_of_approx fun ε hε => ?_
  set ε' : ℝ := ε / (2 * (|C * α| + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hA_ev : ∀ᶠ A : ℝ in 𝓝[>] 0,
      0 < A ∧ Ms * A ^ pe ≤ ε / 2 ∧ ∫ y in Ioc 0 A, ‖f y‖ ≤ ε' := by
    have h1 : Tendsto (fun A : ℝ => Ms * A ^ pe) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const (0 : ℝ) pe (Or.inr hp.le)).tendsto.const_mul Ms)
      rw [Real.zero_rpow hp.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1.eventually (eventually_lt_nhds (half_pos hε)),
      (tendsto_integral_Ioc_zero_norm hI).eventually (eventually_lt_nhds hε'0)]
      with A hA h2 h3
    exact ⟨hA, h2.le, h3.le⟩
  obtain ⟨A, hA0, hAs, hA3⟩ := hA_ev.exists
  have hB_ev : ∀ᶠ B : ℝ in atTop,
      A < B ∧ Ml * B ^ qe ≤ ε / 2 ∧ ∫ y in Ioi B, ‖f y‖ ≤ ε' := by
    have h1 : Tendsto (fun B : ℝ => Ml * B ^ qe) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hq).const_mul Ml
      rw [mul_zero, neg_neg] at this
      exact this
    filter_upwards [eventually_gt_atTop A, h1.eventually (eventually_lt_nhds (half_pos hε)),
      (tendsto_integral_Ioi_norm hI).eventually (eventually_lt_nhds hε'0)]
      with B hB h2 h3
    exact ⟨hB, h2.le, h3.le⟩
  obtain ⟨B, hAB, hBl, hB3⟩ := hB_ev.exists
  refine ⟨fun s => ((s ^ (-α) : ℝ) : ℂ) *
      ∫ ω in {ω | A / s < Z ω ∧ Z ω ≤ B / s}, gAlpha α (s * Z ω) ∂P,
    ((C * α : ℝ) : ℂ) * ∫ y in Ioc A B, f y,
    abelian_middle P Z hZ hα0 hup hA0 hAB, ?_, ?_⟩
  · have h := norm_integral_Ioi_sub_Ioc_le hI hA0 hAB.le
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    calc |C * α| * ‖(∫ y in Ioi 0, f y) - ∫ y in Ioc A B, f y‖
        ≤ |C * α| * (ε' + ε') :=
          mul_le_mul_of_nonneg_left (h.trans (add_le_add hA3 hB3)) (abs_nonneg _)
      _ = ε * (|C * α| / (|C * α| + 1)) := by rw [hε']; field_simp; ring
      _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [div_le_one (by positivity)]; linarith
      _ = ε := mul_one ε
  · have hmem : Ioo (0 : ℝ) A ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hA0
    filter_upwards [hmem] with s hs
    have hs0 : 0 < s := hs.1
    have hsA : s ≤ A := hs.2.le
    have hsB : s ≤ B := hsA.trans hAB.le
    have hsplit := setIntegral_pos_split P Z hZ (fun ω => gAlpha α (s * Z ω)) (hmid_int s hs0)
      (a := A / s) (b := B / s) (by positivity) (div_le_div_of_nonneg_right hAB.le hs0.le)
    rw [hsplit]
    obtain hsm := hsmall A s hA0 hs0 hsA
    obtain hlg := hlarge B s (hA0.trans hAB) hs0 hsB
    set S1 := ∫ ω in {ω | 0 < Z ω ∧ Z ω ≤ A / s}, gAlpha α (s * Z ω) ∂P
    set S2 := ∫ ω in {ω | A / s < Z ω ∧ Z ω ≤ B / s}, gAlpha α (s * Z ω) ∂P
    set S3 := ∫ ω in {ω | B / s < Z ω}, gAlpha α (s * Z ω) ∂P
    have hsa : 0 < s ^ (-α) := Real.rpow_pos_of_pos hs0 _
    have hsa' : s ^ (-α) * s ^ α = 1 := by
      rw [← Real.rpow_add hs0]; simp
    have e : ((s ^ (-α) : ℝ) : ℂ) * (S1 + S2 + S3) - ((s ^ (-α) : ℝ) : ℂ) * S2 =
        ((s ^ (-α) : ℝ) : ℂ) * S1 + ((s ^ (-α) : ℝ) : ℂ) * S3 := by ring
    rw [e]
    calc _ ≤ ‖((s ^ (-α) : ℝ) : ℂ) * S1‖ + ‖((s ^ (-α) : ℝ) : ℂ) * S3‖ := norm_add_le _ _
      _ = s ^ (-α) * ‖S1‖ + s ^ (-α) * ‖S3‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsa.le]
      _ ≤ s ^ (-α) * (Ms * A ^ pe * s ^ α) + s ^ (-α) * (Ml * B ^ qe * s ^ α) :=
          add_le_add (mul_le_mul_of_nonneg_left hsm hsa.le) (mul_le_mul_of_nonneg_left hlg hsa.le)
      _ = Ms * A ^ pe + Ml * B ^ qe := by
          rw [show s ^ (-α) * (Ms * A ^ pe * s ^ α) = Ms * A ^ pe * (s ^ (-α) * s ^ α) by ring,
            show s ^ (-α) * (Ml * B ^ qe * s ^ α) = Ml * B ^ qe * (s ^ (-α) * s ^ α) by ring,
            hsa']
          ring
      _ ≤ ε := by linarith

end

end

end BipolarUniversality.StableFCLT
