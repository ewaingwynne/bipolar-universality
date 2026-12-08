module

public import Mathlib

/-!
# Persistence below a level for a centred downward skip-free walk (exponential martingale)

Let `ζ i` be independent identically distributed real random variables with `ζ i ≥ -1`,
`E ζ = 0` and `P(ζ > x) ≥ c₀ x^{-α}` for `x ≥ x₀`.  With `S_r = ζ 0 + ⋯ + ζ (r-1)`:

`∀ ε > 0, ∃ a > 0, ∃ n₀, ∀ n ≥ n₀, P(∀ r ≤ n, -a n^{1/α} ≤ S_r) ≤ ε`   (`stay_prob_small`).

Proof (no hitting-time theorem, no local limit theorem, no stable limit): for `u > 0` and
`L = E e^{-u ζ}` the process `M_j = e^{-u S_j} / L^j` is a martingale, and the process stopped at the
first time `S` goes below `-m` has expectation `1` (`integral_stopMart`; the walk overshoots `-m` by at
most `1`).  Because `E ζ = 0` and `P(ζ ≥ 2/u) ≥ c₀ (u/2)^α`, `L ≥ 1 + c₁ u^α`
(`lam_lower`); with `u^α ≍ 1/n` this makes the stopped martingale small on the event of never going
below `-m`, whence `P(stay) ≤ 2 u (m + 1)` (`stay_prob_le_aux`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BipolarUniversality.WalkFluct

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The partial sum `ζ 0 + ⋯ + ζ (j-1)`. -/
@[expose] def psum (ζ : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range j, ζ i ω

/-- The exponential martingale `e^{-u S_j} / L^j`. -/
@[expose] def expMart (ζ : ℕ → Ω → ℝ) (u L : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-u * psum ζ j ω) / L ^ j

/-- The walk has stayed `≥ -m` up to time `j`. -/
@[expose] def Stay (ζ : ℕ → Ω → ℝ) (m : ℝ) (j : ℕ) (ω : Ω) : Prop := ∀ r ≤ j, -m ≤ psum ζ r ω

open Classical in
/-- The exponential martingale stopped when the walk first goes below `-m`. -/
@[expose] def stopMart (ζ : ℕ → Ω → ℝ) (u L m : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | j + 1 => fun ω => stopMart ζ u L m j ω +
      if Stay ζ m j ω then expMart ζ u L (j + 1) ω - expMart ζ u L j ω else 0

section Pathwise

variable {ζ : ℕ → Ω → ℝ} {u L m : ℝ} {ω : Ω}

theorem psum_succ (j : ℕ) : psum ζ (j + 1) ω = psum ζ j ω + ζ j ω := Finset.sum_range_succ _ _

theorem psum_zero : psum ζ 0 ω = 0 := by simp [psum]

theorem stay_succ_iff (j : ℕ) :
    Stay ζ m (j + 1) ω ↔ Stay ζ m j ω ∧ -m ≤ psum ζ (j + 1) ω := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ r hr
    rcases Nat.lt_or_ge r (j + 1) with h | h
    · exact h1 r (by omega)
    · have : r = j + 1 := by omega
      subst this
      exact h2

theorem expMart_succ (j : ℕ) :
    expMart ζ u L (j + 1) ω = expMart ζ u L j ω * (Real.exp (-u * ζ j ω) / L) := by
  unfold expMart
  rw [psum_succ, mul_add, Real.exp_add, pow_succ, div_mul_div_comm]

open Classical in
theorem stopMart_succ (j : ℕ) :
    stopMart ζ u L m (j + 1) ω = stopMart ζ u L m j ω +
      if Stay ζ m j ω then expMart ζ u L (j + 1) ω - expMart ζ u L j ω else 0 := rfl

theorem psum_ge (hge : ∀ i, -1 ≤ ζ i ω) (j : ℕ) : -(j : ℝ) ≤ psum ζ j ω := by
  induction j with
  | zero => simp [psum_zero]
  | succ j ih =>
    rw [psum_succ]
    push_cast
    linarith [hge j]

theorem stopMart_spec (hu : 0 ≤ u) (hL : 1 ≤ L) (hm : 0 ≤ m) (hge : ∀ i, -1 ≤ ζ i ω) :
    ∀ j, (Stay ζ m j ω → stopMart ζ u L m j ω = expMart ζ u L j ω) ∧
      (¬ Stay ζ m j ω → stopMart ζ u L m j ω ≤ Real.exp (u * (m + 1))) ∧
      0 ≤ stopMart ζ u L m j ω := by
  have hL0 : 0 < L := by linarith
  intro j
  induction j with
  | zero =>
    have hs : Stay ζ m 0 ω := by
      intro r hr
      have : r = 0 := by omega
      subst this
      simp [psum_zero, hm]
    refine ⟨fun _ => ?_, fun h => absurd hs h, ?_⟩
    · simp [stopMart, expMart, psum_zero]
    · simp [stopMart]
  | succ j ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hs : Stay ζ m j ω
    · have hz : stopMart ζ u L m (j + 1) ω = expMart ζ u L (j + 1) ω := by
        rw [stopMart_succ, ih1 hs]
        simp only [hs, ite_true]
        ring
      have hM0 : 0 ≤ expMart ζ u L (j + 1) ω := by unfold expMart; positivity
      refine ⟨fun _ => hz, fun hn => ?_, by rw [hz]; exact hM0⟩
      rw [hz]
      have hlt : psum ζ (j + 1) ω < -m := by
        by_contra hcon
        exact hn ((stay_succ_iff j).2 ⟨hs, not_lt.mp hcon⟩)
      have hge' : -m - 1 ≤ psum ζ (j + 1) ω := by
        rw [psum_succ]
        linarith [hs j le_rfl, hge j]
      unfold expMart
      calc Real.exp (-u * psum ζ (j + 1) ω) / L ^ (j + 1)
          ≤ Real.exp (-u * psum ζ (j + 1) ω) :=
            div_le_self (Real.exp_pos _).le (one_le_pow₀ hL)
        _ ≤ Real.exp (u * (m + 1)) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    · have hn : ¬ Stay ζ m (j + 1) ω := fun h => hs ((stay_succ_iff j).1 h).1
      have hz : stopMart ζ u L m (j + 1) ω = stopMart ζ u L m j ω := by
        rw [stopMart_succ]
        simp only [hs, ite_false, add_zero]
      exact ⟨fun h => absurd h hn, fun _ => by rw [hz]; exact ih2 hs, by rw [hz]; exact ih3⟩

theorem stopMart_bounds (hu : 0 ≤ u) (hL : 1 ≤ L) (hm : 0 ≤ m) (hge : ∀ i, -1 ≤ ζ i ω) (j : ℕ) :
    0 ≤ stopMart ζ u L m j ω ∧
      stopMart ζ u L m j ω ≤ Real.exp (u * (m + 1)) + Real.exp (u * j) := by
  obtain ⟨h1, h2, h3⟩ := stopMart_spec hu hL hm hge j
  refine ⟨h3, ?_⟩
  by_cases hs : Stay ζ m j ω
  · rw [h1 hs]
    unfold expMart
    have : Real.exp (-u * psum ζ j ω) / L ^ j ≤ Real.exp (u * j) := by
      calc Real.exp (-u * psum ζ j ω) / L ^ j ≤ Real.exp (-u * psum ζ j ω) :=
            div_le_self (Real.exp_pos _).le (one_le_pow₀ hL)
        _ ≤ Real.exp (u * j) := by
            apply Real.exp_le_exp.mpr
            nlinarith [psum_ge hge j]
    linarith [Real.exp_pos (u * (m + 1))]
  · linarith [h2 hs, Real.exp_pos (u * j)]

end Pathwise


section Prob

variable {P : Measure Ω} {ζ : ℕ → Ω → ℝ} {u L m : ℝ}

/-- The `σ`-algebra of the first `j` variables. -/
abbrev pastSigma (ζ : ℕ → Ω → ℝ) (j : ℕ) : MeasurableSpace Ω :=
  ⨆ q ∈ (Set.Iio j : Set ℕ), MeasurableSpace.comap (ζ q) inferInstance

theorem measurable_psum (hmeas : ∀ i, Measurable (ζ i)) (j : ℕ) : Measurable (psum ζ j) :=
  Finset.measurable_fun_sum _ fun i _ => hmeas i

theorem measurableSet_stay (hmeas : ∀ i, Measurable (ζ i)) (m : ℝ) (j : ℕ) :
    MeasurableSet {ω | Stay ζ m j ω} := by
  have : {ω | Stay ζ m j ω} = ⋂ r ∈ Finset.range (j + 1), {ω | -m ≤ psum ζ r ω} := by
    ext ω
    simp [Stay]
  rw [this]
  exact Finset.measurableSet_biInter _ fun r _ =>
    measurableSet_le measurable_const (measurable_psum hmeas r)

theorem measurable_expMart (hmeas : ∀ i, Measurable (ζ i)) (u L : ℝ) (j : ℕ) :
    Measurable (expMart ζ u L j) :=
  (Real.measurable_exp.comp (measurable_const.mul (measurable_psum hmeas j))).div_const _

open Classical in
theorem measurable_stopMart (hmeas : ∀ i, Measurable (ζ i)) (u L m : ℝ) (j : ℕ) :
    Measurable (stopMart ζ u L m j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    refine ih.add (Measurable.ite (measurableSet_stay hmeas m j) ?_ measurable_const)
    exact (measurable_expMart hmeas u L (j + 1)).sub (measurable_expMart hmeas u L j)

theorem indep_past (hmeas : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P) (j : ℕ) :
    Indep (pastSigma ζ j) (MeasurableSpace.comap (ζ j) inferInstance) P := by
  have h := indep_iSup_of_disjoint (fun l ↦ (hmeas l).comap_le) hind.iIndep
    (S := Set.Iio j) (T := {j}) (Set.disjoint_singleton_right.mpr (by simp))
  refine indep_of_indep_of_le_right h ?_
  exact le_iSup₂ (f := fun q (_ : q ∈ ({j} : Set ℕ)) => MeasurableSpace.comap (ζ q) inferInstance)
    j rfl

theorem measurable_past_psum (hmeas : ∀ i, Measurable (ζ i)) {j l : ℕ} (hl : l ≤ j) :
    Measurable[pastSigma ζ j] (psum ζ l) := by
  refine Finset.measurable_fun_sum _ fun q hq => ?_
  have hq' : q < j := lt_of_lt_of_le (Finset.mem_range.1 hq) hl
  exact (comap_measurable (ζ q)).mono (le_iSup₂ (f := fun q (_ : q ∈ (Set.Iio j : Set ℕ)) =>
    MeasurableSpace.comap (ζ q) inferInstance) q hq') le_rfl

open Classical in
theorem measurable_weight_past (hmeas : ∀ i, Measurable (ζ i)) (u L m : ℝ) (j : ℕ) :
    Measurable[pastSigma ζ j]
      (fun ω => if Stay ζ m j ω then expMart ζ u L j ω else 0) := by
  have hS : MeasurableSet[pastSigma ζ j] {ω | Stay ζ m j ω} := by
    have : {ω | Stay ζ m j ω} = ⋂ r ∈ Finset.range (j + 1), {ω | -m ≤ psum ζ r ω} := by
      ext ω
      simp [Stay]
    rw [this]
    refine Finset.measurableSet_biInter _ fun r hr => ?_
    exact measurableSet_le measurable_const
      (measurable_past_psum hmeas (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  refine Measurable.ite hS ?_ measurable_const
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_past_psum hmeas le_rfl))).div_const _


variable [IsProbabilityMeasure P]

theorem integrable_stopMart (hmeas : ∀ i, Measurable (ζ i)) (hge : ∀ i ω, -1 ≤ ζ i ω)
    (hu : 0 ≤ u) (hL : 1 ≤ L) (hm : 0 ≤ m) (j : ℕ) : Integrable (stopMart ζ u L m j) P := by
  refine Integrable.of_bound (measurable_stopMart hmeas u L m j).aestronglyMeasurable
    (Real.exp (u * (m + 1)) + Real.exp (u * j)) (Filter.Eventually.of_forall fun ω => ?_)
  obtain ⟨h1, h2⟩ := stopMart_bounds hu hL hm (fun i => hge i ω) j
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2

theorem integral_stopMart (hmeas : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hid : ∀ i, IdentDistrib (ζ i) (ζ 0) P P) (hge : ∀ i ω, -1 ≤ ζ i ω)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (hL : 1 ≤ L) (hLint : L = ∫ ω, Real.exp (-u * ζ 0 ω) ∂P) :
    ∀ j, ∫ ω, stopMart ζ u L m j ω ∂P = 1 := by
  classical
  have hL0 : 0 < L := by linarith
  intro j
  induction j with
  | zero => simp [stopMart]
  | succ j ih =>
    set w : Ω → ℝ := fun ω => if Stay ζ m j ω then expMart ζ u L j ω else 0 with hw
    set g : ℝ → ℝ := fun x => Real.exp (-u * x) / L - 1 with hg
    have hgm : Measurable g := ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).div_const _).sub measurable_const
    have hstep : ∀ ω, stopMart ζ u L m (j + 1) ω = stopMart ζ u L m j ω + w ω * g (ζ j ω) := by
      intro ω
      rw [stopMart_succ]
      by_cases hs : Stay ζ m j ω
      · simp only [hs, ite_true, hw, hg, expMart_succ]
        ring
      · simp [hs, hw]
    have hint1 := integrable_stopMart hmeas hge hu hL hm (j + 1) (P := P)
    have hint0 := integrable_stopMart hmeas hge hu hL hm j (P := P)
    have hwg : Integrable (fun ω => w ω * g (ζ j ω)) P := by
      refine (hint1.sub hint0).congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, hstep ω]
      ring
    have hwm : Measurable[pastSigma ζ j] w := measurable_weight_past hmeas u L m j
    have hindep : IndepFun w (ζ j) P := by
      refine (IndepFun_iff_Indep _ _ _).2 ?_
      exact indep_of_indep_of_le_left (indep_past hmeas hind j) hwm.comap_le
    have hindg : IndepFun w (fun ω => g (ζ j ω)) P := hindep.comp measurable_id hgm
    have hwmeas : Measurable w := hwm.mono (iSup₂_le fun q _ => (hmeas q).comap_le) le_rfl
    have hgmean : ∫ ω, g (ζ j ω) ∂P = 0 := by
      have hge' : ∀ ω, -1 ≤ ζ j ω := hge j
      have hexp : Integrable (fun ω => Real.exp (-u * ζ j ω)) P := by
        refine Integrable.of_bound ((Real.measurable_exp.comp
          (measurable_const.mul (hmeas j))).aestronglyMeasurable) (Real.exp u)
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        nlinarith [hge' ω]
      have h1 : ∫ ω, Real.exp (-u * ζ j ω) ∂P = L := by
        rw [hLint]
        have hfm : Measurable (fun x : ℝ => Real.exp (-u * x)) :=
          Real.measurable_exp.comp (measurable_const.mul measurable_id)
        exact (IdentDistrib.comp (hid j) hfm).integral_eq
      simp only [hg]
      rw [integral_sub (hexp.div_const _) (integrable_const _), integral_div, h1]
      simp [div_self hL0.ne']
    have hmul : ∫ ω, w ω * g (ζ j ω) ∂P = 0 := by
      rw [hindg.integral_fun_mul_eq_mul_integral hwmeas.aestronglyMeasurable
        (hgm.comp (hmeas j)).aestronglyMeasurable, hgmean, mul_zero]
    calc ∫ ω, stopMart ζ u L m (j + 1) ω ∂P
        = ∫ ω, (stopMart ζ u L m j ω + w ω * g (ζ j ω)) ∂P := by simp only [hstep]
      _ = ∫ ω, stopMart ζ u L m j ω ∂P + ∫ ω, w ω * g (ζ j ω) ∂P := integral_add hint0 hwg
      _ = 1 := by rw [ih, hmul, add_zero]


theorem integrable_exp_neg (hmeas0 : Measurable (ζ 0)) (hge0 : ∀ ω, -1 ≤ ζ 0 ω) (hu : 0 ≤ u) :
    Integrable (fun ω => Real.exp (-u * ζ 0 ω)) P := by
  refine Integrable.of_bound ((Real.measurable_exp.comp
    (measurable_const.mul hmeas0)).aestronglyMeasurable) (Real.exp u)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith [hge0 ω]

/-- `E e^{-u ζ} ≥ 1 + P(ζ ≥ 2/u)` for a centred `ζ ≥ -1`. -/
theorem lam_lower (hmeas0 : Measurable (ζ 0)) (hge0 : ∀ ω, -1 ≤ ζ 0 ω)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0) (hu : 0 < u) :
    P.real {ω | 2 / u ≤ ζ 0 ω} + 1 ≤ ∫ ω, Real.exp (-u * ζ 0 ω) ∂P := by
  have hexp := integrable_exp_neg (P := P) hmeas0 hge0 hu.le
  have hS : MeasurableSet {ω | 2 / u ≤ ζ 0 ω} := measurableSet_le measurable_const hmeas0
  have hI1 : Integrable (fun ω => Real.exp (-u * ζ 0 ω) - 1) P := hexp.sub (integrable_const _)
  have hI : Integrable (fun ω => Real.exp (-u * ζ 0 ω) - 1 + u * ζ 0 ω) P :=
    hI1.add (hint.const_mul u)
  have heq : ∫ ω, (Real.exp (-u * ζ 0 ω) - 1 + u * ζ 0 ω) ∂P =
      (∫ ω, Real.exp (-u * ζ 0 ω) ∂P) - 1 := by
    rw [integral_add hI1 (hint.const_mul u), integral_sub hexp (integrable_const _),
      integral_const_mul, hmean]
    simp
  have hind : Integrable ({ω | 2 / u ≤ ζ 0 ω}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS
  have hle : ∫ ω, {ω | 2 / u ≤ ζ 0 ω}.indicator (fun _ => (1 : ℝ)) ω ∂P ≤
      ∫ ω, (Real.exp (-u * ζ 0 ω) - 1 + u * ζ 0 ω) ∂P := by
    refine integral_mono hind hI fun ω => ?_
    by_cases h : 2 / u ≤ ζ 0 ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | 2 / u ≤ ζ 0 ω} from h)]
      have h2 : 2 ≤ u * ζ 0 ω := by
        have := mul_le_mul_of_nonneg_left h hu.le
        rwa [mul_div_cancel₀ _ hu.ne'] at this
      linarith [Real.exp_pos (-u * ζ 0 ω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | 2 / u ≤ ζ 0 ω} from h)]
      have := Real.add_one_le_exp (-u * ζ 0 ω)
      nlinarith
  rw [integral_indicator_const _ hS, heq] at hle
  simp only [smul_eq_mul, mul_one] at hle
  linarith

theorem stay_prob_le_aux (hmeas : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hid : ∀ i, IdentDistrib (ζ i) (ζ 0) P P) (hge : ∀ i ω, -1 ≤ ζ i ω)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0) {u m : ℝ} (hu : 0 < u) (hm : 0 ≤ m)
    {n : ℕ} (hL : 2 ≤ (∫ ω, Real.exp (-u * ζ 0 ω) ∂P) ^ n) :
    P.real {ω | Stay ζ m n ω} ≤ 2 * (u * (m + 1)) := by
  classical
  set L : ℝ := ∫ ω, Real.exp (-u * ζ 0 ω) ∂P with hLdef
  have hLge : 1 ≤ L := by
    have := lam_lower (P := P) (hmeas 0) (hge 0) hint hmean hu
    have h0 := measureReal_nonneg (μ := P) (s := {ω | 2 / u ≤ ζ 0 ω})
    linarith
  have hL0 : 0 < L := by linarith
  have hE := integral_stopMart hmeas hind hid hge hu.le hm hLge hLdef n
  set s : Set Ω := {ω | Stay ζ m n ω} with hs
  have hSm : MeasurableSet s := measurableSet_stay hmeas m n
  set c1 : ℝ := Real.exp (u * m) / L ^ n with hc1
  set c2 : ℝ := Real.exp (u * (m + 1)) with hc2
  have hLn : 0 < L ^ n := by positivity
  have hc1le : c1 ≤ c2 / 2 := by
    have h1 : Real.exp (u * m) ≤ c2 := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : c1 ≤ Real.exp (u * m) / 2 := by
      rw [hc1, div_le_div_iff₀ hLn (by norm_num)]
      nlinarith [Real.exp_pos (u * m)]
    linarith
  have hpt : ∀ ω, stopMart ζ u L m n ω ≤ c2 - (c2 - c1) * s.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    obtain ⟨h1, h2, _⟩ := stopMart_spec hu.le hLge hm (fun i => hge i ω) n
    by_cases h : Stay ζ m n ω
    · rw [Set.indicator_of_mem (show ω ∈ s from h), h1 h]
      have hps : -m ≤ psum ζ n ω := h n le_rfl
      unfold expMart
      have : Real.exp (-u * psum ζ n ω) ≤ Real.exp (u * m) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have := div_le_div_of_nonneg_right this hLn.le
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ s from h)]
      have := h2 h
      linarith
  have hindint : Integrable (s.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hbd := integral_mono (integrable_stopMart (P := P) hmeas hge hu.le hLge hm n)
    ((integrable_const c2).sub (hindint.const_mul (c2 - c1))) hpt
  simp only [Pi.sub_apply] at hbd
  rw [hE, integral_sub (integrable_const _) (hindint.const_mul _), integral_const_mul,
    integral_indicator_const _ hSm] at hbd
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hbd
  set p : ℝ := P.real s with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hc2pos : 0 < c2 := Real.exp_pos _
  -- (c2 / 2) p ≤ (c2 - c1) p ≤ c2 - 1
  have h3 : c2 / 2 * p ≤ c2 - 1 := by nlinarith
  have ht : (1 - u * (m + 1)) * c2 ≤ 1 := by
    have h := Real.add_one_le_exp (-(u * (m + 1)))
    have h' : Real.exp (-(u * (m + 1))) * c2 = 1 := by
      rw [hc2, ← Real.exp_add]; simp
    nlinarith
  have : p ≤ 2 * (u * (m + 1)) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  exact this


theorem tail_at (hmeas0 : Measurable (ζ 0)) {α c0 x0 : ℝ}
    (htail : ∀ x : ℝ, x0 ≤ x → c0 * x ^ (-α) ≤ P.real {ω | x < ζ 0 ω}) (hc0 : 0 ≤ c0)
    {u : ℝ} (hu : 0 < u) (hux : x0 ≤ 2 / u) :
    c0 * (2 : ℝ) ^ (-α) * u ^ α ≤ P.real {ω | 2 / u ≤ ζ 0 ω} := by
  have h1 := htail (2 / u) hux
  have h2 : P.real {ω | 2 / u < ζ 0 ω} ≤ P.real {ω | 2 / u ≤ ζ 0 ω} :=
    measureReal_mono fun ω (h : 2 / u < ζ 0 ω) => (le_of_lt h : 2 / u ≤ ζ 0 ω)
  have h3 : (2 / u) ^ (-α) = (2 : ℝ) ^ (-α) * u ^ α := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hu.le), Real.inv_rpow hu.le,
      Real.rpow_neg hu.le, inv_inv]
  rw [h3] at h1
  linarith

/-- **Persistence below a level at the scale `n^{1/α}`.** -/
theorem stay_prob_small (hmeas : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hid : ∀ i, IdentDistrib (ζ i) (ζ 0) P P) (hge : ∀ i ω, -1 ≤ ζ i ω)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0)
    {α c0 x0 : ℝ} (hα : 0 < α) (hc0 : 0 < c0) (hx0 : 0 < x0)
    (htail : ∀ x : ℝ, x0 ≤ x → c0 * x ^ (-α) ≤ P.real {ω | x < ζ 0 ω}) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      P.real {ω | ∀ r ≤ n, -(a * (n : ℝ) ^ (1 / α)) ≤ psum ζ r ω} ≤ ε := by
  set c1 : ℝ := c0 * (2 : ℝ) ^ (-α) with hc1
  have hc1pos : 0 < c1 := by positivity
  set κ : ℝ := (1 / c1) ^ (1 / α) with hκ
  have hκpos : 0 < κ := by positivity
  have hκα : κ ^ α = 1 / c1 := by
    rw [hκ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  set δ : ℝ := min (ε / (4 * κ)) (2 / (x0 * κ)) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / α)) < δ ∧ 1 ≤ n := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact (h1.eventually (gt_mem_nhds hδpos)).and (eventually_ge_atTop 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨ε / (4 * κ), by positivity, n₀, fun n hn => ?_⟩
  obtain ⟨hnδ, hn1⟩ := hn₀ n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set v : ℝ := (n : ℝ) ^ (-(1 / α)) with hv
  have hvpos : 0 < v := Real.rpow_pos_of_pos hnpos _
  set u : ℝ := κ * v with hu
  have hupos : 0 < u := by positivity
  have hvα : v ^ α = 1 / n := by
    rw [hv, ← Real.rpow_mul hnpos.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
    simp
  have huα : u ^ α = 1 / (c1 * n) := by
    rw [hu, Real.mul_rpow hκpos.le hvpos.le, hκα, hvα]
    field_simp
  have hu2 : u ≤ 2 / x0 := by
    have : v ≤ 2 / (x0 * κ) := le_trans hnδ.le (min_le_right _ _)
    rw [hu, le_div_iff₀ hx0]
    calc κ * v * x0 = (v * (x0 * κ)) := by ring
      _ ≤ 2 / (x0 * κ) * (x0 * κ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 := by field_simp
  have hux : x0 ≤ 2 / u := by
    rw [le_div_iff₀ hupos]
    calc x0 * u ≤ x0 * (2 / x0) := mul_le_mul_of_nonneg_left hu2 hx0.le
      _ = 2 := by field_simp
  -- lower bound of the Laplace transform
  have hLlow := lam_lower (P := P) (hmeas 0) (hge 0) hint hmean hupos
  have hT := tail_at (P := P) (hmeas 0) htail hc0.le hupos hux
  have hLge : 1 + 1 / (n : ℝ) ≤ ∫ ω, Real.exp (-u * ζ 0 ω) ∂P := by
    have : c1 * u ^ α = 1 / n := by
      rw [huα]; field_simp
    rw [hc1] at this
    linarith
  have hLn : 2 ≤ (∫ ω, Real.exp (-u * ζ 0 ω) ∂P) ^ n := by
    have hb : (1 + 1 / (n : ℝ)) ^ n ≤ (∫ ω, Real.exp (-u * ζ 0 ω) ∂P) ^ n :=
      pow_le_pow_left₀ (by positivity) hLge n
    have hbern : 1 + (n : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ n :=
      one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / n := by positivity
                             linarith) n
    have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    linarith
  set m : ℝ := ε / (4 * κ) * (n : ℝ) ^ (1 / α) with hm
  have hm0 : 0 ≤ m := by positivity
  have hmain := stay_prob_le_aux (P := P) hmeas hind hid hge hint hmean hupos hm0 hLn
  have hum : u * m = ε / 4 := by
    rw [hu, hm, hv, Real.rpow_neg hnpos.le]
    have : (n : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
    field_simp
  have hu1 : u ≤ ε / 4 := by
    have : v ≤ ε / (4 * κ) := le_trans hnδ.le (min_le_left _ _)
    rw [hu]
    calc κ * v ≤ κ * (ε / (4 * κ)) := mul_le_mul_of_nonneg_left this hκpos.le
      _ = ε / 4 := by field_simp
  have hset : {ω | ∀ r ≤ n, -(ε / (4 * κ) * (n : ℝ) ^ (1 / α)) ≤ psum ζ r ω} =
      {ω | Stay ζ m n ω} := rfl
  rw [hset]
  calc P.real {ω | Stay ζ m n ω} ≤ 2 * (u * (m + 1)) := hmain
    _ = 2 * (u * m + u) := by ring
    _ ≤ ε := by rw [hum]; linarith

end Prob

end BipolarUniversality.WalkFluct
