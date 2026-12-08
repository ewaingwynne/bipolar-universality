module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatFcltPort
public import BipolarUniversality.Internal.Section7.HatBrownianTail
public import BipolarUniversality.Internal.Section7.HatBrownianSmall
public import BipolarUniversality.Internal.Section7.HatPairLaw
public import BipolarUniversality.Internal.Section7.StepWalkTails
public import BipolarUniversality.Internal.Params.Rho

/-!
# Section 7: Lemma 7.4, the edge count (7.12) of the hat cell

`paper.txt:L4880-4895`.  For `μ` with `IsQuadrantLaw W 0 μ` and `r ≥ 1`, `τ̂_r^R = hatTauR r ζ = k + 1` and the
hat map `M̂(r) = stageN ζ k` has `k + 1` present edges (`presentCount_stageN`), so (7.12) is the two-sided
tightness `∀ ε ∃ A ∀ r, μ(A⁻¹ r² ≤ τ̂_r^R ≤ A r²) ≥ 1 - ε`.

Route.  The sealed conditioned FCLT `lemma_3_11` is transferred to closed events by the portmanteau theorem
(`HatFcltPort`):

* upper tail: `{τ̂_r > ⌊A r²⌋} ⊆ {R̂ stays > -r up to ⌊A r²⌋}` (`R̂` is skip-free downwards), a closed event of the
  rescaled walk; the limit second coordinate is `ρ A_t + sqrt (1 - ρ²) B_t ≤ sqrt (1 - ρ²) B_t` (as `ρ < 0`), and
  `P(B ≥ -c on [0, A]) ≤ C / sqrt A` by the reflection principle (`HatBrownianTail`);
* lower tail: `{τ̂_r ≤ ⌊a r²⌋}` is contained in the closed event "`R̂` reaches `-r`" on `[0, a]`, whose limit
  probability tends to `0` as `a → 0` by continuity of the limit at `0` (`HatBrownianSmall`);
* the finitely many small `r` are handled by almost sure finiteness of `τ̂_r^R` (`exists_hit_of_good`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Brownian
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218
  BipolarBusemann.Internal.LocalLimit

theorem hatTauR_eq_tauS (r : ℕ) (hr : 1 ≤ r) (ζ : ℕ → Step) : hatTauR r ζ = tauS r ζ := by
  rw [← tauR_hatExt r hr, tauR_eq_tauS, twoToOne_hatExt]

theorem hatTauR_gt_iff (r : ℕ) (ζ : ℕ → Step) (m : ℕ) :
    (m : ℕ∞) < hatTauR r ζ ↔ ∀ j, j ≤ m → (ZwalkN ζ j).2 ≠ -(r : ℤ) := by
  unfold hatTauR
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top m), le_iInf₂_iff]
  constructor
  · intro h j hj hjr
    have := h j hjr
    have : (m : ℕ∞) + 1 ≤ j := this
    have h2 : m + 1 ≤ j := by exact_mod_cast this
    omega
  · intro h n hn
    have : m < n := by
      by_contra hc
      exact h n (by omega) hn
    exact_mod_cast this

theorem hat_R_gt_of_lt (r : ℕ) (hr : 1 ≤ r) {ζ : ℕ → Step} {m : ℕ} (h : (m : ℕ∞) < hatTauR r ζ) :
    ∀ j, j ≤ m → -(r : ℤ) < (ZwalkN ζ j).2 := by
  have hne := (hatTauR_gt_iff r ζ m).1 h
  intro j
  induction j with
  | zero => intro _; simp [ZwalkN]; omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := Internal.Quadrant.R_succ_ge ζ j
    have h3 := hne (j + 1) hj
    omega

theorem hat_sigmaR_pos (W : Weights) : 0 < W.sigmaR := BipolarBusemann.Internal.Walk.sigmaR_pos W

theorem diffusiveWalk_snd (W : Weights) (n : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) :
    (diffusiveWalk W.sigmaL W.sigmaR n ζ t).2 =
      ((ZwalkN ζ ⌊(n : ℝ≥0) * t⌋₊).2 : ℝ) / (W.sigmaR * Real.sqrt n) := rfl

theorem hat_upper_sub (W : Weights) (r : ℕ) (hr : 1 ≤ r) {A : ℝ} (hA : 0 ≤ A) :
    {ζ : ℕ → Step | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hatTauR r ζ} ⊆
      {ζ | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
          (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ) : HatPathSp) ∈
            hatLowerGE (Set.Icc 0 A.toNNReal) (-(1 / W.sigmaR))} := by
  intro ζ hζ t ht
  have hpos := hat_sigmaR_pos W
  have hj : ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊ ≤ ⌊A * (r : ℝ) ^ 2⌋₊ := by
    apply Nat.le_floor
    have h1' : ((⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) ≤ ((r ^ 2 : ℕ) : ℝ≥0) * t := Nat.floor_le bot_le
    have h1 : (⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊ : ℝ) ≤ (((r ^ 2 : ℕ) : ℝ≥0) * t : ℝ≥0) := by exact_mod_cast h1'
    have h2 : (t : ℝ) ≤ A := by
      have := ht.2
      have h3 : (t : ℝ) ≤ (A.toNNReal : ℝ) := by exact_mod_cast this
      rwa [Real.coe_toNNReal _ hA] at h3
    push_cast at h1 ⊢
    nlinarith [sq_nonneg (r : ℝ)]
  have hR := hat_R_gt_of_lt r hr hζ _ hj
  show -(1 / W.sigmaR) ≤ (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ t).2
  rw [diffusiveWalk_snd]
  have hs : Real.sqrt ((r ^ 2 : ℕ) : ℝ) = r := by
    push_cast; exact Real.sqrt_sq (by positivity)
  rw [hs]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have : -(r : ℝ) ≤ ((ZwalkN ζ ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊).2 : ℝ) := by exact_mod_cast hR.le
  rw [le_div_iff₀ (by positivity)]
  have e : -(1 / W.sigmaR) * (W.sigmaR * r) = -(r : ℝ) := by field_simp
  rw [e]; exact this

theorem hat_lower_sub (W : Weights) (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    {ζ : ℕ → Step | hatTauR r ζ ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ⊆
      {ζ | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
          (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ) : HatPathSp) ∈
            hatReachLE (Set.Icc 0 a.toNNReal) (-(1 / W.sigmaR))} := by
  intro ζ hζ η hη
  have hpos := hat_sigmaR_pos W
  have hnot : ¬ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hatTauR r ζ := not_lt.2 hζ
  rw [hatTauR_gt_iff] at hnot
  push Not at hnot
  obtain ⟨j, hjm, hjr⟩ := hnot
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn0 : ((r ^ 2 : ℕ) : ℝ≥0) ≠ 0 := by
    have : (r ^ 2 : ℕ) ≠ 0 := by positivity
    exact_mod_cast this
  have hfl : ⌊((r ^ 2 : ℕ) : ℝ≥0) * ((j : ℝ≥0) / ((r ^ 2 : ℕ) : ℝ≥0))⌋₊ = j := by
    rw [mul_div_cancel₀ _ hn0]; exact Nat.floor_natCast j
  refine ⟨(j : ℝ≥0) / ((r ^ 2 : ℕ) : ℝ≥0), ⟨bot_le, ?_⟩, ?_⟩
  · have hjle : (j : ℝ) ≤ a * (r : ℝ) ^ 2 :=
      (Nat.cast_le.2 hjm).trans (Nat.floor_le (by positivity))
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    exact hjle
  · show (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ _).2 ≤ _
    rw [diffusiveWalk_snd, hfl, hjr]
    have hs : Real.sqrt ((r ^ 2 : ℕ) : ℝ) = r := by
      push_cast; exact Real.sqrt_sq (by positivity)
    rw [hs]
    have : ((-(r : ℤ) : ℤ) : ℝ) / (W.sigmaR * r) = -(1 / W.sigmaR) := by
      push_cast; field_simp
    rw [this]; linarith

theorem hat_upper_tail (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → 1 ≤ r →
      μ.real {ζ | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hatTauR r ζ} ≤ ε := by
  have := quadLaw_isProb W hμ
  obtain ⟨h1, h0⟩ := BipolarUniversality.Params.rho_mem_Ioo W
  have hpos := hat_sigmaR_pos W
  have hs : 0 < Real.sqrt (1 - W.rho ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set K : ℝ := 1 / W.sigmaR / Real.sqrt (1 - W.rho ^ 2) + 1 with hK
  have hKpos : 0 < K := by positivity
  set A : ℝ := max 1 ((4 * K / ε) ^ 2) with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA1, ?_⟩
  have hbound : w4Measure.real {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath W.rho w4B ω) : HatPathSp) ∈
          hatLowerGE (Set.Icc 0 A.toNNReal) (-(1 / W.sigmaR))} ≤ ε / 2 := by
    have h := hat_w4_lowerGE_le (ρ := W.rho) h0.le (by nlinarith) (c := 1 / W.sigmaR) (by positivity)
      (A := A.toNNReal) (by simpa using hA0)
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h
    refine le_trans h2 ?_
    rw [Real.coe_toNNReal _ hA0.le]
    have hsq : 4 * K / ε ≤ Real.sqrt A := by
      rw [show 4 * K / ε = Real.sqrt ((4 * K / ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    have hsq2 : Real.sqrt A ≤ Real.sqrt (2 * Real.pi * A) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hS : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
    have : (Real.sqrt (2 * Real.pi * A))⁻¹ ≤ ε / (4 * K) := by
      calc (Real.sqrt (2 * Real.pi * A))⁻¹ ≤ (Real.sqrt A)⁻¹ := inv_anti₀ hS hsq2
        _ ≤ (4 * K / ε)⁻¹ := inv_anti₀ (by positivity) hsq
        _ = ε / (4 * K) := by rw [inv_div]
    calc 2 * K * (Real.sqrt (2 * Real.pi * A))⁻¹ ≤ 2 * K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 2 := by field_simp; ring
  have hev := hat_limsup_closed W μ hμ (isClosed_hatLowerGE (Set.Icc 0 A.toNNReal) (-(1 / W.sigmaR)))
    (δ := ε / 2) (by positivity)
  have hev2 := (tendsto_pow_atTop (α := ℕ) (n := 2) two_ne_zero).eventually hev
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev2
  refine ⟨r₀, fun r hr hr1 => ?_⟩
  have h1 := hr₀ r hr
  refine le_trans (measureReal_mono (hat_upper_sub W r hr1 hA0.le) (measure_ne_top _ _)) ?_
  linarith

theorem hat_lower_tail (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → 1 ≤ r →
      μ.real {ζ | hatTauR r ζ ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε := by
  have := quadLaw_isProb W hμ
  have hpos := hat_sigmaR_pos W
  obtain ⟨k, hk⟩ := hat_w4_small_time (ρ := W.rho) (c := 1 / W.sigmaR) (by positivity)
    (ε := ε / 2) (by positivity)
  set a : ℝ := 1 / ((k : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  refine ⟨a, ha0, ha1, ?_⟩
  have hev := hat_limsup_closed W μ hμ (isClosed_hatReachLE (K := Set.Icc 0 a.toNNReal)
    isCompact_Icc (-(1 / W.sigmaR))) (δ := ε / 2) (by positivity)
  have hev2 := (tendsto_pow_atTop (α := ℕ) (n := 2) two_ne_zero).eventually hev
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev2
  refine ⟨r₀, fun r hr hr1 => ?_⟩
  have h1 := hr₀ r hr
  refine le_trans (measureReal_mono (hat_lower_sub W r hr1 ha0.le) (measure_ne_top _ _)) ?_
  have hk' : w4Measure.real {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath W.rho w4B ω) : HatPathSp) ∈
          hatReachLE (Set.Icc 0 a.toNNReal) (-(1 / W.sigmaR))} ≤ ε / 2 := hk
  linarith

theorem measurableSet_hatTauR_gt (r : ℕ) (m : ℕ) :
    MeasurableSet {ζ : ℕ → Step | (m : ℕ∞) < tauS r ζ} := by
  have : {ζ : ℕ → Step | (m : ℕ∞) < tauS r ζ} = phiR ⁻¹' {ω | (m : ℕ∞) < hitEq r ω} := rfl
  rw [this]; exact measurable_phiR (measurableSet_lt_of_stopping (isCoordStoppingTime_hitEq r) m)

theorem hatTauR_ne_top_ae (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ)
    (r : ℕ) (hr : 1 ≤ r) : ∀ᵐ ζ ∂μ, hatTauR r ζ ≠ ⊤ := by
  filter_upwards [BipolarBusemann.Internal.Section4.ae_qbGood W hμ] with ζ hg
  obtain ⟨n, hn⟩ := exists_hit_of_good hg r hr
  have : hatTauR r ζ ≤ n := iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | (ZwalkN ζ n).2 = -(r : ℤ)}) =>
    (n : ℕ∞)) n hn
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) this

theorem hat_finite_tail (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, μ.real {ζ | (M : ℕ∞) < hatTauR r ζ} ≤ ε := by
  have := quadLaw_isProb W hμ
  have hmeas : ∀ m : ℕ, NullMeasurableSet {ζ : ℕ → Step | (m : ℕ∞) < hatTauR r ζ} μ := by
    intro m
    have : {ζ : ℕ → Step | (m : ℕ∞) < hatTauR r ζ} = {ζ | (m : ℕ∞) < tauS r ζ} := by
      ext ζ; simp [hatTauR_eq_tauS r hr]
    rw [this]; exact (measurableSet_hatTauR_gt r m).nullMeasurableSet
  have hanti : Antitone (fun m : ℕ => {ζ : ℕ → Step | (m : ℕ∞) < hatTauR r ζ}) := by
    intro m n hmn ζ hζ
    exact lt_of_le_of_lt (by exact_mod_cast hmn : (m : ℕ∞) ≤ n) (show (n : ℕ∞) < hatTauR r ζ from hζ)
  have hT := tendsto_measure_iInter_atTop (μ := μ) hmeas hanti ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ m : ℕ, {ζ : ℕ → Step | (m : ℕ∞) < hatTauR r ζ}) = 0 := by
    refine measure_mono_null (t := {ζ | hatTauR r ζ = ⊤}) ?_ ?_
    · intro ζ hζ
      simp only [mem_iInter, mem_ofPred_eq] at hζ
      by_contra hne
      have hne' : hatTauR r ζ ≠ ⊤ := hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne'
      have := hζ n
      rw [← hn] at this
      exact lt_irrefl _ this
    · have := hatTauR_ne_top_ae W hμ r hr
      exact ae_iff.1 this |>.trans_le le_rfl |> fun h => by simpa using h
  rw [hnull] at hT
  obtain ⟨M, hM⟩ := (hT.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε))).exists
  refine ⟨M, ?_⟩
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hM.le

theorem hatTauR_pos (r : ℕ) (hr : 1 ≤ r) (ζ : ℕ → Step) {j : ℕ} (hj : hatTauR r ζ = (j : ℕ∞)) : 1 ≤ j :=
  ((hatTauR_eq_coe_iff r hr ζ j).1 hj).1

/-- **Lemma 7.4 (edge count), (7.12).** -/
theorem lemma_7_4_edges (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        A⁻¹ * (r : ℝ) ^ 2 ≤ (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ∧
        (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ≤ A * (r : ℝ) ^ 2} := by
  have := quadLaw_isProb W hμ
  obtain ⟨A₁, hA₁, r₁, hr₁⟩ := hat_upper_tail W μ hμ (ε := ε / 2) (by positivity)
  obtain ⟨a, ha0, ha1, r₂, hr₂⟩ := hat_lower_tail W μ hμ (ε := ε / 2) (by positivity)
  set r₀ : ℕ := max (max r₁ r₂) 1 with hr₀
  -- finite range of `r`
  have hfin : ∀ r : ℕ, ∃ M : ℕ, 1 ≤ r → μ.real {ζ | (M : ℕ∞) < hatTauR r ζ} ≤ ε / 2 := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨M, hM⟩ := hat_finite_tail W μ hμ r hr (ε := ε / 2) (by positivity)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose M hM using hfin
  set A₂ : ℝ := ((Finset.range r₀).sup M : ℕ) + 1 with hA₂
  set A : ℝ := max (max (max A₁ (1 / a)) ((r₀ : ℝ) ^ 2)) A₂ + 1 with hAdef
  have hA1 : 1 < A := by
    have : (1 : ℝ) ≤ max (max (max A₁ (1 / a)) ((r₀ : ℝ) ^ 2)) A₂ :=
      (hA₁.trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA1, fun r hr => ?_⟩
  have hAle1 : A₁ ≤ A := by
    have := (le_max_left A₁ (1 / a)).trans ((le_max_left _ ((r₀ : ℝ) ^ 2)).trans (le_max_left _ A₂))
    linarith
  have hAle2 : 1 / a ≤ A := by
    have := (le_max_right A₁ (1 / a)).trans ((le_max_left _ ((r₀ : ℝ) ^ 2)).trans (le_max_left _ A₂))
    linarith
  have hAle3 : (r₀ : ℝ) ^ 2 ≤ A := by
    have := (le_max_right (max A₁ (1 / a)) ((r₀ : ℝ) ^ 2)).trans (le_max_left _ A₂)
    linarith
  have hAle4 : A₂ ≤ A := by
    have := le_max_right (max (max A₁ (1 / a)) ((r₀ : ℝ) ^ 2)) A₂
    linarith
  -- the failure set is contained in a union
  set U : Set (ℕ → Step) := {ζ | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hatTauR r ζ} with hU
  set V : Set (ℕ → Step) := {ζ | ∃ j : ℕ, hatTauR r ζ = (j : ℕ∞) ∧ (j : ℝ) < A⁻¹ * (r : ℝ) ^ 2} with hV
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsub : (Set.univ : Set (ℕ → Step)) ⊆ U ∪ V ∪ {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        A⁻¹ * (r : ℝ) ^ 2 ≤ (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ∧
        (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ≤ A * (r : ℝ) ^ 2} := by
    intro ζ _
    by_cases htop : hatTauR r ζ = ⊤
    · left; left
      rw [hU]; show _ < hatTauR r ζ; rw [htop]; exact ENat.natCast_lt_top _
    · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 htop
      have hj1 := hatTauR_pos r hr ζ hj.symm
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hpc : (((stageN ζ k).E.filter fun e => !e.missing).length) = k + 1 :=
        Internal.Quadrant.presentCount_stageN ζ k
      by_cases hup : (k + 1 : ℝ) ≤ A * (r : ℝ) ^ 2
      · by_cases hlo : A⁻¹ * (r : ℝ) ^ 2 ≤ (k + 1 : ℝ)
        · right
          refine ⟨k, hj.symm, ?_, ?_⟩ <;> rw [hpc] <;> push_cast <;> assumption
        · left; right
          exact ⟨k + 1, hj.symm, by push_cast; linarith [not_le.1 hlo]⟩
      · left; left
        show _ < hatTauR r ζ
        rw [← hj]
        have : ⌊A * (r : ℝ) ^ 2⌋₊ < k + 1 := by
          rw [Nat.floor_lt (by positivity)]; push_cast; linarith [not_le.1 hup]
        exact_mod_cast this
  have hUb : μ.real U ≤ ε / 2 := by
    by_cases hrr : r₀ ≤ r
    · have h1 : r₁ ≤ r := (le_max_left r₁ r₂).trans ((le_max_left _ 1).trans hrr)
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hr₁ r h1 hr)
      intro ζ hζ
      refine lt_of_le_of_lt ?_ (show _ < hatTauR r ζ from hζ)
      exact_mod_cast Nat.floor_le_floor (by gcongr)
    · push Not at hrr
      have hMr : M r ≤ ⌊A * (r : ℝ) ^ 2⌋₊ := by
        apply Nat.le_floor
        have h1 : M r ≤ (Finset.range r₀).sup M := Finset.le_sup (f := M) (Finset.mem_range.2 hrr)
        have h2 : (M r : ℝ) ≤ (((Finset.range r₀).sup M : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : A ≤ A * (r : ℝ) ^ 2 := le_mul_of_one_le_right hA0.le (one_le_pow₀ hr')
        linarith
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hM r hr)
      intro ζ hζ
      refine lt_of_le_of_lt ?_ (show _ < hatTauR r ζ from hζ)
      exact_mod_cast hMr
  have hVb : μ.real V ≤ ε / 2 := by
    by_cases hrr : r₀ ≤ r
    · have h2 : r₂ ≤ r := (le_max_right r₁ r₂).trans ((le_max_left _ 1).trans hrr)
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hr₂ r h2 hr)
      rintro ζ ⟨j, hj, hjlt⟩
      show hatTauR r ζ ≤ _
      rw [hj]
      have hAa : A⁻¹ ≤ a := by
        rw [inv_le_comm₀ hA0 ha0]; simpa [one_div] using hAle2
      have : (j : ℝ) ≤ a * (r : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hAa (by positivity : (0:ℝ) ≤ (r : ℝ) ^ 2)
        linarith
      exact_mod_cast Nat.le_floor this
    · push Not at hrr
      have : V = ∅ := by
        ext ζ
        simp only [hV, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
        intro j hj
        have hj1 := hatTauR_pos r hr ζ hj
        have hrr' : (r : ℝ) ≤ r₀ := by exact_mod_cast hrr.le
        have h3 : (r : ℝ) ^ 2 ≤ (r₀ : ℝ) ^ 2 := by gcongr
        have : A⁻¹ * (r : ℝ) ^ 2 ≤ 1 := by
          calc A⁻¹ * (r : ℝ) ^ 2 ≤ A⁻¹ * A := by gcongr; linarith
            _ = 1 := inv_mul_cancel₀ hA0.ne'
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      rw [this]; simp; positivity
  have h1 : (1 : ℝ) ≤ μ.real U + μ.real V + μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        A⁻¹ * (r : ℝ) ^ 2 ≤ (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ∧
        (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ≤ A * (r : ℝ) ^ 2} := by
    have h2 := measureReal_mono hsub (μ := μ) (measure_ne_top _ _)
    have h4 := measureReal_union_le (μ := μ) U V
    rw [probReal_univ] at h2
    linarith [(measureReal_union_le (μ := μ) (U ∪ V) {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        A⁻¹ * (r : ℝ) ^ 2 ≤ (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ∧
        (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ≤ A * (r : ℝ) ^ 2})]
  linarith

end BipolarUniversality.Section7

end
