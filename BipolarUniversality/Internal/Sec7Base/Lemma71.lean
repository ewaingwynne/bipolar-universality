module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Stopping
public import BipolarUniversality.Internal.Sec7Base.WaldStep
public import BipolarBusemann.Internal.KMSW.Lemma218Final

/-!
# Lemma 7.1, integrability of the boundary length (Sec7Base)

The estimate (7.4) of Lemma 7.1 (`paper.txt:L4676-4715`): with `σ = min {n : L n < 0}` and `τ = τ_r`,
`L (n ∧ τ ∧ σ) - L σ ≥ 0` has expectation `E[-L σ]` (optional stopping), `E[-L σ] < ∞` is the finite mean of the
first descending ladder height of a centred, square-integrable, upward skip-free walk
(`hasSum_mul_ladderLaw`, the dependency's form of [Chu01, Thm 8.4.7]), and Fatou's lemma gives
`E[L(τ ∧ σ) - L σ] ≤ E[-L σ]`.  The statement `lemma_7_1_integrable_proof` is the frozen anchor verbatim.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.Fluct BipolarBusemann.Internal.LocalLimit

namespace BipolarUniversality.Sec7Base

theorem ofReal_int_eq (z : ℤ) : ENNReal.ofReal (z : ℝ) = ((z.toNat : ℕ) : ℝ≥0∞) := by
  by_cases h : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · have h' : z.toNat = 0 := by omega
    rw [h', ENNReal.ofReal_of_nonpos (by exact_mod_cast (not_le.1 h).le)]
    simp

theorem lintegral_ofReal_ladder_lt_top (p : Measure ℤ) [SkipFreeStepLaw p] :
    ∫⁻ ω, ENNReal.ofReal ((ladderHeight 1 ω : ℤ) : ℝ) ∂(iidLaw p) < ⊤ := by
  have hH : Measurable (ladderHeight 1) := measurable_ladderHeight 1
  have hg : Measurable fun ω => (ladderHeight 1 ω).toNat := (measurable_of_countable (fun z : ℤ => z.toNat)).comp hH
  simp_rw [ofReal_int_eq]
  have h1 : ∫⁻ ω, (((ladderHeight 1 ω).toNat : ℕ) : ℝ≥0∞) ∂(iidLaw p) =
      ∑' j : ℕ, (j : ℝ≥0∞) * iidLaw p {ω | (ladderHeight 1 ω).toNat = j} := by
    rw [← lintegral_map (f := fun j : ℕ => (j : ℝ≥0∞)) (measurable_of_countable _) hg,
      lintegral_countable']
    refine tsum_congr fun j => ?_
    rw [Measure.map_apply hg (measurableSet_singleton j)]
    rfl
  rw [h1]
  have h2 : ∀ j : ℕ, (j : ℝ≥0∞) * iidLaw p {ω | (ladderHeight 1 ω).toNat = j} =
      ENNReal.ofReal ((j : ℝ) * ladderLaw p j) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : {ω | (ladderHeight 1 ω).toNat = j} = {ω | ladderHeight 1 ω = j} := by
        ext ω; simp only [Set.mem_ofPred_eq]; omega
      rw [this, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      unfold ladderLaw
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h2]
  have hs := hasSum_mul_ladderLaw (p := p)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (ladderLaw_nonneg j))
    hs.summable]
  exact ENNReal.ofReal_lt_top


theorem measurable_of_stopping {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [Nonempty α] {T : (ℕ → α) → ℕ∞} (hT : IsCoordStoppingTime T) :
    Measurable T := by
  refine measurable_to_countable' fun x => ?_
  induction x using ENat.recTopCoe with
  | top => exact hT.measurableSet_top
  | coe n => exact hT.measurableSet_eq n

theorem measurable_walkSum_at {ν : (ℕ → Step) → ℕ∞} (hν : Measurable ν) :
    Measurable fun ζ : ℕ → Step => ((walkSum (ν ζ).toNat (phiL ζ) : ℤ) : ℝ) := by
  have h1 : Measurable fun p : (ℕ → Step) × ℕ => ((walkSum p.2 (phiL p.1) : ℤ) : ℝ) := by
    refine measurable_from_prod_countable_left fun m => ?_
    simp only [walkSum]
    refine (measurable_from_top.comp ?_)
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_of_countable Lstep).comp (measurable_pi_apply i)
  exact h1.comp (measurable_id.prodMk ((measurable_of_countable (fun e : ℕ∞ => e.toNat)).comp hν))

/-- `-L σ`, the descending ladder height. -/
def Hs (ζ : ℕ → Step) : ℝ := -((walkSum (sigS ζ).toNat (phiL ζ) : ℤ) : ℝ)

/-- The stopped value `L (n ∧ τ ∧ σ)`. -/
def Sstop (r n : ℕ) (ζ : ℕ → Step) : ℝ :=
  ((walkSum (min (n : ℕ∞) (stopT r ζ)).toNat (phiL ζ) : ℤ) : ℝ)

/-- `L (τ ∧ σ) - L σ`. -/
def Yinf (r : ℕ) (ζ : ℕ → Step) : ℝ :=
  ((walkSum (stopT r ζ).toNat (phiL ζ) : ℤ) : ℝ) + Hs ζ

theorem Hs_eq (ζ : ℕ → Step) : Hs ζ = ((ladderHeight 1 (phiL ζ) : ℤ) : ℝ) := by
  unfold Hs ladderHeight
  rw [ladderTime_one]
  push_cast
  rfl

theorem Hs_nonneg (ζ : ℕ → Step) : 0 ≤ Hs ζ := by
  unfold Hs
  by_cases h : sigS ζ = ⊤
  · have : (sigS ζ).toNat = 0 := by rw [h]; rfl
    rw [this]; simp
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    have hlt := walkSum_negTime_lt (ω := phiL ζ) (n := n) (by unfold sigS at hn; exact hn.symm)
    rw [← hn, ENat.toNat_natCast]
    have : ((walkSum n (phiL ζ) : ℤ) : ℝ) < 0 := by exact_mod_cast hlt
    linarith

theorem measurable_Hs : Measurable Hs := by
  have : Hs = fun ζ => ((ladderHeight 1 (phiL ζ) : ℤ) : ℝ) := funext Hs_eq
  rw [this]
  exact (measurable_from_top.comp ((measurable_ladderHeight 1).comp measurable_phiL))

theorem lintegral_Hs_lt_top (W : Weights) : ∫⁻ ζ, ENNReal.ofReal (Hs ζ) ∂W.lawN < ⊤ := by
  have h := lintegral_map (μ := W.lawN) (f := fun ω => ENNReal.ofReal ((ladderHeight 1 ω : ℤ) : ℝ))
    ((measurable_from_top.comp (measurable_ladderHeight 1)).ennreal_ofReal) measurable_phiL
  rw [map_lawN] at h
  calc ∫⁻ ζ, ENNReal.ofReal (Hs ζ) ∂W.lawN
      = ∫⁻ ζ, ENNReal.ofReal ((ladderHeight 1 (phiL ζ) : ℤ) : ℝ) ∂W.lawN := by simp_rw [Hs_eq]
    _ = _ := h.symm
    _ < ⊤ := lintegral_ofReal_ladder_lt_top _

theorem integrable_Hs (W : Weights) : Integrable Hs W.lawN := by
  refine ⟨measurable_Hs.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall Hs_nonneg)]
  exact lintegral_Hs_lt_top W

theorem ae_sigS_ne_top (W : Weights) : ∀ᵐ ζ ∂W.lawN, sigS ζ ≠ ⊤ := by
  have h := ae_negTime_ne_top (p := W.nu.map Lstep)
  rw [← map_lawN W] at h
  exact ae_of_ae_map measurable_phiL.aemeasurable h

theorem Sstop_eq (r n : ℕ) (ζ : ℕ → Step) :
    Sstop r n ζ = ∑ i ∈ Finset.range (min (n : ℕ∞) (stopT r ζ)).toNat, ((Lstep (ζ i) : ℤ) : ℝ) := by
  unfold Sstop walkSum phiL
  push_cast
  rfl

theorem integral_Sstop (W : Weights) (r n : ℕ) :
    Integrable (Sstop r n) W.lawN ∧ ∫ ζ, Sstop r n ζ ∂W.lawN = 0 := by
  have := integral_stopped_sum (ν := W.nu) (fun s => ((Lstep s : ℤ) : ℝ)) (integrable_Lstep W)
    (integral_Lstep W) (isCoordStoppingTime_stopT r) n
  have e : Sstop r n = fun ζ => ∑ i ∈ Finset.range (min (n : ℕ∞) (stopT r ζ)).toNat,
      ((Lstep (ζ i) : ℤ) : ℝ) := funext (Sstop_eq r n)
  rw [e]
  exact this

theorem stopT_le_sigS (r : ℕ) (ζ : ℕ → Step) : stopT r ζ ≤ sigS ζ := min_le_left _ _

theorem Sstop_add_Hs_nonneg (r n : ℕ) (ζ : ℕ → Step) (hσ : sigS ζ ≠ ⊤) :
    0 ≤ Sstop r n ζ + Hs ζ := by
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hσ
  have hmin : min (n : ℕ∞) (stopT r ζ) ≤ (s : ℕ∞) := by
    exact ((min_le_right _ _).trans (stopT_le_sigS r ζ)).trans hs.symm.le
  have hne : min (n : ℕ∞) (stopT r ζ) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top s) hmin
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  have hms : m ≤ s := by rw [← hm] at hmin; exact_mod_cast hmin
  have hS : Sstop r n ζ = ((walkSum m (phiL ζ) : ℤ) : ℝ) := by
    unfold Sstop; rw [← hm, ENat.toNat_natCast]
  have hH : Hs ζ = -((walkSum s (phiL ζ) : ℤ) : ℝ) := by
    unfold Hs; rw [← hs, ENat.toNat_natCast]
  rw [hS, hH]
  rcases hms.eq_or_lt with h | h
  · rw [h]; simp
  · have : 0 ≤ walkSum m (phiL ζ) := by
      refine walkSum_ge_of_lt_negTime ?_
      have : (m : ℕ∞) < (s : ℕ∞) := by exact_mod_cast h
      have h2 : (m : ℕ∞) < sigS ζ := hs ▸ this
      exact h2
    have hneg : ((walkSum s (phiL ζ) : ℤ) : ℝ) < 0 := by
      have := walkSum_negTime_lt (ω := phiL ζ) (n := s) (by unfold sigS at hs; exact hs.symm)
      exact_mod_cast this
    have : (0 : ℝ) ≤ ((walkSum m (phiL ζ) : ℤ) : ℝ) := by exact_mod_cast this
    linarith

theorem Sstop_eventually (r : ℕ) (ζ : ℕ → Step) (hσ : sigS ζ ≠ ⊤) :
    ∀ᶠ n : ℕ in Filter.atTop, Sstop r n ζ + Hs ζ = Yinf r ζ := by
  have hT : stopT r ζ ≠ ⊤ := ne_top_of_le_ne_top hσ (stopT_le_sigS r ζ)
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hT
  filter_upwards [Filter.eventually_ge_atTop t] with n hn
  have : min (n : ℕ∞) (stopT r ζ) = stopT r ζ := by
    rw [← ht]; exact min_eq_right (by exact_mod_cast hn)
  unfold Sstop Yinf
  rw [this]

theorem measurable_Sstop (r n : ℕ) : Measurable (Sstop r n) := by
  have : Nonempty Step := ⟨Step.east⟩
  have hm : Measurable fun ζ : ℕ → Step => min (n : ℕ∞) (stopT r ζ) := by
    have hc : IsCoordStoppingTime (fun _ : ℕ → Step => (n : ℕ∞)) := by
      intro m ω ω' _; simp
    exact measurable_of_stopping (isCoordStoppingTime_min hc (isCoordStoppingTime_stopT r))
  exact measurable_walkSum_at hm

theorem measurable_Yinf (r : ℕ) : Measurable (Yinf r) := by
  have : Nonempty Step := ⟨Step.east⟩
  unfold Yinf
  exact (measurable_walkSum_at (measurable_of_stopping (isCoordStoppingTime_stopT r))).add
    measurable_Hs

/-- Fatou: `E[L(τ ∧ σ) - L σ] ≤ E[-L σ]`. -/
theorem lintegral_Yinf_le (W : Weights) (r : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal (Yinf r ζ) ∂W.lawN ≤ ∫⁻ ζ, ENNReal.ofReal (Hs ζ) ∂W.lawN := by
  have hae := ae_sigS_ne_top W
  have hEq : ∀ n, ∫⁻ ζ, ENNReal.ofReal (Sstop r n ζ + Hs ζ) ∂W.lawN =
      ∫⁻ ζ, ENNReal.ofReal (Hs ζ) ∂W.lawN := by
    intro n
    obtain ⟨hi, h0⟩ := integral_Sstop W r n
    have hnn : 0 ≤ᵐ[W.lawN] fun ζ => Sstop r n ζ + Hs ζ := by
      filter_upwards [hae] with ζ hζ using Sstop_add_Hs_nonneg r n ζ hζ
    have hI : Integrable (fun ζ => Sstop r n ζ + Hs ζ) W.lawN := hi.add (integrable_Hs W)
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_Hs W)
        (Filter.Eventually.of_forall Hs_nonneg),
      integral_add hi (integrable_Hs W), h0, zero_add]
  have hfat := lintegral_liminf_le (μ := W.lawN) (u := Filter.atTop)
    (f := fun n ζ => ENNReal.ofReal (Sstop r n ζ + Hs ζ))
    (fun n => ((measurable_Sstop r n).add measurable_Hs).ennreal_ofReal)
  have hlim : ∀ᵐ ζ ∂W.lawN, Filter.liminf (fun n => ENNReal.ofReal (Sstop r n ζ + Hs ζ))
      Filter.atTop = ENNReal.ofReal (Yinf r ζ) := by
    filter_upwards [hae] with ζ hζ
    have hev : (fun n => ENNReal.ofReal (Sstop r n ζ + Hs ζ)) =ᶠ[Filter.atTop]
        fun _ => ENNReal.ofReal (Yinf r ζ) :=
      (Sstop_eventually r ζ hζ).mono fun n h => by simp [h]
    exact (tendsto_const_nhds.congr' hev.symm).liminf_eq
  calc ∫⁻ ζ, ENNReal.ofReal (Yinf r ζ) ∂W.lawN
      = ∫⁻ ζ, Filter.liminf (fun n => ENNReal.ofReal (Sstop r n ζ + Hs ζ)) Filter.atTop ∂W.lawN :=
        lintegral_congr_ae (hlim.mono fun ζ h => h.symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ ζ, ENNReal.ofReal (Sstop r n ζ + Hs ζ) ∂W.lawN) Filter.atTop := hfat
    _ = ∫⁻ ζ, ENNReal.ofReal (Hs ζ) ∂W.lawN := by
        simp_rw [hEq]; exact Filter.liminf_const _

theorem F_le_G (r : ℕ) (ξ : ℤ → Step) (hE : ξ ∈ eventR r) (hσ : sigS (twoToOne ξ) ≠ ⊤) :
    (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞) ≤ ENNReal.ofReal (Yinf r (twoToOne ξ)) := by
  set ζ := twoToOne ξ with hζ
  have hτ : tauR r ξ = tauS r ζ := tauR_eq_tauS r ξ
  have hZ : ∀ n : ℕ, (Zwalk ξ (n : ℤ)).1 = walkSum n (phiL ζ) := fun n => by
    rw [Zwalk_twoToOne, walkSum_phiL]
  have hE' : ∀ n : ℕ, (n : ℕ∞) ≤ tauS r ζ → 0 ≤ walkSum n (phiL ζ) := fun n hn => by
    rw [← hZ]; exact hE n (hτ ▸ hn)
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hσ
  have hneg : walkSum s (phiL ζ) < 0 :=
    walkSum_negTime_lt (ω := phiL ζ) (n := s) (by unfold sigS at hs; exact hs.symm)
  have hlt : tauS r ζ < sigS ζ := by
    by_contra hge
    rw [not_lt] at hge
    have : (s : ℕ∞) ≤ tauS r ζ := hs ▸ hge
    exact absurd (hE' s this) (not_le.2 hneg)
  have hT : stopT r ζ = tauS r ζ := min_eq_right hlt.le
  have hne : tauS r ζ ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hne
  have hnn : 0 ≤ walkSum t (phiL ζ) := hE' t ht.le
  have hH : Hs ζ = -((walkSum s (phiL ζ) : ℤ) : ℝ) := by
    unfold Hs; rw [← hs, ENat.toNat_natCast]
  have hH1 : (1 : ℝ) ≤ Hs ζ := by
    rw [hH]; have : walkSum s (phiL ζ) ≤ -1 := by omega
    have : ((walkSum s (phiL ζ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
    linarith
  have hY : Yinf r ζ = ((walkSum t (phiL ζ) : ℤ) : ℝ) + Hs ζ := by
    unfold Yinf; rw [hT, ← ht, ENat.toNat_natCast]
  rw [hτ, ← ht, ENat.toNat_natCast, hZ, ← ofReal_int_eq, hY]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith

/-- Lemma 7.1, (7.4), on the sequence side: `E[L τ 1_E] < ∞` after the transfer from `lawZ`. -/
theorem lintegral_F_restrict_lt_top (W : Weights) (r : ℕ) :
    ∫⁻ ξ in eventR r, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞) ∂W.lawZ < ⊤ := by
  have hmp := measurePreserving_twoToOne W
  have hae : ∀ᵐ ξ ∂W.lawZ, sigS (twoToOne ξ) ≠ ⊤ :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (ae_sigS_ne_top W)
  calc ∫⁻ ξ in eventR r, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞) ∂W.lawZ
      ≤ ∫⁻ ξ in eventR r, ENNReal.ofReal (Yinf r (twoToOne ξ)) ∂W.lawZ := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' (Lemma218.measurableSet_eventR r)).2 ?_
        filter_upwards [hae] with ξ h1 h2 using F_le_G r ξ h2 h1
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (Yinf r (twoToOne ξ)) ∂W.lawZ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ ζ, ENNReal.ofReal (Yinf r ζ) ∂W.lawN :=
        hmp.lintegral_comp (measurable_Yinf r).ennreal_ofReal
    _ ≤ _ := lintegral_Yinf_le W r
    _ < ⊤ := lintegral_Hs_lt_top W

/-- **Lemma 7.1 (7.4)**: `E[L(τ) + 1 | E] < ∞`. -/
theorem lemma_7_1_integrable_proof (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ ξ, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)
      ∂(cond W.lawZ (eventR r)) < ⊤ := by
  have hpos : 0 < W.lawZ (eventR r) := Lemma218.lawZ_eventR_pos W r hr
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hpos.ne').lt_top (lintegral_F_restrict_lt_top W r)

end BipolarUniversality.Sec7Base

end
