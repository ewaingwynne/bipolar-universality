module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.Lemma71
public import BipolarUniversality.Frozen.Defs.leftTiltedLaw
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarBusemann.Internal.KMSW.Lemma218Final

/-!
# The total mass of Definition 1.10 (Sec7Base)

`paper.txt:L4640-4673`.  The events `E ∩ {M'(r) = m}`, `m ∈ M_r`, are the cylinders of the cone walks followed
by an east step: they are disjoint, cover `E` up to the null set `{τ = ∞}` (sealed Lemma 2.18), have
probability `c^{s(m)} ∏ ω^{f(m)}` (that is (7.3)), and carry `L(τ) = ℓ(m)`.  Hence
`C̃_r = E[(L(τ)+1) 1_E]` (`leftTiltedTotal_eq`), which is finite by Lemma 7.1 and at least `P(E) > 0`.
-/

@[expose] public section

noncomputable section

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Lemma218 BipolarBusemann.Cor26 BipolarBusemann.Internal.LocalLimit
namespace BipolarUniversality.Sec7Base

/-- The integrand of Lemma 7.1: `L(τ) + 1`. -/
def bdyLen (r : ℕ) (ξ : ℤ → Step) : ℝ≥0∞ := (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)

/-- The event `E ∩ {M'(r) = m}`. -/
def mapEvent (r : ℕ) (m : MRight r) : Set (ℤ → Step) :=
  eventR r ∩ {ξ | ∃ k : ℕ, tauR r ξ = (k : ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k - 1))) m.2.2}

theorem measurableSet_mapEvent {r : ℕ} (hr : 1 ≤ r) (m : MRight r) : MeasurableSet (mapEvent r m) := by
  unfold mapEvent
  rw [eventR_inter_eq_cyl r hr m.2.2]
  exact measurableSet_cyl _

theorem lawZ_mapEvent (W : Weights) {r : ℕ} (hr : 1 ≤ r) (m : MRight r) :
    W.lawZ (mapEvent r m) = W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞) :=
  lawZ_eventR_inter W r hr m.2.2

/-- On `E ∩ {M'(r) = m}`: `L(τ) = ℓ(m)` (the KMSW boundary-length formula, `paper.txt:L4671-4673`). -/
theorem bdyLen_of_mem {r : ℕ} (hr : 1 ≤ r) (m : MRight r) {ξ : ℤ → Step} (hξ : ξ ∈ mapEvent r m) :
    bdyLen r ξ = ((m.2.1 : ℕ) : ℝ≥0∞) + 1 := by
  obtain ⟨hE, k, hk, hKR⟩ := hξ
  obtain ⟨hk1, ℓ', hℓ', hc, he⟩ := cone_of_tauR r hr hE hk
  obtain ⟨-, rfl⟩ := kreps_params hℓ' hr ⟨_, hc⟩ hKR
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc
  obtain ⟨hlen, hend, hall⟩ := hc
  have hlen' := length_walkPrefix ξ k'
  have hend' : Zwalk ξ (k' : ℤ) = ((m.2.1 : ℤ) - 1, 1 - (r : ℤ)) := by
    rw [Zwalk_eq_partSum ξ k' k' le_rfl]; rw [hlen'] at hend; exact hend
  have hsucc := Zwalk_succ ξ k'
  have he' : ξ ((k' : ℤ) + 1) = Step.east := by simpa using he
  rw [he', hend'] at hsucc
  unfold bdyLen
  rw [hk, ENat.toNat_natCast, hsucc]
  simp [Step.vec]

theorem mapEvent_subset {r : ℕ} (m : MRight r) : mapEvent r m ⊆ eventR r := fun _ h => h.1

theorem mapEvent_disjoint {r : ℕ} (hr : 1 ≤ r) {m m' : MRight r} (h : m ≠ m') :
    Disjoint (mapEvent r m) (mapEvent r m') := by
  rw [Set.disjoint_left]
  rintro ξ ⟨hE, k, hk, hKR⟩ ⟨-, k', hk', hKR'⟩
  have hkk : k = k' := by rw [hk] at hk'; exact_mod_cast hk'
  subst hkk
  obtain ⟨hk1, ℓ'', hℓ'', hc, -⟩ := cone_of_tauR r hr hE hk
  obtain ⟨hn, hℓ⟩ := kreps_params hℓ'' hr ⟨_, hc⟩ hKR
  obtain ⟨hn', hℓ'⟩ := kreps_params hℓ'' hr ⟨_, hc⟩ hKR'
  obtain ⟨n, ℓ, c⟩ := m
  obtain ⟨n', ℓ', c'⟩ := m'
  simp only at hn hℓ hn' hℓ'
  subst hn; subst hℓ; subst hn'; subst hℓ'
  apply h
  have h1 := (kreps_iff_coneEquiv hℓ'' hr ⟨_, hc⟩ c).1 hKR
  have h2 := (kreps_iff_coneEquiv hℓ'' hr ⟨_, hc⟩ c').1 hKR'
  rw [← h1, h2]

theorem eventR_diff_null (W : Weights) {r : ℕ} (hr : 1 ≤ r) :
    W.lawZ (eventR r \ ⋃ m : MRight r, mapEvent r m) = 0 := by
  refine measure_mono_null (fun ξ hξ => ?_) (eventR_inter_compl_null W r hr)
  obtain ⟨hE, hn⟩ := hξ
  refine ⟨hE, ?_⟩
  rintro ⟨ℓ, n, c, k, hk, hKR⟩
  exact hn (Set.mem_iUnion.2 ⟨⟨n, ℓ, c⟩, hE, k, hk, hKR⟩)

/-- `C̃_r = E[(L(τ)+1) 1_E]`: the comparison of (7.3) and (1.22) (`paper.txt:L4667-4673`). -/
theorem leftTiltedTotal_eq (W : Weights) {r : ℕ} (hr : 1 ≤ r) :
    leftTiltedTotal W r = ∫⁻ ξ in eventR r, bdyLen r ξ ∂W.lawZ := by
  have : Countable (MRight r) := by unfold MRight; infer_instance
  have hae : (⋃ m : MRight r, mapEvent r m) =ᵐ[W.lawZ] eventR r := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.2 (Set.iUnion_subset mapEvent_subset)]; exact measure_empty
    · exact eventR_diff_null W hr
  rw [← Measure.restrict_congr_set hae, lintegral_iUnion (measurableSet_mapEvent hr)
    (fun m m' h => mapEvent_disjoint hr h)]
  unfold leftTiltedTotal
  refine tsum_congr fun m => ?_
  rw [setLIntegral_congr_fun (measurableSet_mapEvent hr m) (fun ξ hξ => bdyLen_of_mem hr m hξ),
    setLIntegral_const, lawZ_mapEvent W hr m]
  unfold leftTiltedMass
  ring

theorem one_le_bdyLen {r : ℕ} {ξ : ℤ → Step} (hE : ξ ∈ eventR r) : 1 ≤ bdyLen r ξ := by
  unfold bdyLen
  by_cases h : tauR r ξ = ⊤
  · rw [h]
    show (1 : ℝ≥0∞) ≤ (((Zwalk ξ ((0 : ℕ) : ℤ)).1 + 1).toNat : ℕ)
    rw [Zwalk_zero]; simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
    have h0 := hE k (by rw [← hk])
    rw [← hk, ENat.toNat_natCast]
    have : 1 ≤ ((Zwalk ξ (k : ℤ)).1 + 1).toNat := by omega
    exact_mod_cast this

/-- A finite mass function with `0 < C < ∞` gives a probability measure. -/
theorem isProbabilityMeasure_tilted {ι : Type*} [MeasurableSpace ι] (mass : ι → ℝ≥0∞)
    (h0 : 0 < ∑' m, mass m) (htop : ∑' m, mass m < ⊤) :
    IsProbabilityMeasure ((∑' m, mass m)⁻¹ • Measure.sum fun m => mass m • Measure.dirac m) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel h0.ne' htop.ne

theorem lintegral_restrict_lt_top_aux (W : Weights) {r : ℕ} (hr : 1 ≤ r) :
    ∫⁻ ξ in eventR r, bdyLen r ξ ∂W.lawZ < ⊤ := by
  have h := lemma_7_1_integrable_proof W r hr
  have hpos : 0 < W.lawZ (eventR r) := lawZ_eventR_pos W r hr
  have hfin : W.lawZ (eventR r) ≠ ⊤ := measure_ne_top _ _
  rw [ProbabilityTheory.cond, lintegral_smul_measure] at h
  have : ∫⁻ ξ in eventR r, bdyLen r ξ ∂W.lawZ =
      W.lawZ (eventR r) * ((W.lawZ (eventR r))⁻¹ * ∫⁻ ξ in eventR r, bdyLen r ξ ∂W.lawZ) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hfin, one_mul]
  rw [this]
  exact ENNReal.mul_lt_top hfin.lt_top h

end BipolarUniversality.Sec7Base

end
