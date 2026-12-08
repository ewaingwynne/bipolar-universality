module

public import Mathlib
public import BipolarUniversality.Infrastructure.Walk7.WalkTails
public import BipolarUniversality.Internal.Sec7Base.Stopping
public import BipolarBusemann.Frozen.Walk.Weights_lawN
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Internal.LocalLimit.AssemblyTransfer
public import BipolarBusemann.Internal.KMSW.Lemma218Hit
public import BipolarBusemann.Internal.Walk.Renewal

/-!
# Step-level ladder/hitting estimates for the quadrant-free walk `Z = (L, R)` (I1, I2, packet S7-T)

Transfers of `Infrastructure/Walk7/WalkTails` to the `Step`-valued one-sided walk `ζ : ℕ → Step` with law
`W.lawN` (i.i.d. `W.nu`), and to `ξ : ℤ → Step` with law `W.lawZ` through `twoToOne`.

* `τ_{-m} = ladderTime m (phiL ζ)` (strict descending ladder epochs of `L`, [BGW26a, Lemma 4.3]),
* `τ_r = tauS r ζ = hitEq r (-R)` (and `tauR r ξ = tauS r (twoToOne ξ)`).

API (`W : Weights`, `P = W.lawN`; `Pz = W.lawZ`).

* `lawN_ladderTime_tail`, `lawN_tauS_tail`:
  `∃ C > 0, ∀ m (r ≥ 1) n ≥ 1, P(n < τ) ≤ C m (r) / √n`.
* `lawN_ladderTime_tight`, `lawN_tauS_tight`:
  `∀ ε > 0, ∃ A ≥ 1, ∀ r ≥ 1, 1 - ε ≤ P(⌊A⁻¹ r²⌋ < τ_r ∧ τ_r ≤ ⌊A r²⌋)`
  (and `_upper`, `_lower` one-sided forms).
* `lawZ_tauR_tight`, `lawZ_tauR_tail`: the same for `tauR r ξ` under `W.lawZ`.
* `lawN_maximal_L`, `lawN_maximal_R`: `∃ σ2 ≥ 0, ∀ a > 0, ∀ n ≥ 1,
  P(∃ k ≤ n, a √n ≤ |L(k)|) ≤ σ2 / a²` (Kolmogorov/Doob), and the same for `R`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
open BipolarUniversality.Walk7 BipolarUniversality.Sec7Base

instance instProbLawN (W : Weights) : IsProbabilityMeasure W.lawN := by
  unfold Weights.lawN; infer_instance

theorem real_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {F : α → β} (hF : Measurable F) (h : μ.map F = ν) {S : Set β}
    (hS : MeasurableSet S) : μ.real (F ⁻¹' S) = ν.real S := by
  rw [Measure.real, Measure.real, ← h, Measure.map_apply hF hS]

theorem measurableSet_lt_of_stopping {T : (ℕ → ℤ) → ℕ∞} (hT : IsCoordStoppingTime T) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) < T ω} := by
  have : {ω | (n : ℕ∞) < T ω} = {ω | T ω ≤ (n : ℕ∞)}ᶜ := by ext ω; simp [not_le]
  rw [this]; exact (measurableSet_le_of_stopping hT n).compl

section L

variable (W : Weights)

theorem lawN_ladderTime_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ n : ℕ, 1 ≤ n →
      W.lawN.real {ζ | (n : ℕ∞) < ladderTime m (phiL ζ)} ≤ C * m / √n := by
  obtain ⟨C, hC, hb⟩ := exists_ladderTime_tail (p := W.nu.map Lstep)
  refine ⟨C, hC, fun m n hn => ?_⟩
  have := real_preimage_eq measurable_phiL (map_lawN W)
    (measurableSet_lt_of_stopping (isCoordStoppingTime_ladderTime m) n)
  exact (le_of_eq this).trans (hb m n hn)

theorem lawN_tauS_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n →
      W.lawN.real {ζ | (n : ℕ∞) < tauS r ζ} ≤ C * r / √n := by
  obtain ⟨C, hC, hb⟩ := exists_hitEq_tail (p := W.nu.map negR)
  refine ⟨C, hC, fun r hr n hn => ?_⟩
  have := real_preimage_eq measurable_phiR (map_lawN_phiR W)
    (measurableSet_lt_of_stopping (isCoordStoppingTime_hitEq r) n)
  exact (le_of_eq this).trans (hb r hr n hn)

theorem lawN_ladderTime_lower {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    W.lawN.real {ζ | ladderTime m (phiL ζ) ≤ (n : ℕ∞)} ≤
      n * stepVar (W.nu.map Lstep) / (m : ℝ) ^ 2 := by
  have := real_preimage_eq measurable_phiL (map_lawN W)
    (measurableSet_le_of_stopping (isCoordStoppingTime_ladderTime m) n)
  exact (le_of_eq this).trans (ladderTime_lower_le hm n)

theorem lawN_tauS_lower {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    W.lawN.real {ζ | tauS r ζ ≤ (n : ℕ∞)} ≤ n * stepVar (W.nu.map negR) / (r : ℝ) ^ 2 := by
  have := real_preimage_eq measurable_phiR (map_lawN_phiR W)
    (measurableSet_le_of_stopping (isCoordStoppingTime_hitEq r) n)
  exact (le_of_eq this).trans (hitEq_lower_le hr n)

theorem stepVar_nonneg' (p : Measure ℤ) : 0 ≤ stepVar p := integral_nonneg fun _ => sq_nonneg _

theorem lawN_ladderTime_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ W.lawN.real {ζ | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < ladderTime r (phiL ζ) ∧
        ladderTime r (phiL ζ) ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨C, hC, hb⟩ := lawN_ladderTime_tail W
  refine tight_two_sided (P := W.lawN) (τ := fun r ζ => ladderTime r (phiL ζ)) hC.le
    (stepVar_nonneg' (W.nu.map Lstep)) ?_ (fun r _ n hn => hb r n hn)
    (fun r hr n => lawN_ladderTime_lower W hr n) hε
  intro r n
  exact measurable_phiL (measurableSet_le_of_stopping (isCoordStoppingTime_ladderTime r) n)

theorem lawN_tauS_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ W.lawN.real {ζ | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauS r ζ ∧
        tauS r ζ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨C, hC, hb⟩ := lawN_tauS_tail W
  refine tight_two_sided (P := W.lawN) (τ := fun r ζ => tauS r ζ) hC.le
    (stepVar_nonneg' (W.nu.map negR)) ?_ hb
    (fun r hr n => lawN_tauS_lower W hr n) hε
  intro r n
  exact measurable_phiR (measurableSet_le_of_stopping (isCoordStoppingTime_hitEq r) n)

theorem lawN_ladderTime_tight_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      W.lawN.real {ζ | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < ladderTime r (phiL ζ)} ≤ ε := by
  obtain ⟨C, hC, hb⟩ := lawN_ladderTime_tail W
  exact tight_upper (P := W.lawN) (τ := fun r ζ => ladderTime r (phiL ζ)) hC.le
    (fun r _ n hn => hb r n hn) hε

theorem lawN_tauS_tight_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      W.lawN.real {ζ | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauS r ζ} ≤ ε := by
  obtain ⟨C, hC, hb⟩ := lawN_tauS_tail W
  exact tight_upper (P := W.lawN) (τ := fun r ζ => tauS r ζ) hC.le hb hε

theorem lawN_ladderTime_tight_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      W.lawN.real {ζ | ladderTime r (phiL ζ) ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε :=
  tight_lower (P := W.lawN) (τ := fun r ζ => ladderTime r (phiL ζ))
    (stepVar_nonneg' (W.nu.map Lstep)) (fun _ hr n => lawN_ladderTime_lower W hr n) hε

theorem lawN_tauS_tight_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      W.lawN.real {ζ | tauS r ζ ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε :=
  tight_lower (P := W.lawN) (τ := fun r ζ => tauS r ζ)
    (stepVar_nonneg' (W.nu.map negR)) (fun _ hr n => lawN_tauS_lower W hr n) hε

/-! ### Two-sided law: `tauR r ξ` -/

theorem lawZ_tauR_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n →
      W.lawZ.real {ξ | (n : ℕ∞) < tauR r ξ} ≤ C * r / √n := by
  obtain ⟨C, hC, hb⟩ := lawN_tauS_tail W
  refine ⟨C, hC, fun r hr n hn => ?_⟩
  have hS : MeasurableSet {ζ : ℕ → Step | (n : ℕ∞) < tauS r ζ} := by
    have : {ζ : ℕ → Step | (n : ℕ∞) < tauS r ζ} = phiR ⁻¹' {ω | (n : ℕ∞) < hitEq r ω} := rfl
    rw [this]; exact measurable_phiR (measurableSet_lt_of_stopping (isCoordStoppingTime_hitEq r) n)
  have := real_preimage_eq (measurePreserving_twoToOne W).measurable
    (measurePreserving_twoToOne W).map_eq hS
  have e : {ξ : ℤ → Step | (n : ℕ∞) < tauR r ξ} = twoToOne ⁻¹' {ζ | (n : ℕ∞) < tauS r ζ} := by
    ext ξ; simp [tauR_eq_tauS]
  rw [e]; exact (le_of_eq this).trans (hb r hr n hn)

theorem lawZ_tauR_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ W.lawZ.real {ξ | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauR r ξ ∧
        tauR r ξ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨A, hA, h⟩ := lawN_tauS_tight W hε
  refine ⟨A, hA, fun r hr => ?_⟩
  have hS : MeasurableSet {ζ : ℕ → Step | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauS r ζ ∧
        tauS r ζ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
    have : {ζ : ℕ → Step | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauS r ζ ∧
        tauS r ζ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} =
        phiR ⁻¹' ({ω | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hitEq r ω} ∩
          {ω | hitEq r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)}) := rfl
    rw [this]
    exact measurable_phiR ((measurableSet_lt_of_stopping (isCoordStoppingTime_hitEq r) _).inter
      (measurableSet_le_of_stopping (isCoordStoppingTime_hitEq r) _))
  have := real_preimage_eq (measurePreserving_twoToOne W).measurable
    (measurePreserving_twoToOne W).map_eq hS
  have e : {ξ : ℤ → Step | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauR r ξ ∧
        tauR r ξ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} =
      twoToOne ⁻¹' {ζ | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < tauS r ζ ∧
        tauS r ζ ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
    ext ξ; simp [tauR_eq_tauS]
  rw [e, this]; exact h r hr

/-! ### Kolmogorov / Doob at the Step level -/

theorem lawN_maximal_L :
    ∃ σ2 : ℝ, 0 ≤ σ2 ∧ ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      W.lawN.real {ζ | ∃ k, k ≤ n ∧ a * √n ≤ |((ZwalkN ζ k).1 : ℝ)|} ≤ σ2 / a ^ 2 := by
  refine ⟨stepVar (W.nu.map Lstep), stepVar_nonneg' _, fun a ha n hn => ?_⟩
  have hS : MeasurableSet {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
    have : {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} =
        ⋃ k ∈ Finset.range (n + 1), {ω | a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
      · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (WalkTail.measurable_walkSum' k))
  have := real_preimage_eq measurable_phiL (map_lawN W) hS
  have e : {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * √n ≤ |((ZwalkN ζ k).1 : ℝ)|} =
      phiL ⁻¹' {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
    ext ζ; simp [walkSum_phiL]
  rw [e, this]
  exact kolmogorov_sqrt ha hn

theorem lawN_maximal_R :
    ∃ σ2 : ℝ, 0 ≤ σ2 ∧ ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      W.lawN.real {ζ | ∃ k, k ≤ n ∧ a * √n ≤ |((ZwalkN ζ k).2 : ℝ)|} ≤ σ2 / a ^ 2 := by
  refine ⟨stepVar (W.nu.map negR), stepVar_nonneg' _, fun a ha n hn => ?_⟩
  have hS : MeasurableSet {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
    have : {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} =
        ⋃ k ∈ Finset.range (n + 1), {ω | a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
      · rintro ⟨k, hk, hb⟩; exact ⟨k, by omega, hb⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (WalkTail.measurable_walkSum' k))
  have := real_preimage_eq measurable_phiR (map_lawN_phiR W) hS
  have e : {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * √n ≤ |((ZwalkN ζ k).2 : ℝ)|} =
      phiR ⁻¹' {ω : ℕ → ℤ | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} := by
    ext ζ; simp [walkSum_phiR]
  rw [e, this]
  exact kolmogorov_sqrt ha hn

end L

end BipolarUniversality.Section7
