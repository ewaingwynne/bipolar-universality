module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Internal.Section7.CellLdpLower
public import BipolarUniversality.Internal.Section7.CellLdpUpper
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# Corollary 1.12 (packet S7-E): assembly

`cor_1_12_proof` is the statement of the frozen `cor_1_12` (binders and conclusion verbatim), proved from the
lower bound `cellLdpLower` (`1 - δ/2`) and the upper bound `cellLdpUpper` (`1 - δ/2`) with a common constant
`C = max C₁ C₂` and a union bound; the two events are measurable because they depend on `ξ(1), …, ξ(n)` only.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Any event about the stage map `M_{0,n}` is measurable, since it depends on `ξ(1), …, ξ(n)` only. -/
theorem measurableSet_stage_event (Q : KState → Prop) (n : ℕ) :
    MeasurableSet {ξ : ℤ → Step | Q (stage ξ 0 n)} := by
  let ext : (Fin n → Step) → ℕ → Step := fun w i => if h : i < n then w ⟨i, h⟩ else Step.east
  let F : (ℤ → Step) → (Fin n → Step) := fun ξ i => ξ ((i : ℕ) + 1)
  have hF : Measurable F := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have e : {ξ : ℤ → Step | Q (stage ξ 0 n)} = F ⁻¹' {w | Q (stageN (ext w) n)} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have : stage ξ 0 n = stageN (ext (F ξ)) n := by
      refine Meas.stageN_congr (fun i hi => ?_)
      simp only [shiftSeq, ext, F, hi, dite_true]
      congr 1
      ring
    rw [this]
  rw [e]
  exact hF (Set.to_countable _).measurableSet

/-- **Corollary 1.12** (the statement of the frozen `cor_1_12`). -/
theorem cor_1_12_proof (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} := by
  obtain ⟨C1, hC1, hlow⟩ := cellLdpLower W δ hδ hδ1
  obtain ⟨C2, hC2, hup⟩ := cellLdpUpper W δ hδ
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun n hn => ?_⟩
  set C : ℝ := max C1 C2 with hC
  have hC0 : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left C1 C2)
  set p : ℝ := (n : ℝ) ^ (1 / dL (gammaOf W)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set A : Set (ℤ → Step) := {ξ | ∃ x y : StageVtx (stage ξ 0 n),
    (((⌈C⁻¹ * p⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.ldp.dist x y} with hA
  set B : Set (ℤ → Step) := {ξ | ∀ x y : StageVtx (stage ξ 0 n),
    XDPKind.ldp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} with hB
  have hAm : MeasurableSet A := measurableSet_stage_event
    (fun s => ∃ x y : StageVtx s, (((⌈C⁻¹ * p⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.ldp.dist x y) n
  have hBm : MeasurableSet B := measurableSet_stage_event
    (fun s => ∀ x y : StageVtx s, XDPKind.ldp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) n
  have hPA : 1 - δ / 2 ≤ W.lawZ.real A := by
    refine (hlow n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    rintro ξ ⟨x, y, hxy⟩
    refine ⟨x, y, le_trans ?_ hxy⟩
    have : ⌈C⁻¹ * p⌉₊ ≤ ⌈C1⁻¹ * p⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (le_max_left C1 C2)) hp0)
    exact_mod_cast this
  have hPB : 1 - δ / 2 ≤ W.lawZ.real B := by
    refine (hup n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro ξ hξ x y
    refine le_trans (hξ x y) ?_
    have : ⌊C2 * p⌋₊ ≤ ⌊C * p⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hp0)
    exact_mod_cast this
  have hset : {ξ : ℤ → Step | (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} = A ∩ B := rfl
  rw [hset]
  have h1 := probReal_compl_eq_one_sub (μ := W.lawZ) (hAm.inter hBm)
  have h2 := probReal_compl_eq_one_sub (μ := W.lawZ) hAm
  have h3 := probReal_compl_eq_one_sub (μ := W.lawZ) hBm
  have h4 := measureReal_union_le (μ := W.lawZ) Aᶜ Bᶜ
  rw [Set.compl_inter] at h1
  linarith

end BipolarUniversality.Section7
