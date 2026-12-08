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
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge
public import BipolarUniversality.Frozen.Defs.IsLRHeadVtx
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Internal.Section7.Cor112
public import BipolarUniversality.Internal.Section7.Cor113Rev
public import BipolarUniversality.Internal.Section7.CellSdpLower

/-!
# Corollary 1.13 (packet S7-G): assembly

`cor_1_13_of_cellSdpUpper1` is the statement of the frozen `cor_1_13` (binders and conclusion verbatim),
proved from the SDP upper bound for bullet 1 (for `W`, and for `W.dual` through the reversal
`bullet2_of_bullet1_dual` for bullet 2) and the committed lower bound `cellSdpLower` for bullet 3, each with
failure probability `δ/3`, a common constant `C = max C₁ C₂ C₃`, and a union bound; the three events are
measurable because they depend on `ξ(1), …, ξ(n)` only.  The upper bound is a hypothesis `hup` of this
conditional helper.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- **Corollary 1.13, conditional on the SDP upper bound** (the statement of the frozen `cor_1_13`, with the
upper bound `hup` for bullet 1, valid for all weights, as an extra hypothesis). -/
theorem cor_1_13_of_cellSdpUpper1
    (hup : ∀ (W' : Weights) (δ' : ℝ), 0 < δ' →
      ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
        1 - δ' / 3 ≤ W'.lawZ.real {ξ : ℤ → Step |
          ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
            HasOutEdge (stage ξ 0 n) x.1 →
            ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
              XDPKind.sdp.dist x y ≤
                (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W'))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)})
    (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} := by
  obtain ⟨C1, hC1, hb1⟩ := hup W δ hδ
  obtain ⟨C2, hC2, hb2⟩ := bullet2_of_bullet1_dual W (δ / 3) (hup W.dual δ hδ)
  obtain ⟨C3, hC3, hb3⟩ := cellSdpLower W δ hδ
  refine ⟨max C1 (max C2 C3), lt_max_of_lt_left hC1, fun n hn => ?_⟩
  set C : ℝ := max C1 (max C2 C3) with hC
  have hC1C : C1 ≤ C := le_max_left _ _
  have hC2C : C2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3C : C3 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  set p : ℝ := (n : ℝ) ^ (1 / dS (gammaOf W)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set A1 : Set (ℤ → Step) := {ξ | ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
    HasOutEdge (stage ξ 0 n) x.1 →
    ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
      XDPKind.sdp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} with hA1
  set A2 : Set (ℤ → Step) := {ξ | ∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
    HasInEdge (stage ξ 0 n) y.1 →
    ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
      XDPKind.sdp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} with hA2
  set A3 : Set (ℤ → Step) := {ξ | ∃ x y : StageVtx (stage ξ 0 n),
    x.1 = ((stage ξ 0 n).edge 0).tail ∧ IsLRHeadVtx (stage ξ 0 n) y.1 ∧
      (((⌈C⁻¹ * p⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist x y} with hA3
  have hA1m : MeasurableSet A1 := measurableSet_stage_event
    (fun s => ∀ x : StageVtx s, IsLowerBdyVtx s x.1 → HasOutEdge s x.1 →
      ∃ y : StageVtx s, IsUpperBdyVtx s y.1 ∧
        XDPKind.sdp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) n
  have hA2m : MeasurableSet A2 := measurableSet_stage_event
    (fun s => ∀ y : StageVtx s, IsUpperBdyVtx s y.1 → HasInEdge s y.1 →
      ∃ x : StageVtx s, IsLowerBdyVtx s x.1 ∧
        XDPKind.sdp.dist x y ≤ (((⌊C * p⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) n
  have hA3m : MeasurableSet A3 := measurableSet_stage_event
    (fun s => ∃ x y : StageVtx s, x.1 = (s.edge 0).tail ∧ IsLRHeadVtx s y.1 ∧
      (((⌈C⁻¹ * p⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist x y) n
  have hfl : ∀ C' : ℝ, C' ≤ C → ⌊C' * p⌋₊ ≤ ⌊C * p⌋₊ := fun C' h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right h hp0)
  have hP1 : 1 - δ / 3 ≤ W.lawZ.real A1 := by
    refine (hb1 n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro ξ hξ x hx hxo
    obtain ⟨y, hy, hd⟩ := hξ x hx hxo
    refine ⟨y, hy, le_trans hd ?_⟩
    exact_mod_cast hfl C1 hC1C
  have hP2 : 1 - δ / 3 ≤ W.lawZ.real A2 := by
    refine (hb2 n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro ξ hξ y hy hyi
    obtain ⟨x, hx, hd⟩ := hξ y hy hyi
    refine ⟨x, hx, le_trans hd ?_⟩
    exact_mod_cast hfl C2 hC2C
  have hP3 : 1 - δ / 3 ≤ W.lawZ.real A3 := by
    refine (hb3 n hn).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    rintro ξ ⟨x, y, hx, hy, hxy⟩
    refine ⟨x, y, hx, hy, le_trans ?_ hxy⟩
    have : ⌈C⁻¹ * p⌉₊ ≤ ⌈C3⁻¹ * p⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hC3C) hp0)
    exact_mod_cast this
  have hset : {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} = A1 ∩ (A2 ∩ A3) := rfl
  rw [hset]
  have h1 := probReal_compl_eq_one_sub (μ := W.lawZ) (hA1m.inter (hA2m.inter hA3m))
  have h2 := probReal_compl_eq_one_sub (μ := W.lawZ) hA1m
  have h3 := probReal_compl_eq_one_sub (μ := W.lawZ) hA2m
  have h4 := probReal_compl_eq_one_sub (μ := W.lawZ) hA3m
  have h5 := measureReal_union_le (μ := W.lawZ) A1ᶜ (A2ᶜ ∪ A3ᶜ)
  have h6 := measureReal_union_le (μ := W.lawZ) A2ᶜ A3ᶜ
  rw [Set.compl_inter, Set.compl_inter] at h1
  linarith

end BipolarUniversality.Section7
