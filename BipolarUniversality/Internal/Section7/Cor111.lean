module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor111Comp
public import BipolarUniversality.Frozen.Defs.IsRightBdyVtx
public import BipolarUniversality.Frozen.Defs.leftTiltedLaw
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Maps.IsSourceV

/-!
# Corollary 1.11 from Corollary 7.3

`cor_1_11_of_cor_7_3` has the conclusion of the frozen `cor_1_11` verbatim, assuming (`h73`) the statement of
`cor_7_3` for all weights and all `δ`.  By `leftTilted_le_uTilted` the bad event of the left-tilted law has
probability at most `K` times that of the corresponding event of `uTiltedLaw`, `K = c_U⁻¹ ≥ 1`; apply Cor 7.3
with `δ/K`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (MapVertex)

/-- **Corollary 1.11, conditional on Corollary 7.3** (`h73` is the statement of `cor_7_3`). -/
theorem cor_1_11_of_cor_7_3
    (h73 : ∀ (W : Weights) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
        1 - δ ≤ (uTiltedLaw W r).real {m : MRightMarked r |
          (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2.1 = some h ∧
            C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧
              (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
          (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2.1 = some h ∧
            (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
          (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2.1 →
            ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
              (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
                XDPKind.sdp.dist s y)})
    (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (leftTiltedLaw W r).real {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by
  have hc := uConst_pos W
  have hc1 := uConst_le_one W
  set K : ℝ := (uConst W)⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv₀ hc |>.2 hc1
  have hK0 : 0 < K := by linarith
  obtain ⟨C, hC, hCr⟩ := h73 W (δ / K) (by positivity)
    (by rw [div_lt_one hK0]; linarith)
  refine ⟨C, hC, fun r hr => ?_⟩
  have hT := hCr r hr
  have hprobU := Sec7Base.def_7_2_prob_proof W r hr
  have hprobL := Sec7Base.def_1_10_prob_proof W r hr
  set S : Set (MRight r) := {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} with hS
  have hSm : MeasurableSet S := MeasurableSpace.measurableSet_top
  have hPm : MeasurableSet (forgetMark ⁻¹' S) := MeasurableSpace.measurableSet_top
  have h1 := leftTilted_le_uTilted W r Sᶜ
  rw [Set.preimage_compl] at h1
  set P : ℝ := (uTiltedLaw W r).real (forgetMark ⁻¹' S) with hP
  have hT' : 1 - δ / K ≤ P := hT
  have h2 : (leftTiltedLaw W r Sᶜ).toReal ≤ K * (uTiltedLaw W r (forgetMark ⁻¹' S)ᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : (uTiltedLaw W r (forgetMark ⁻¹' S)ᶜ).toReal = 1 - P :=
    probReal_compl_eq_one_sub hPm
  have h4 : (leftTiltedLaw W r Sᶜ).toReal = 1 - (leftTiltedLaw W r).real S :=
    probReal_compl_eq_one_sub hSm
  have h5 : K * (δ / K) = δ := by field_simp
  have h6 : K * (1 - P) ≤ K * (δ / K) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
  rw [h3] at h2
  rw [h4] at h2
  linarith

end BipolarUniversality.Section7

end
