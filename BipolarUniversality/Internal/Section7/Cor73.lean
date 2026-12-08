module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor73Class
public import BipolarUniversality.Internal.Section7.Cor73Transfer
public import BipolarUniversality.Internal.Section7.HatLdpUpper
public import BipolarUniversality.Internal.Section7.HatLdpLower
public import BipolarUniversality.Internal.Section7.HatSdpLower
public import BipolarUniversality.Frozen.Defs.IsRightBdyVtx
public import BipolarUniversality.Frozen.Defs.uTiltedLaw
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# Corollary 7.3: assembly from Lemmas 7.4 to 7.8

`cor_7_3_of_lemma_7_8` has the conclusion of the frozen `cor_7_3` verbatim.  The four hat-stage events of
Lemmas 7.5 to 7.8 (each with failure probability `δ/4`) are transferred to `uTiltedLaw W r` through the atoms of
Lemma 7.4 (`hat_transfer_class`), after translating hat-stage distances to the class-level `geodLen?` and to
representatives (`hat_class_geod`, `hat_class_bullet3`); `C` is the maximum of the four constants.  Lemma 7.8
enters as the hypothesis `h78`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory
open DirectedDistances.PlanarMap (MapVertex)

/-- **Corollary 7.3, conditional on Lemma 7.8** (`h78` is the statement of `lemma_7_8`). -/
theorem cor_7_3_of_lemma_7_8
    (h78 : ∀ (W : Weights) (μ : Measure (ℕ → Step)), IsQuadrantLaw W 0 μ → ∀ ε : ℝ, 0 < ε →
      ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
        1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
          ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
            XDPKind.sdp.dist x y ≤
              (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)})
    (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (uTiltedLaw W r).real {m : MRightMarked r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2.1 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2.1 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2.1 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ℕ → Step), IsQuadrantLaw W 0 μ :=
    ⟨_, BipolarBusemann.Internal.Walk.isQuadrantLaw_Phat W 0⟩
  set q : ℝ := δ / 4 with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨A5, hA5, h5⟩ := lemma_7_5 W μ hμ q hq0
  obtain ⟨A6, hA6, h6⟩ := lemma_7_6 W μ hμ q hq0
  obtain ⟨A7, hA7, h7⟩ := lemma_7_7 W μ hμ q hq0
  obtain ⟨A8, hA8, h8⟩ := h78 W μ hμ q hq0
  set C : ℝ := max (max A5 A6) (max A7 A8) with hC
  have hC5 : A5 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC6 : A6 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC7 : A7 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC8 : A8 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le hA5 hC5, fun r hr => ?_⟩
  set x : ℝ := (r : ℝ) ^ (2 / dL (gammaOf W)) with hx
  set y : ℝ := (r : ℝ) ^ (2 / dS (gammaOf W)) with hy
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hprob := Sec7Base.def_7_2_prob_proof W r hr
  set ν := uTiltedLaw W r with hν
  -- the four class sets
  set G5 : Set (MRightMarked r) := {p | ∃ h : ℕ, geodLen? XDPKind.ldp p.2.2.1 = some h ∧
    (h : ℝ) ≤ A5 * x} with hG5
  set G6 : Set (MRightMarked r) := {p | ∃ h : ℕ, geodLen? XDPKind.ldp p.2.2.1 = some h ∧
    A6⁻¹ * x ≤ h} with hG6
  set G8 : Set (MRightMarked r) := {p | ∃ h : ℕ, geodLen? XDPKind.sdp p.2.2.1 = some h ∧
    (h : ℝ) ≤ A8 * y} with hG8
  set G7 : Set (MRightMarked r) := {p | ∀ M : Rep p.1 p.2.1 r,
    Quotient.mk (isoSetoid p.1 p.2.1 r) M = p.2.2.1 →
      ∃ s y' : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y' ∧
        (((⌈A7⁻¹ * y⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist s y'} with hG7
  have hk_eq : ∀ {k k' : ℕ}, ((k + 1 : ℕ) : ℕ∞) = ((k' + 1 : ℕ) : ℕ∞) → k = k' := fun h => by
    have := Nat.cast_injective (R := ℕ∞) h
    omega
  have hT5 : 1 - q ≤ ν.real G5 := by
    refine (h5 r hr).trans (hat_transfer_class W μ hμ r hr _ G5 ?_)
    rintro ζ ⟨k, hk, hdist⟩ hL hR p ⟨k', hk', hkr, -⟩
    obtain rfl := hk_eq (hk.symm.trans hk')
    obtain ⟨h, hgl, hd⟩ := hat_class_geod hL hR hr hk hkr XDPKind.ldp
    refine ⟨h, hgl, ?_⟩
    have h1 := hdist ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl
    rw [hd ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl] at h1
    have h2 : h ≤ ⌊A5 * x⌋₊ := by exact_mod_cast h1
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
  have hT6 : 1 - q ≤ ν.real G6 := by
    refine (h6 r hr).trans (hat_transfer_class W μ hμ r hr _ G6 ?_)
    rintro ζ ⟨k, hk, hdist⟩ hL hR p ⟨k', hk', hkr, -⟩
    obtain rfl := hk_eq (hk.symm.trans hk')
    obtain ⟨h, hgl, hd⟩ := hat_class_geod hL hR hr hk hkr XDPKind.ldp
    refine ⟨h, hgl, ?_⟩
    have h1 := hdist ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl
    rw [hd ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl] at h1
    have h2 : ⌈A6⁻¹ * x⌉₊ ≤ h := by exact_mod_cast h1
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h2)
  have hT8 : 1 - q ≤ ν.real G8 := by
    refine (h8 r hr).trans (hat_transfer_class W μ hμ r hr _ G8 ?_)
    rintro ζ ⟨k, hk, hdist⟩ hL hR p ⟨k', hk', hkr, -⟩
    obtain rfl := hk_eq (hk.symm.trans hk')
    obtain ⟨h, hgl, hd⟩ := hat_class_geod hL hR hr hk hkr XDPKind.sdp
    refine ⟨h, hgl, ?_⟩
    have h1 := hdist ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl
    rw [hd ⟨endId ζ 0 false, endId_zero_lt_stage ζ k⟩ ⟨endId ζ k true, endId_lt_stage ζ k true⟩
      rfl rfl] at h1
    have h2 : h ≤ ⌊A8 * y⌋₊ := by exact_mod_cast h1
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
  have hT7 : 1 - q ≤ ν.real G7 := by
    refine (h7 r hr).trans (hat_transfer_class W μ hμ r hr _ G7 ?_)
    rintro ζ ⟨k, hk, hex⟩ hL hR p ⟨k', hk', hkr, -⟩
    obtain rfl := hk_eq (hk.symm.trans hk')
    exact hat_class_bullet3 hL hkr hex
  -- union bound
  have hm : ∀ S : Set (MRightMarked r), MeasurableSet S := fun S => MeasurableSpace.measurableSet_top
  have hc : ∀ S : Set (MRightMarked r), ν.real Sᶜ = 1 - ν.real S := fun S =>
    probReal_compl_eq_one_sub (hm S)
  set T : Set (MRightMarked r) := {m : MRightMarked r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2.1 = some h ∧
          C⁻¹ * x ≤ h ∧ (h : ℝ) ≤ C * x) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2.1 = some h ∧ (h : ℝ) ≤ C * y) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2.1 →
          ∃ s y' : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y' ∧
            (((⌈C⁻¹ * y⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist s y')} with hT
  have hsub : G5 ∩ G6 ∩ G7 ∩ G8 ⊆ T := by
    rintro p ⟨⟨⟨h5', h6'⟩, h7'⟩, h8'⟩
    obtain ⟨a, ha, ha'⟩ := h5'
    obtain ⟨b, hb, hb'⟩ := h6'
    obtain ⟨c, hc', hc''⟩ := h8'
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    refine ⟨⟨a, ha, ?_, ?_⟩, ⟨c, hc', ?_⟩, ?_⟩
    · refine le_trans ?_ hb'
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hC6) hx0
    · exact ha'.trans (mul_le_mul_of_nonneg_right hC5 hx0)
    · exact hc''.trans (mul_le_mul_of_nonneg_right hC8 hy0)
    · intro M hM
      obtain ⟨s, y', hs, hy', hd⟩ := h7' M hM
      refine ⟨s, y', hs, hy', le_trans ?_ hd⟩
      have : ⌈C⁻¹ * y⌉₊ ≤ ⌈A7⁻¹ * y⌉₊ :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hC7) hy0)
      exact_mod_cast this
  have hU : ν.real (G5 ∩ G6 ∩ G7 ∩ G8)ᶜ ≤ ν.real G5ᶜ + ν.real G6ᶜ + ν.real G7ᶜ + ν.real G8ᶜ := by
    rw [Set.compl_inter, Set.compl_inter, Set.compl_inter]
    have a1 := measureReal_union_le (μ := ν) (G5ᶜ ∪ G6ᶜ ∪ G7ᶜ) G8ᶜ
    have a2 := measureReal_union_le (μ := ν) (G5ᶜ ∪ G6ᶜ) G7ᶜ
    have a3 := measureReal_union_le (μ := ν) G5ᶜ G6ᶜ
    linarith
  have hmono : ν.real (G5 ∩ G6 ∩ G7 ∩ G8) ≤ ν.real T :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have := hc (G5 ∩ G6 ∩ G7 ∩ G8)
  have := hc G5
  have := hc G6
  have := hc G7
  have := hc G8
  show 1 - δ ≤ ν.real T
  linarith

end BipolarUniversality.Section7

end
