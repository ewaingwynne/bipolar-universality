/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.ZhatBlock
public import BipolarUniversality.Internal.FuncEq.YHat

/-!
# The law of `A` given `E^k_{ij}` (design step 7, packet P6b)

Route: `A = -Y(J)` identically (`Afun_eq_neg_busLimY`), `Y = bdPhi (Ẑ)` almost surely (`ae_Y_eq_bdPhi`), and
`E^k_{ij}` is independent of `Ẑ` at the walk level (`lawN_EsetN_inter_zhat`), so that

`P(E^k_{ij} ∩ {A ∈ S}) = P(E^k_{ij}) · P(-Y(i+1-k) ∈ S)` (`lawZ_EEvent_inter_Afun`),

and the conditional law of `A` given `E^k_{ij}` is the law of `-Y(i+1-k)` (`cond_Afun_eq`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory
open scoped ENNReal

theorem ae_goodSeq_shift (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ZlGoodSeq (shiftSeq ξ 0) := by
  have h := zl_ae_goodSeq W
  rw [← zl_map_shift0 W] at h
  exact ae_of_ae_map zl_measurable_shift0.aemeasurable h

/-- Almost surely `Y(m) = bdPhi (Ẑ) m`, with `Ẑ` made total (`ZlZhatT`). -/
theorem ae_busLimY_eq_bdPhi_zhat (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : ℕ, busLimY X (shiftSeq ξ 0) m = bdPhi X (ZlZhatT (shiftSeq ξ 0)) m := by
  have hY := ae_Y_eq_bdPhi W X (fun ξ k => busLimY X (shiftSeq ξ 0) k) (by
    filter_upwards [BipolarBusemann.Internal.Section4.ae_prop18_y W X] with ξ h using h.2)
  filter_upwards [hY, ae_goodSeq_shift W] with ξ h1 hG m
  have : ZlZhatT (shiftSeq ξ 0) = Zhat (shiftSeq ξ 0) := by simp [ZlZhatT, hG]
  rw [this, ← h1]

theorem measurableSet_EEvent (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    MeasurableSet (BipolarUniversality.EEvent k i j : Set (ℤ → Step)) := by
  have e : (BipolarUniversality.EEvent k i j : Set (ℤ → Step)) =
      (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' EsetN k i j := by
    ext ξ; exact mem_EEvent_iff k i j hk hki ξ
  rw [e]
  exact zl_measurable_shift0 (measurableSet_EsetN k i j)

/-- **Law of `A` on `E^k_{ij}`.**  `P(E^k_{ij} ∩ {-Y(i+1-k) ∈ S}) = P(E^k_{ij}) P(-Y(i+1-k) ∈ S)`. -/
theorem lawZ_EEvent_inter_negY (W : Weights) (X : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    (S : Set ℤ) :
    W.lawZ (BipolarUniversality.EEvent k i j ∩
        {ξ | -busLimY X (shiftSeq ξ 0) (i + 1 - k) ∈ S}) =
      W.lawZ (BipolarUniversality.EEvent k i j) *
        W.lawZ {ξ | -busLimY X (shiftSeq ξ 0) (i + 1 - k) ∈ S} := by
  set m := i + 1 - k with hm
  set BS : Set (ℕ → Step) := {z | -bdPhi X z m ∈ S} with hBS
  have hBSm : MeasurableSet BS := by
    have : Measurable fun z : ℕ → Step => -bdPhi X z m :=
      ((measurable_pi_apply m).comp (measurable_bdPhi X)).neg
    exact this (MeasurableSet.of_discrete (s := S))
  have hCm : MeasurableSet (ZlZhatT ⁻¹' BS) := (zl_measurable_ZhatT W) hBSm
  have hT : ({ξ | -busLimY X (shiftSeq ξ 0) m ∈ S} : Set (ℤ → Step)) =ᵐ[W.lawZ]
      (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' (ZlZhatT ⁻¹' BS) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_busLimY_eq_bdPhi_zhat W X] with ξ h
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hBS, h m]
  have hE : (BipolarUniversality.EEvent k i j : Set (ℤ → Step)) =
      (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' EsetN k i j := by
    ext ξ; exact mem_EEvent_iff k i j hk hki ξ
  have hmap : ∀ {Q : Set (ℕ → Step)}, MeasurableSet Q →
      W.lawZ ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' Q) = W.lawN Q := fun {Q} hQ => by
    rw [← Measure.map_apply zl_measurable_shift0 hQ, zl_map_shift0]
  have h1 : W.lawZ (BipolarUniversality.EEvent k i j ∩ {ξ | -busLimY X (shiftSeq ξ 0) m ∈ S}) =
      W.lawN (EsetN k i j ∩ ZlZhatT ⁻¹' BS) := by
    rw [measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) hT), hE,
      ← Set.preimage_inter]
    exact hmap ((measurableSet_EsetN k i j).inter hCm)
  have h2 : W.lawZ {ξ | -busLimY X (shiftSeq ξ 0) m ∈ S} = W.lawN (ZlZhatT ⁻¹' BS) := by
    rw [measure_congr hT]; exact hmap hCm
  have h3 : W.lawZ (BipolarUniversality.EEvent k i j) = W.lawN (EsetN k i j) := by
    rw [hE]; exact hmap (measurableSet_EsetN k i j)
  rw [h1, h2, h3]
  exact lawN_EsetN_inter_zhat W k i j hk hki hBSm

/-- **`P(E^k_{ij} ∩ {A ∈ S}) = P(E^k_{ij}) P(-Y(i+1-k) ∈ S)`.** -/
theorem lawZ_EEvent_inter_Afun (W : Weights) (X : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    (S : Set ℤ) :
    W.lawZ (BipolarUniversality.EEvent k i j ∩ {ξ | Afun X ξ (i + 1 - k) ∈ S}) =
      W.lawZ (BipolarUniversality.EEvent k i j) *
        W.lawZ {ξ | -busLimY X (shiftSeq ξ 0) (i + 1 - k) ∈ S} := by
  simp only [Afun_eq_neg_busLimY]
  exact lawZ_EEvent_inter_negY W X k i j hk hki S

/-- **The conditional law of `A` given `E^k_{ij}` is the law of `-Y(i+1-k)`.** -/
theorem cond_Afun_eq (W : Weights) (X : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    (hpos : W.lawZ (BipolarUniversality.EEvent k i j) ≠ 0) (S : Set ℤ) :
    ProbabilityTheory.cond W.lawZ (BipolarUniversality.EEvent k i j) {ξ | Afun X ξ (i + 1 - k) ∈ S} =
      W.lawZ {ξ | -busLimY X (shiftSeq ξ 0) (i + 1 - k) ∈ S} := by
  haveI : IsProbabilityMeasure W.lawZ := show IsProbabilityMeasure (Measure.infinitePi _) from inferInstance
  rw [ProbabilityTheory.cond_apply (measurableSet_EEvent k i j hk hki),
    lawZ_EEvent_inter_Afun W X k i j hk hki S, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

end BipolarUniversality.FuncEq
end
