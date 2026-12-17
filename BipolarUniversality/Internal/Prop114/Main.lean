module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarUniversality.Frozen.Defs.diamL
public import BipolarUniversality.Frozen.Defs.diamS
public import BipolarUniversality.Frozen.Defs.maxDrawup
public import BipolarUniversality.Frozen.Defs.DiagWeights_sigmaL
public import BipolarUniversality.Frozen.Anchors.lemma_8_2
public import BipolarUniversality.Internal.Prop114.Compare

/-!
# Proof of Proposition 1.14 (diameters of the `γ = 0` KMSW cell)

`paper.txt:L5165-5193`.  Route: Lemma 8.2 gives `diam = 1 + D_n` almost surely; the polygonal path of
the rescaled walk `L⁰` converges to `(σ_L B, 0)` (Donsker, via the generic planar theorem of
`bipolar-busemann`); the maximal drawup is continuous on `C(ℝ≥0, ℝ × ℝ)` (arXiv:2612.18916v1, p. 80); `D_n/√n` is
within `o(1)` in probability of the drawup of the polygonal path; and the `1/√n` correction is
Slutsky.  The statement `prop_1_14_proof` is the frozen statement of `BipolarUniversality.prop_1_14`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Prop114

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian Filter

theorem Gfun_limZ (σ : ℝ) (hσ : 0 ≤ σ) (f : ContPath) :
    Gfun (limZ σ f) = σ * maxDrawup f := by
  unfold Gfun
  rw [maxDrawup_eq]
  exact DU_const_mul hσ f.1

theorem tendstoInDistribution_Vn (D : DiagWeights) :
    TendstoInDistribution (fun (n : ℕ) (ξ : ℤ → Step) => Vn n ξ) atTop
      (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure := by
  have hU := (donsker_poly D).continuous_comp continuous_Gfun
  have hU' : TendstoInDistribution (fun (n : ℕ) (ξ : ℤ → Step) => Un n ξ) atTop
      (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure :=
    hU.congr (fun n => Filter.EventuallyEq.refl _ _)
      (Filter.Eventually.of_forall fun f => Gfun_limZ D.sigmaL (Real.sqrt_nonneg _) f)
  exact tendstoInDistribution_of_tendstoInMeasure_sub (X := fun n => Un n) (fun n => Vn n) _ hU'
    (tendstoInMeasure_Vn_sub_Un D) (fun n => (measurable_Vn n).aemeasurable)

/-- `(1 + D_n)/√n`. -/
def diamRatio (n : ℕ) (ξ : ℤ → Step) : ℝ := (((1 + drawupMax ξ n).toNat : ℕ) : ℝ) / √(n : ℝ)

theorem diamRatio_sub_Vn (n : ℕ) (ξ : ℤ → Step) : diamRatio n ξ - Vn n ξ = (√(n : ℝ))⁻¹ := by
  have h0 := drawupMax_nonneg ξ n
  have : (((1 + drawupMax ξ n).toNat : ℕ) : ℝ) = 1 + ((drawupMax ξ n : ℤ) : ℝ) := by
    have h := Int.toNat_of_nonneg (show 0 ≤ 1 + drawupMax ξ n by omega)
    have h2 : (((1 + drawupMax ξ n).toNat : ℕ) : ℤ) = 1 + drawupMax ξ n := h
    have h3 : (((((1 + drawupMax ξ n).toNat : ℕ) : ℤ)) : ℝ) = (((1 + drawupMax ξ n : ℤ)) : ℝ) :=
      congrArg _ h2
    push_cast at h3 ⊢
    exact h3
  unfold diamRatio Vn
  rw [this]
  ring

theorem measurable_diamRatio (n : ℕ) : Measurable (diamRatio n) := by
  unfold diamRatio
  exact ((measurable_of_countable (fun z : ℕ => (z : ℝ))).comp
    ((measurable_of_countable (fun z : ℤ => z.toNat)).comp
      (measurable_const.add (measurable_drawupMax n)))).div_const _

theorem tendstoInDistribution_diamRatio (D : DiagWeights) :
    TendstoInDistribution (fun (n : ℕ) (ξ : ℤ → Step) => diamRatio n ξ) atTop
      (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub (X := fun n => Vn n) (fun n => diamRatio n) _
    (tendstoInDistribution_Vn D) ?_ (fun n => (measurable_diamRatio n).aemeasurable)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, (√(n : ℝ))⁻¹ < ε := hlim.eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  symm
  convert measure_empty (μ := D.lawZ) using 2
  ext ξ
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Set.mem_empty_iff_false,
    iff_false, not_le]
  rw [show diamRatio n ξ - Vn n ξ = (√(n : ℝ))⁻¹ from diamRatio_sub_Vn n ξ, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact hn

/-- **Proposition 1.14**, with exactly the statement of the frozen anchor
`BipolarUniversality.prop_1_14`. -/
theorem prop_1_14_proof (D : DiagWeights) :
    TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) =>
          (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure ∧
      TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure :=
  by
  have hW := tendstoInDistribution_diamRatio D
  have h82 := BipolarUniversality.lemma_8_2 D
  constructor
  · refine hW.congr (fun n => ?_) (Filter.Eventually.of_forall fun f => rfl)
    filter_upwards [h82] with ξ hξ
    rw [(hξ n).1]
    simp [diamRatio]
  · refine hW.congr (fun n => ?_) (Filter.Eventually.of_forall fun f => rfl)
    filter_upwards [h82] with ξ hξ
    rw [(hξ n).2]
    simp [diamRatio]

end BipolarUniversality.Prop114

end
