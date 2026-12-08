/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.TailAlg
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
import BipolarUniversality.Frozen.Anchors.prop_2_1
import BipolarUniversality.Frozen.Anchors.prop_4_2_iii
import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
import BipolarUniversality.Internal.Sec5.Prop21
import BipolarUniversality.Internal.Sec5.Tauberian
import BipolarUniversality.Internal.Params.Rho

/-!
# Theorem 1.9 (va), tails of the increments: (1.14) and (5.41)

`paper.txt:L3355-3385`, PDF pp. 53-54.  From Proposition 2.1 (the Laplace expansions (2.2)/(2.3)) and
the Tauberian Lemma 5.9 (`tail_asymp_of_laplace`) we get, with `ν = d_L/2` and
`c_L = c_ℓ / Γ(1 - ν)`, the tail asymptotics of `-(X(1) - X(0))` with constant `c_L`
(`tail_increments`, (1.14)) and of `-(Y(1) - Y(0))` with constant `(σ_R/σ_L) c_L` ((5.41)).
-/

@[expose] public section

namespace BipolarUniversality.Sec5

variable {Ω : Type*} [MeasurableSpace Ω]

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology


theorem half_dL_mem (W : Weights) :
    0 < dL (gammaOf W) / 2 ∧ dL (gammaOf W) / 2 < 1 := by
  rw [dL_gammaOf_div_two]
  obtain ⟨h1, h2⟩ := BipolarUniversality.Params.rho_mem_Ioo W
  have hpi := Real.pi_pos
  have h3 : 0 < Real.arccos (-W.rho) := Real.arccos_pos.2 (by linarith)
  have h4 : Real.arccos (-W.rho) < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by linarith)
  have h5 : Real.arccos W.rho = Real.pi - Real.arccos (-W.rho) := by
    rw [Real.arccos_neg]; ring
  constructor
  · apply div_pos _ hpi; rw [h5]; linarith
  · rw [div_lt_one hpi, h5]; linarith

/-- Laplace transform of a variable with `Z ≤ -1` a.s. -/
theorem laplace_eq_ofReal (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℤ)
    (hZ : ∀ᵐ ξ ∂μ, Z ξ ≤ -1) (y : ℝ) :
    ∫ ξ, Complex.exp ((-Complex.I) * (Complex.I * (y : ℂ)) * ((Z ξ : ℤ) : ℂ)) ∂μ =
      ((∫ ξ, Real.exp (-y * (((-Z ξ).toNat : ℕ) : ℝ)) ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hZ] with ξ h
  have h1 : (((-Z ξ).toNat : ℕ) : ℤ) = -Z ξ := Int.toNat_of_nonneg (by omega)
  have h2 : (((-Z ξ).toNat : ℕ) : ℝ) = -((Z ξ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, h1]; push_cast; ring
  rw [h2]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show (-Complex.I) * (Complex.I * (y : ℂ)) = (y : ℂ) by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring]
  ring



/-- From a complex Laplace expansion to the tail constant. -/
theorem tailLim_of_laplace_expansion (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℤ)
    (hZm : Measurable Z) (hZ : ∀ᵐ ξ ∂μ, Z ξ ≤ -1) {ν c : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hc : 0 < c)
    (hexp : (fun y : ℝ => (∫ ξ, Complex.exp ((-Complex.I) * (Complex.I * (y : ℂ)) *
        ((Z ξ : ℤ) : ℂ)) ∂μ) - (1 - ((c * y ^ ν : ℝ) : ℂ)))
        =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ ν) :
    TailLim μ (fun ξ => -((Z ξ : ℤ) : ℝ)) ν (c / Real.Gamma (1 - ν)) := by
  have hNm : Measurable (fun ξ => (-Z ξ).toNat) :=
    (measurable_of_countable (fun z : ℤ => (-z).toNat)).comp hZm
  have h1 : (fun y : ℝ => (∫ ξ, Real.exp (-y * (((-Z ξ).toNat : ℕ) : ℝ)) ∂μ) - (1 - c * y ^ ν))
      =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ ν := by
    apply Complex.isLittleO_ofReal_left.1
    refine hexp.congr_left (fun y => ?_)
    rw [laplace_eq_ofReal μ Z hZ y]
    push_cast
    rfl
  have h2 := tail_asymp_of_laplace (μ := μ) hNm hν0 hν1 hc h1
  have h3 := (tailAsymp_iff μ (fun ξ => (((-Z ξ).toNat : ℕ) : ℝ)) ν (c / Real.Gamma (1 - ν))).1 h2
  refine h3.congr_ae ?_
  filter_upwards [hZ] with ξ h
  have h1 : (((-Z ξ).toNat : ℕ) : ℤ) = -Z ξ := Int.toNat_of_nonneg (by omega)
  rw [← Int.cast_natCast, h1]; push_cast; ring

/-- (1.14) and (5.41): tails of the increments of `X` and `Y`. -/
theorem tail_increments (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cL : ℝ, 0 < cL ∧
      TailLim W.lawZ (fun ξ => -((X ξ 1 - X ξ 0 : ℤ) : ℝ)) (dL (gammaOf W) / 2) cL ∧
      TailLim W.lawZ (fun ξ => -((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) (dL (gammaOf W) / 2)
        (W.sigmaR / W.sigmaL * cL) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  obtain ⟨cℓ, hcℓ, h1, h2⟩ := prop_2_1 W X hX hBX Y hY hBY
  obtain ⟨hν0, hν1⟩ := half_dL_mem W
  have hΓ : 0 < Real.Gamma (1 - dL (gammaOf W) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hXm : Measurable (fun ξ => X ξ 1 - X ξ 0) :=
    ((measurable_pi_apply 1).comp hX).sub ((measurable_pi_apply 0).comp hX)
  have hYm : Measurable (fun ξ => Y ξ 1 - Y ξ 0) :=
    ((measurable_pi_apply 1).comp hY).sub ((measurable_pi_apply 0).comp hY)
  have hX1 : ∀ᵐ ξ ∂W.lawZ, X ξ 1 - X ξ 0 ≤ -1 := by
    filter_upwards [prop_1_7_iii W XDPKind.ldp X hX hBX] with ξ h
    have := (h 1 le_rfl).1 rfl
    simpa using this
  have hY1 : ∀ᵐ ξ ∂W.lawZ, Y ξ 1 - Y ξ 0 ≤ -1 := by
    filter_upwards [prop_4_2_iii W XDPKind.ldp Y hY hBY] with ξ h
    have := (h 1).1 rfl
    simpa using this
  refine ⟨cℓ / Real.Gamma (1 - dL (gammaOf W) / 2), div_pos hcℓ hΓ, ?_, ?_⟩
  · exact tailLim_of_laplace_expansion W.lawZ (fun ξ => X ξ 1 - X ξ 0) hXm hX1 hν0 hν1 hcℓ h1
  · have := tailLim_of_laplace_expansion W.lawZ (fun ξ => Y ξ 1 - Y ξ 0) hYm hY1 hν0 hν1
      (mul_pos (div_pos (BipolarBusemann.Internal.Walk.sigmaR_pos W)
        (BipolarBusemann.Internal.Walk.sigmaL_pos W)) hcℓ) h2
    rw [mul_div_assoc] at this
    exact this

end BipolarUniversality.Sec5
