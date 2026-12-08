module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsSpectrallyPositiveStableLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
public import BipolarUniversality.Infrastructure.StableFCLT.LevyConstant.Exponent
public import BipolarUniversality.Internal.Thm16.Reduction
public import BipolarUniversality.Internal.Thm16.Tails

/-!
# Theorem 1.6 (SDP) from Theorem 1.9 (vb) (packet P8, conditional helper)

`thm_1_6_sdp_of_thm_1_9` has exactly the statement of the frozen anchor `thm_1_6_sdp`, with the
extra hypotheses the (verbatim) conclusions of the frozen anchors `thm_1_9_vb` and
`thm_1_9_vb_centered`; at seal time they are discharged by `thm_1_9_vb W X hX hB` and
`thm_1_9_vb_centered W X hX hB`.  `thm_1_6_sdp_of_tails` is the same with the tails (1.18)-(1.20)
and the centering for a given `c_S > 0`.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (SDP) from the tails (1.18)-(1.20) with an explicit `c_S > 0` and the centering. -/
theorem thm_1_6_sdp_of_tails (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (cS : ℝ) (hcS : 0 < cS)
    (h118 : (fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
          cS * k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2)))
    (h119 : (fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) *
            k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2)))
    (h120 : (fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) *
            k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2)))
    (hc : Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨hα1, hα2⟩ := alpha_S_mem W
  have hα0 : 0 < dS (gammaOf W) / 2 := by linarith
  have hsign : ∀ᵐ ξ ∂W.lawZ, (-1 : ℝ) ≤ ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by
    filter_upwards [prop_1_7_iii W XDPKind.sdp X hX hB] with ξ hξ
    have := (hξ 1 le_rfl).2 rfl
    simp only [sub_self] at this
    exact_mod_cast this
  have h0 : (fun x : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -x} -
      0 * x ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun x : ℝ => x ^ (-(dS (gammaOf W) / 2)) :=
    zero_tail_isLittleO W.lawZ _ _ 1 fun x hx => by
      filter_upwards [hsign] with ξ hξ hmem
      have hmem' : ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -x := hmem
      linarith
  obtain ⟨μR, μL, hR, hL, hT⟩ := busemann_fclt_of_tails W XDPKind.sdp X hX hB
    (CRp := cS) (CRm := 0)
    (CLp := cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    (CLm := cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    hα0 hα2 hα1.ne' h118 h0 h119 h120
    (fun _ => ⟨hc.2.1, hc.2.2.2⟩) (fun _ => ⟨hc.1, hc.2.2.1⟩)
  rw [show 2 * (dS (gammaOf W) / 2) = dS (gammaOf W) by ring] at hT
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  have hν := nu_east_pos W
  have hρ := rho_neg W
  obtain ⟨hcp, hcm, -, hskew⟩ := Params.skew_sdp (c := cS) hcS hσL hσR hν hρ
    (cp := cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    (cm := cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    (by ring) (by ring)
  have hρ' : rhoOfGamma (gammaOf W) < 0 := rho_eq_rhoOfGamma W ▸ hρ
  have habs := Params.abs_skew_lt_one hρ'
  rw [abs_lt] at habs
  have hskS : skS (gammaOf W) = -((1 + 2 * rhoOfGamma (gammaOf W)) /
      (1 - 2 * rhoOfGamma (gammaOf W))) := rfl
  rw [← rho_eq_rhoOfGamma W] at hskS habs
  refine ⟨Real.Gamma (1 - dS (gammaOf W) / 2) * Real.cos (Real.pi * (dS (gammaOf W) / 2) / 2) *
      (cS + 0),
    Real.Gamma (1 - dS (gammaOf W) / 2) * Real.cos (Real.pi * (dS (gammaOf W) / 2) / 2) *
      (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) +
        cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)),
    μR, μL, ?_, ?_, hT⟩
  · obtain ⟨hpos, heq⟩ := StableFCLT.levyExponent_eq_stableExponent (α := dS (gammaOf W) / 2)
      (Cp := cS) (Cm := 0) hα0 hα2 hα1.ne' hcS.le le_rfl (by simpa using hcS)
    have hb : (cS - (0 : ℝ)) / (cS + 0) = 1 := by field_simp; ring
    rw [heq, hb] at hR
    exact ⟨hα1, hα0, hα2, hα1.ne', hpos, by norm_num, by norm_num, hR⟩
  · obtain ⟨hpos, heq⟩ := StableFCLT.levyExponent_eq_stableExponent (α := dS (gammaOf W) / 2)
      (Cp := cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
      (Cm := cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
      hα0 hα2 hα1.ne' hcm.le hcp.le (by linarith)
    have hb : (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) -
        cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) /
        (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) +
        cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) =
        -skS (gammaOf W) := by
      have e : ∀ a b : ℝ, (a - b) / (a + b) = -((b - a) / (b + a)) := fun a b => by
        rw [← neg_sub, neg_div, add_comm]
      rw [e, hskew, hskS]
    rw [heq, hb] at hL
    exact ⟨hα0, hα2, hα1.ne', hpos, by rw [hskS]; linarith [habs.1, habs.2],
      by rw [hskS]; linarith [habs.1, habs.2], hL⟩

/-- Conditional helper (distinct name): Theorem 1.6 (SDP) from the conclusions of Theorem 1.9 (vb) and
(vb, last sentence).  The statement is that of the frozen anchor `thm_1_6_sdp`; the extra hypotheses
`h19b` and `h19c` are verbatim copies of the conclusions of the frozen anchors `thm_1_9_vb` and
`thm_1_9_vb_centered`. -/
theorem thm_1_6_sdp_of_thm_1_9 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (h19b : ∃ cS : ℝ, 0 < cS ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
          cS * k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))))
    (h19c : Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨cS, hcS, h1, h2, h3⟩ := h19b
  exact thm_1_6_sdp_of_tails W X hX hB cS hcS h1 h2 h3 h19c

end BipolarUniversality.Thm16
