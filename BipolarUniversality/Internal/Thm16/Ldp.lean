module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsNegStableSubordinatorLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
public import BipolarUniversality.Infrastructure.StableFCLT.LevyConstant.Exponent
public import BipolarUniversality.Internal.Thm16.Reduction
public import BipolarUniversality.Internal.Thm16.Tails

/-!
# Theorem 1.6 (LDP) from Theorem 1.9 (va) (packet P8, conditional helper)

`thm_1_6_ldp_of_thm_1_9` has exactly the statement of the frozen anchor `thm_1_6_ldp`, with the
single extra hypothesis the (verbatim) conclusion of the frozen anchor `thm_1_9_va`; at seal time it
is discharged by `thm_1_9_va W X hX hB`.  `thm_1_6_ldp_of_tails` is the same with the tail
hypotheses (1.14)-(1.16) for a given `c_L > 0`.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (LDP) from the tails (1.14)-(1.16) with an explicit `c_L > 0`. -/
theorem thm_1_6_ldp_of_tails (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (cL : ℝ) (hcL : 0 < cL)
    (h114 : (fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h115 : (fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) *
            k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h116 : (fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) *
            k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨hα0, hα1⟩ := alpha_L_mem W
  have hα2 : dL (gammaOf W) / 2 < 2 := by linarith
  -- the sign facts: `X(1) - X(0) ≤ -1` almost surely
  have hsign : ∀ᵐ ξ ∂W.lawZ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ≤ -1 := by
    filter_upwards [prop_1_7_iii W XDPKind.ldp X hX hB] with ξ hξ
    have := (hξ 1 le_rfl).1 rfl
    simp only [sub_self] at this
    exact_mod_cast this
  have h0 : (fun x : ℝ => W.lawZ.real {ξ | x < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
      0 * x ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun x : ℝ => x ^ (-(dL (gammaOf W) / 2)) :=
    zero_tail_isLittleO W.lawZ _ _ 0 fun x hx => by
      filter_upwards [hsign] with ξ hξ hmem
      have hmem' : x < ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := hmem
      linarith
  obtain ⟨μR, μL, hR, hL, hT⟩ := busemann_fclt_of_tails W XDPKind.ldp X hX hB
    (CRp := 0) (CRm := cL)
    (CLp := cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    (CLm := cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    hα0 hα2 hα1.ne h0 h114 h115 h116
    (fun h => absurd h (not_lt.mpr hα1.le)) (fun h => absurd h (not_lt.mpr hα1.le))
  rw [show 2 * (dL (gammaOf W) / 2) = dL (gammaOf W) by ring] at hT
  -- bookkeeping
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  have hν := nu_east_pos W
  have hρ := rho_neg W
  obtain ⟨hcp, hcm, -, hskew⟩ := Params.skew_ldp (c := cL) hcL hσL hσR hν hρ
    (cp := cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    (cm := cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    (by ring) (by ring)
  have hρ' : rhoOfGamma (gammaOf W) < 0 := rho_eq_rhoOfGamma W ▸ hρ
  have habs := Params.abs_skew_lt_one hρ'
  rw [abs_lt] at habs
  have hskL : skL (gammaOf W) = (1 + 2 * rhoOfGamma (gammaOf W)) /
      (1 - 2 * rhoOfGamma (gammaOf W)) := rfl
  rw [← rho_eq_rhoOfGamma W] at hskL habs
  refine ⟨Real.Gamma (1 - dL (gammaOf W) / 2) * Real.cos (Real.pi * (dL (gammaOf W) / 2) / 2) *
      (0 + cL),
    Real.Gamma (1 - dL (gammaOf W) / 2) * Real.cos (Real.pi * (dL (gammaOf W) / 2) / 2) *
      (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal) +
        cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))),
    μR, μL, ?_, ?_, hT⟩
  · obtain ⟨hpos, heq⟩ := StableFCLT.levyExponent_eq_stableExponent (α := dL (gammaOf W) / 2)
      (Cp := 0) (Cm := cL) hα0 hα2 hα1.ne le_rfl hcL.le (by simpa using hcL)
    have hb : ((0 : ℝ) - cL) / (0 + cL) = -1 := by field_simp; ring
    rw [heq, hb] at hR
    exact ⟨hα1, hα0, hα2, hα1.ne, hpos, by norm_num, by norm_num, hR⟩
  · obtain ⟨hpos, heq⟩ := StableFCLT.levyExponent_eq_stableExponent (α := dL (gammaOf W) / 2)
      (Cp := cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
      (Cm := cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
      hα0 hα2 hα1.ne hcm.le hcp.le (by linarith)
    have hb : (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal) -
        cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) /
        (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal) +
        cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) =
        -skL (gammaOf W) := by
      rw [hskL, ← hskew, ← neg_sub, neg_div, add_comm]
    rw [heq, hb] at hL
    exact ⟨hα0, hα2, hα1.ne, hpos, by rw [hskL]; linarith [habs.1, habs.2],
      by rw [hskL]; linarith [habs.1, habs.2], hL⟩

/-- Conditional helper (distinct name): Theorem 1.6 (LDP) from the conclusion of Theorem 1.9 (va).
The statement is that of the frozen anchor `thm_1_6_ldp`; the extra hypothesis `h19` is a verbatim
copy of the conclusion of the frozen anchor `thm_1_9_va`. -/
theorem thm_1_6_ldp_of_thm_1_9 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (h19 : ∃ cL : ℝ, 0 < cL ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  obtain ⟨cL, hcL, h1, h2, h3⟩ := h19
  exact thm_1_6_ldp_of_tails W X hX hB cL hcL h1 h2 h3

end BipolarUniversality.Thm16
