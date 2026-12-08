/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Sec5.Thm19vaAssembly
import BipolarUniversality.Frozen.Anchors.prop_4_2_exists_y
import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ

/-!
# Theorem 1.9 (va): proof

`thm_1_9_va_proof` has the binders and the conclusion of the (still `DRAFT_SORRY`) anchor
`BipolarUniversality.thm_1_9_va`.  Proof (`paper.txt:L3355-3536`, §5.4): Lemma 5.9 applied to the
Laplace expansions of Proposition 2.1 gives (1.14) and (5.41) (`Thm19vaTails`); (5.42) and (5.46) give the
tails of `S_a`, `T_b` (`Thm19vaLevels`); Corollary 4.8 and Proposition 4.5 reduce (1.15)-(1.16) to a
dominated sum over the events `E^k_{ij}` (`Thm19vaAssembly`), whose first moments are computed in
`Thm19vaMoments`.
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace BipolarUniversality.Sec5

/-- **Theorem 1.9 (va)**, proved. -/
theorem thm_1_9_va_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cL : ℝ, 0 < cL ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) *
            k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) *
            k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  obtain ⟨-, Y, hY, hBY⟩ := prop_4_2_exists_y W XDPKind.ldp
  obtain ⟨cL, hcL, hXt, hYt⟩ := tail_increments W X hX hB Y hY hBY
  obtain ⟨hν0, hν1⟩ := half_dL_mem W
  obtain ⟨hYl1, hYl2, CY, hCY0, hCY⟩ := levels_Y W Y hY hBY hν0 hν1 hYt
  obtain ⟨hXl1, hXl2, CX, hCX0, hCX⟩ := levels_X W X hX hB hν0 hν1 hXt
  set ν := dL (gammaOf W) / 2 with hν
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  have hc := nuMass_east_toReal_pos W
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
  have hphi : Measurable (fun z : ℤ => -((z : ℤ) : ℝ)) := measurable_of_countable _
  have hPm : ∀ a : ℕ, Measurable fun ξ : ℤ → Step => -((Y ξ a : ℤ) : ℝ) := fun a =>
    hphi.comp (hmY a)
  have hQm : ∀ b : ℕ, Measurable fun ξ : ℤ → Step => -((X ξ (b : ℤ) : ℤ) : ℝ) := fun b =>
    hphi.comp (hmX (b : ℤ))
  refine ⟨cL, hcL, ?_, ?_, ?_⟩
  · -- (1.14)
    have h := (tailAsymp_iff W.lawZ (fun ξ => -((X ξ 1 - X ξ 0 : ℤ) : ℝ)) ν cL).2 hXt
    unfold TailAsymp at h
    have e : ∀ k : ℝ, {ξ : ℤ → Step | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} =
        {ξ | k < -((X ξ 1 - X ξ 0 : ℤ) : ℝ)} := fun k => by
      ext ξ; simp only [Set.mem_ofPred_eq, lt_neg]
    simp only [e]
    exact h
  · -- (1.15)
    have hM := eWeight_real_tsum_a W
    set cY := W.sigmaR / W.sigmaL * cL with hcY
    have hlim : TailLim W.lawZ (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) ν
        (∑' t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY)) := by
      unfold TailLim
      have hset : ∀ (t : EIdx) (k : ℝ), {p : (ℤ → Step) × (ℤ → Step) |
          -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ {z : ℤ | k < (z : ℝ)}} =
          {p | k < (fun ξ : ℤ → Step => -((Y ξ t.a : ℤ) : ℝ)) p.1 -
            (fun ξ : ℤ → Step => -((X ξ (t.b : ℤ) : ℤ) : ℝ)) p.2} := by
        intro t k
        ext p
        simp only [Set.mem_ofPred_eq]
        rw [cast_G]
      have hpair : ∀ t : EIdx, _ := fun t =>
        prod_diff_tail (hPm t.a) (hQm t.b) (hXl2 t.b) hν0 (hYl1 t.a)
          (fun k hk => hCY t.a k hk)
      have key := tendsto_tsum_weighted_tail (ν := ν) (Cb := CY) (cc := cY)
        (fun t : EIdx => (eWeight W t).toReal) (fun t : EIdx => (t.a : ℝ))
        (fun t k => (W.lawZ.prod W.lawZ).real {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈
          {z : ℤ | k < (z : ℝ)}})
        (fun t => ENNReal.toReal_nonneg) (fun t k => measureReal_nonneg) hM.1 ?_ ?_
      · refine key.congr (fun k => ?_)
        rw [← lawZ_real_decomp W X hX hB Y hY hBY {z : ℤ | k < (z : ℝ)}
          (MeasurableSet.of_discrete)]
        rfl
      · intro t
        have h1 := (hpair t).1
        unfold TailLim at h1
        simpa only [hset] using h1
      · intro t k hk
        have h1 := (hpair t).2 k hk
        simpa only [hset] using h1
    have hval : ∑' t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY) =
        cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) := by
      have : ∀ t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY) =
          cY * ((eWeight W t).toReal * (t.a : ℝ)) := fun t => by ring
      simp only [this]
      rw [tsum_mul_left, hM.2, hcY]
      field_simp
    rw [hval] at hlim
    exact (tailAsymp_iff _ _ _ _).2 hlim
  · -- (1.16)
    have hM := eWeight_real_tsum_b W
    have hlim : TailLim W.lawZ (fun ξ => -((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) ν
        (∑' t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cL)) := by
      unfold TailLim
      have hset : ∀ (t : EIdx) (k : ℝ), {p : (ℤ → Step) × (ℤ → Step) |
          -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ {z : ℤ | k < -(z : ℝ)}} =
          {p | k < (fun ξ : ℤ → Step => -((X ξ (t.b : ℤ) : ℤ) : ℝ)) p.2 -
            (fun ξ : ℤ → Step => -((Y ξ t.a : ℤ) : ℝ)) p.1} := by
        intro t k
        ext p
        simp only [Set.mem_ofPred_eq]
        have : -(((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ)) : ℝ) =
            -((X p.2 (t.b : ℤ) : ℤ) : ℝ) - (-((Y p.1 t.a : ℤ) : ℝ)) := by push_cast; ring
        rw [this]
      have hpair : ∀ t : EIdx, _ := fun t =>
        prod_diff_tail_swap (hPm t.a) (hQm t.b) (hYl2 t.a) hν0 (hXl1 t.b)
          (fun k hk => hCX t.b k hk)
      have key := tendsto_tsum_weighted_tail (ν := ν) (Cb := CX) (cc := cL)
        (fun t : EIdx => (eWeight W t).toReal) (fun t : EIdx => (t.b : ℝ))
        (fun t k => (W.lawZ.prod W.lawZ).real {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈
          {z : ℤ | k < -(z : ℝ)}})
        (fun t => ENNReal.toReal_nonneg) (fun t k => measureReal_nonneg) hM.1 ?_ ?_
      · refine key.congr (fun k => ?_)
        rw [← lawZ_real_decomp W X hX hB Y hY hBY {z : ℤ | k < -(z : ℝ)}
          (MeasurableSet.of_discrete)]
        rfl
      · intro t
        have h1 := (hpair t).1
        unfold TailLim at h1
        simpa only [hset] using h1
      · intro t k hk
        have h1 := (hpair t).2 k hk
        simpa only [hset] using h1
    have hval : ∑' t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cL) =
        cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal) := by
      have : ∀ t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cL) =
          cL * ((eWeight W t).toReal * (t.b : ℝ)) := fun t => by ring
      simp only [this]
      rw [tsum_mul_left, hM.2]
      ring
    rw [hval] at hlim
    have h := (tailAsymp_iff _ _ _ _).2 hlim
    unfold TailAsymp at h
    have e : ∀ k : ℝ, {ξ : ℤ → Step | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} =
        {ξ | k < -((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := fun k => by
      ext ξ; simp only [Set.mem_ofPred_eq, lt_neg]
    simp only [e]
    exact h

end BipolarUniversality.Sec5
