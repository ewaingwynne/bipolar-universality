module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.VbLevels
public import BipolarUniversality.Internal.Sec6.VbDecomp
public import BipolarUniversality.Internal.Sec6.VbTailAux
public import BipolarUniversality.Internal.Sec5.Thm19vaMoments
import BipolarUniversality.Frozen.Anchors.prop_4_2_exists_y

/-!
# Theorem 1.9 (vb): proof of (1.18)-(1.20)

`paper.txt:L4300-L4540`.  (1.18) is `tails_118`.  For (1.19)-(1.20) Corollary 4.8 and Proposition 4.5 give
the mixture `P(X(0) - X(-1) ∈ B) = ∑ₜ w_t P(-Y(a_t) + X'(b_t) ∈ B)` (`lawZ_real_decomp_sdp`).  By
`levels_X_sdp`, `levels_Y_sdp` the walks `X(b)`, `Y(a)` have upper tail constants `b c_S`,
`a (σ_R/σ_L) c_S` and the two-sided Lemma 6.12 bound `C b k^{-α}`.  The upper tail of `-Y(a) + X'(b)` is
`b c_S` (`Sec5.prod_diff_tail_swap` after the non-negative shifts `Y(a) + a`, `X(b) + a`), its lower tail
`a (σ_R/σ_L) c_S` (`Sec5.prod_diff_tail`), and both are bounded by `C (a + b) k^{-α}`
(`tail_bound_add`), so `tendsto_tsum_weighted_tail2` and the first moments `E a`, `E b`
(`Sec5.eWeight_real_tsum_a`, `_b`) give the constants of (1.21).
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace BipolarUniversality.Sec6

open BipolarUniversality.Sec5

theorem lawZ_real_decomp_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (B : Set ℤ) (hB : MeasurableSet B) :
    W.lawZ.real {ξ | X ξ 0 - X ξ (-1) ∈ B} =
      ∑' t : EIdx, (eWeight W t).toReal *
        (W.lawZ.prod W.lawZ).real {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B} := by
  have h1 := lawZ_decomp_sdp W X hX hBX Y hY hBY B hB
  have hterm : ∀ t : EIdx, eWeight W t * (W.lawZ.prod W.lawZ) {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B}
      ≠ ⊤ := fun t => ENNReal.mul_ne_top (eWeight_ne_top W t) (measure_ne_top _ _)
  unfold Measure.real
  rw [h1, ENNReal.tsum_toReal_eq hterm]
  exact tsum_congr fun t => by rw [ENNReal.toReal_mul]

/-- **Theorem 1.9 (vb)**, proved (binders and conclusion of the anchor `BipolarUniversality.thm_1_9_vb`). -/
theorem thm_1_9_vb_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cS : ℝ, 0 < cS ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
          cS * k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  obtain ⟨-, Y, hY, hBY⟩ := prop_4_2_exists_y W XDPKind.sdp
  obtain ⟨hXint, hXmean, hYint, hYmean⟩ := zero_means W X hX hB Y hY hBY
  obtain ⟨cS, hcS, hXt, hYt⟩ := tails_118 W X hX hB Y hY hBY
  obtain ⟨hα1, hα2⟩ := alphaS_mem W
  obtain ⟨hXl1, hXl2, ⟨CX, hCX0, hCX⟩, -⟩ := levels_X_sdp W X hX hB hα1 hα2 hXint hXmean hXt
  obtain ⟨hYl1, hYl2, ⟨CY, hCY0, hCY⟩, -⟩ := levels_Y_sdp W Y hY hBY hα1 hα2 hYint hYmean hYt
  set α := dS (gammaOf W) / 2 with hα
  have hα0 : 0 < α := by linarith
  have hc := nuMass_east_toReal_pos W
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
  have hphi : Measurable (fun z : ℤ => ((z : ℤ) : ℝ)) := measurable_of_countable _
  have hXm : ∀ b : ℕ, Measurable fun ξ : ℤ → Step => ((X ξ (b : ℤ) : ℤ) : ℝ) := fun b =>
    hphi.comp (hmX (b : ℤ))
  have hYm : ∀ a : ℕ, Measurable fun ξ : ℤ → Step => ((Y ξ a : ℤ) : ℝ) := fun a =>
    hphi.comp (hmY a)
  set Cb : ℝ := 2 ^ α * max CY CX + 2 ^ α with hCb
  have h2α : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos _
  -- uniform bounds for both tails of `-Y(a) + X(b)`
  have hGc : ∀ (t : EIdx) (p : (ℤ → Step) × (ℤ → Step)),
      ((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ) =
        -((Y p.1 t.a : ℤ) : ℝ) + ((X p.2 (t.b : ℤ) : ℤ) : ℝ) := by
    intro t p; push_cast; ring
  have hn1 : ∀ t : EIdx, (1 : ℝ) ≤ (t.a : ℝ) + (t.b : ℝ) := by
    intro t
    have : 1 ≤ t.b := by unfold EIdx.b; omega
    have h : (1 : ℝ) ≤ t.b := by exact_mod_cast this
    linarith [(Nat.cast_nonneg t.a : (0 : ℝ) ≤ t.a)]
  have hfin : ∀ (t : EIdx) (k : ℝ), 1 ≤ k → ∀ (A B : (ℤ → Step) × (ℤ → Step) → ℝ),
      (∀ s : ℝ, 1 ≤ s → (W.lawZ.prod W.lawZ).real {p | s < A p} ≤ (CY * t.a) * s ^ (-α)) →
      (∀ s : ℝ, 1 ≤ s → (W.lawZ.prod W.lawZ).real {p | s < B p} ≤ (CX * t.b) * s ^ (-α)) →
      (W.lawZ.prod W.lawZ).real {p | k < A p + B p} ≤ Cb * ((t.a : ℝ) + t.b) * k ^ (-α) := by
    intro t k hk A B hA hB
    have h := tail_bound_add (μ := W.lawZ.prod W.lawZ) hα0 (by positivity) (by positivity) hA hB k hk
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
    have ha0 : (0 : ℝ) ≤ t.a := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ t.b := Nat.cast_nonneg _
    have hm1 : CY ≤ max CY CX := le_max_left _ _
    have hm2 : CX ≤ max CY CX := le_max_right _ _
    have := hn1 t
    have h3 : (2 : ℝ) ^ α * (CY * t.a + CX * t.b) ≤ 2 ^ α * max CY CX * ((t.a : ℝ) + t.b) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ h2α.le
      nlinarith
    have h4 : (2 : ℝ) ^ α ≤ 2 ^ α * ((t.a : ℝ) + t.b) := by nlinarith
    simp only [hCb]
    nlinarith
  -- the fixed-level tails
  have hAup : ∀ (t : EIdx) (s : ℝ), 1 ≤ s →
      (W.lawZ.prod W.lawZ).real {p | s < -((Y p.1 t.a : ℤ) : ℝ)} ≤ (CY * t.a) * s ^ (-α) := by
    intro t s hs
    have := (hCY t.a s hs).2
    have e : (W.lawZ.prod W.lawZ).real {p | s < -((Y p.1 t.a : ℤ) : ℝ)} =
        W.lawZ.real {ξ | ((Y ξ t.a : ℤ) : ℝ) < -s} := by
      have := prod_real_fst (μ := W.lawZ) (μ' := W.lawZ) (s := {ξ | ((Y ξ t.a : ℤ) : ℝ) < -s})
      rw [← this]
      congr 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_neg]
    rw [e]; simpa [mul_assoc] using this
  have hAlo : ∀ (t : EIdx) (s : ℝ), 1 ≤ s →
      (W.lawZ.prod W.lawZ).real {p | s < ((Y p.1 t.a : ℤ) : ℝ)} ≤ (CY * t.a) * s ^ (-α) := by
    intro t s hs
    have := (hCY t.a s hs).1
    have e : (W.lawZ.prod W.lawZ).real {p | s < ((Y p.1 t.a : ℤ) : ℝ)} =
        W.lawZ.real {ξ | s < ((Y ξ t.a : ℤ) : ℝ)} :=
      prod_real_fst (μ := W.lawZ) (μ' := W.lawZ) (s := {ξ | s < ((Y ξ t.a : ℤ) : ℝ)})
    rw [e]; simpa [mul_assoc] using this
  have hBup : ∀ (t : EIdx) (s : ℝ), 1 ≤ s →
      (W.lawZ.prod W.lawZ).real {p | s < ((X p.2 (t.b : ℤ) : ℤ) : ℝ)} ≤ (CX * t.b) * s ^ (-α) := by
    intro t s hs
    have := (hCX t.b s hs).1
    have e : (W.lawZ.prod W.lawZ).real {p | s < ((X p.2 (t.b : ℤ) : ℤ) : ℝ)} =
        W.lawZ.real {ξ | s < ((X ξ (t.b : ℤ) : ℤ) : ℝ)} :=
      prod_real_snd (μ := W.lawZ) (μ' := W.lawZ) (s := {ξ | s < ((X ξ (t.b : ℤ) : ℤ) : ℝ)})
    rw [e]; simpa [mul_assoc] using this
  have hBlo : ∀ (t : EIdx) (s : ℝ), 1 ≤ s →
      (W.lawZ.prod W.lawZ).real {p | s < -((X p.2 (t.b : ℤ) : ℤ) : ℝ)} ≤ (CX * t.b) * s ^ (-α) := by
    intro t s hs
    have := (hCX t.b s hs).2
    have e : (W.lawZ.prod W.lawZ).real {p | s < -((X p.2 (t.b : ℤ) : ℤ) : ℝ)} =
        W.lawZ.real {ξ | ((X ξ (t.b : ℤ) : ℤ) : ℝ) < -s} := by
      have := prod_real_snd (μ := W.lawZ) (μ' := W.lawZ) (s := {ξ | ((X ξ (t.b : ℤ) : ℤ) : ℝ) < -s})
      rw [← this]
      congr 1; ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_neg]
    rw [e]; simpa [mul_assoc] using this
  refine ⟨cS, hcS, ?_, ?_, ?_⟩
  · have h := (tailAsymp_iff W.lawZ (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) α cS).2 hXt
    exact h
  · -- (1.19)
    have hM := eWeight_real_tsum_b W
    have hlim : TailLim W.lawZ (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) α
        (∑' t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cS)) := by
      unfold TailLim
      have hpair : ∀ t : EIdx, TailLim (W.lawZ.prod W.lawZ)
          (fun p => ((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)) α ((t.b : ℝ) * cS) := by
        intro t
        have hP0 : 0 ≤ᵐ[W.lawZ] fun ξ => ((Y ξ t.a : ℤ) : ℝ) + t.a := hYl2 t.a
        have hQt := tailLim_add_const (hXl1 t.b) (t.a : ℝ)
        obtain ⟨K, -, hK⟩ := TailLim.exists_bound hα0 hQt
        have h := (prod_diff_tail_swap (μ := W.lawZ)
          (P := fun ξ => ((Y ξ t.a : ℤ) : ℝ) + t.a) (Q := fun ξ => ((X ξ (t.b : ℤ) : ℤ) : ℝ) + t.a)
          ((hYm t.a).add_const _) ((hXm t.b).add_const _) hP0 hα0 hQt hK).1
        have e : (fun p : (ℤ → Step) × (ℤ → Step) => ((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)) =
            fun p => (((X p.2 (t.b : ℤ) : ℤ) : ℝ) + t.a) - (((Y p.1 t.a : ℤ) : ℝ) + t.a) := by
          funext p; rw [hGc]; ring
        rw [e]; exact h
      have key := tendsto_tsum_weighted_tail2 (ν := α) (Cb := Cb) (cc := cS)
        (fun t : EIdx => (eWeight W t).toReal) (fun t : EIdx => (t.b : ℝ))
        (fun t : EIdx => (t.a : ℝ) + t.b)
        (fun t k => (W.lawZ.prod W.lawZ).real {p | k < ((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)})
        (fun t => ENNReal.toReal_nonneg) (fun t k => measureReal_nonneg)
        (by
          have := (eWeight_real_tsum_a W).1.add hM.1
          refine this.congr fun t => ?_
          ring)
        (fun t => hpair t) ?_
      · refine key.congr (fun k => ?_)
        have hd := lawZ_real_decomp_sdp W X hX hB Y hY hBY {z : ℤ | k < (z : ℝ)}
          (MeasurableSet.of_discrete)
        exact congrArg (fun x => k ^ α * x) hd.symm
      · intro t k hk
        have := hfin t k hk (fun p => -((Y p.1 t.a : ℤ) : ℝ)) (fun p => ((X p.2 (t.b : ℤ) : ℤ) : ℝ))
          (hAup t) (hBup t)
        refine le_of_eq_of_le ?_ this
        congr 1; ext p; simp only [Set.mem_ofPred_eq]; rw [hGc]
    have hval : ∑' t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cS) =
        cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal) := by
      have : ∀ t : EIdx, (eWeight W t).toReal * ((t.b : ℝ) * cS) =
          cS * ((eWeight W t).toReal * (t.b : ℝ)) := fun t => by ring
      simp only [this]
      rw [tsum_mul_left, hM.2]
      ring
    rw [hval] at hlim
    exact (tailAsymp_iff _ _ _ _).2 hlim
  · -- (1.20)
    have hM := eWeight_real_tsum_a W
    set cY := W.sigmaR / W.sigmaL * cS with hcY
    have hlim : TailLim W.lawZ (fun ξ => -((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) α
        (∑' t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY)) := by
      unfold TailLim
      have hpair : ∀ t : EIdx, TailLim (W.lawZ.prod W.lawZ)
          (fun p => -((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)) α ((t.a : ℝ) * cY) := by
        intro t
        have hQ0 : 0 ≤ᵐ[W.lawZ] fun ξ => ((X ξ (t.b : ℤ) : ℤ) : ℝ) + t.b := hXl2 t.b
        have hPt := tailLim_add_const (hYl1 t.a) (t.b : ℝ)
        obtain ⟨K, -, hK⟩ := TailLim.exists_bound hα0 hPt
        have h := (prod_diff_tail (μ := W.lawZ)
          (P := fun ξ => ((Y ξ t.a : ℤ) : ℝ) + t.b) (Q := fun ξ => ((X ξ (t.b : ℤ) : ℤ) : ℝ) + t.b)
          ((hYm t.a).add_const _) ((hXm t.b).add_const _) hQ0 hα0 hPt hK).1
        have e : (fun p : (ℤ → Step) × (ℤ → Step) => -((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)) =
            fun p => (((Y p.1 t.a : ℤ) : ℝ) + t.b) - (((X p.2 (t.b : ℤ) : ℤ) : ℝ) + t.b) := by
          funext p; rw [hGc]; ring
        rw [e]; exact h
      have key := tendsto_tsum_weighted_tail2 (ν := α) (Cb := Cb) (cc := cY)
        (fun t : EIdx => (eWeight W t).toReal) (fun t : EIdx => (t.a : ℝ))
        (fun t : EIdx => (t.a : ℝ) + t.b)
        (fun t k => (W.lawZ.prod W.lawZ).real {p | k < -((-(Y p.1 t.a) + X p.2 (t.b : ℤ) : ℤ) : ℝ)})
        (fun t => ENNReal.toReal_nonneg) (fun t k => measureReal_nonneg)
        (by
          have := hM.1.add (eWeight_real_tsum_b W).1
          refine this.congr fun t => ?_
          ring)
        (fun t => hpair t) ?_
      · refine key.congr (fun k => ?_)
        have hd := lawZ_real_decomp_sdp W X hX hB Y hY hBY {z : ℤ | (z : ℝ) < -k}
          (MeasurableSet.of_discrete)
        have hset : {ξ : ℤ → Step | k < -((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} =
            {ξ | X ξ 0 - X ξ (-1) ∈ {z : ℤ | (z : ℝ) < -k}} := by
          ext ξ; simp only [Set.mem_ofPred_eq, lt_neg]
        refine congrArg (fun x => k ^ α * x) ?_
        rw [hset, hd]
        refine tsum_congr fun t => ?_
        congr 2
        ext p; simp only [Set.mem_ofPred_eq, lt_neg]
      · intro t k hk
        have := hfin t k hk (fun p => ((Y p.1 t.a : ℤ) : ℝ)) (fun p => -((X p.2 (t.b : ℤ) : ℤ) : ℝ))
          (hAlo t) (hBlo t)
        refine le_of_eq_of_le ?_ this
        congr 1; ext p; simp only [Set.mem_ofPred_eq]; rw [hGc]
        constructor <;> intro h <;> linarith
    have hval : ∑' t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY) =
        cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) := by
      have : ∀ t : EIdx, (eWeight W t).toReal * ((t.a : ℝ) * cY) =
          cY * ((eWeight W t).toReal * (t.a : ℝ)) := fun t => by ring
      simp only [this]
      rw [tsum_mul_left, hM.2, hcY]
      field_simp
    rw [hval] at hlim
    have h := (tailAsymp_iff _ _ _ _).2 hlim
    unfold TailAsymp at h
    have e : ∀ k : ℝ, {ξ : ℤ → Step | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} =
        {ξ | k < -((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := fun k => by
      ext ξ; simp only [Set.mem_ofPred_eq, lt_neg]
    simp only [e]
    exact h

end BipolarUniversality.Sec6
