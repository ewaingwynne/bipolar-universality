module

public import BipolarUniversality.Internal.Sec5.Expansion
public import BipolarUniversality.Internal.Sec5.InstLaws
public import BipolarUniversality.Internal.Sec5.InstEq
public import BipolarUniversality.Infrastructure.CharFun.Lemma51
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec

/-!
# Proposition 2.1 from the functional equation (4.5) and Lemma 5.3

The conditional theorem `prop_2_1_of_funceq_lemma53`: the binders and the conclusion are those of
`BipolarUniversality.prop_2_1`; the hypotheses `hFE` (the conclusion of `prop_4_3_ldp`, i.e. (4.5) with
`G ≠ 0 ≠ H`, summability and sum `= 1` on `(-r, r)`) and `h53` (Lemma 5.3 / (5.3), `|1 - G(t)| ≤ C √|t|`)
are the only inputs beyond the sealed Props 1.5, 1.7, 4.2.  Proof: build the `CoreHyp` package for the
real objects (`coreHyp_of_weights`, which is its satisfiability lemma), then apply `core_expansion`.
-/

@[expose] public section

namespace BipolarUniversality.Sec5

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics Complex
open scoped Topology
open BipolarUniversality.CharFun

/-- The functional equation hypothesis: the conclusion of `prop_4_3_ldp`. -/
def FuncEqStatement (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (Y : (ℤ → Step) → ℕ → ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.ldp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.ldp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1) = 1

/-- Satisfiability of `CoreHyp` for the real objects. -/
theorem coreHyp_of_weights (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hFE : FuncEqStatement W X Y)
    (h53 : ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|) :
    CoreHyp W.sigmaL W.sigmaR W.rho (etaOf W) (qGOf W X) (qHOf W Y) := by
  obtain ⟨r, hr, hr'⟩ := hFE
  have hGt : ∀ t : ℝ, charFunG W XDPKind.ldp X (t : ℂ) = lawChar (qGOf W X) t :=
    fun t => charFunG_eq_lawChar hX hBX _ (by simp)
  have hHt : ∀ t : ℝ, charFunH W XDPKind.ldp Y (t : ℂ) = lawChar (qHOf W Y) t :=
    fun t => charFunH_eq_lawChar hY hBY _ (by simp)
  have hG1 := hasSum_qGOf (W := W) hX
  have hH1 := hasSum_qHOf (W := W) hY
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (nuZ W pt : ℂ) *
      ((starRingEnd ℂ) (lawChar (qGOf W X) t) ^ pt.2 * lawChar (qHOf W Y) t ^ (-pt.1)) = 1 := by
    have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    obtain ⟨hG0, hH0, -, hsum⟩ := hr' t ht
    rw [hGt] at hG0
    rw [hHt] at hH0
    rw [tsum_nuZ_eq_tsum_step W _ _ hG0 hH0 (norm_lawChar_real_le _ qGOf_nonneg hG1 t)
      (norm_lawChar_real_le _ qHOf_nonneg hH1 t)]
    simpa only [hGt, hHt] using hsum
  have h51 := lemma_5_1_expansion (nuZ W) (nuZ_nonneg W) (hasSum_nuZ W) (nuZ_supp W) (etaOf W)
    (etaOf_pos W) (etaOf_lt_one W) (hmom_nuZ W) (hL_nuZ W) (hR_nuZ W) W.sigmaL W.sigmaR W.rho
    (hσL_nuZ W) (hσR_nuZ W) (hLR_nuZ W) (qGOf W X) (qHOf W Y) qGOf_nonneg hG1 qHOf_nonneg hH1 heq
  obtain ⟨C, hC⟩ := h53
  exact
    { hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
      hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
      hρ0 := BipolarUniversality.Params.neg_one_lt_rho W
      hρ1 := BipolarUniversality.Params.rho_lt_zero W
      hη0 := etaOf_pos W
      hη1 := etaOf_lt_one W
      hG0 := qGOf_nonneg
      hG1 := hG1
      hGs := qGOf_supp hX hBX
      hGne := qGOf_two_pos hX hBX
      hH0 := qHOf_nonneg
      hH1 := hH1
      hHs := qHOf_supp hY hBY
      hHne := qHOf_two_pos hY hBY
      h51 := h51
      h53 := ⟨C, fun t => by
        have := hC t
        rwa [hGt t] at this⟩ }

/-- `d_L(γ)/2 = arccos ρ / π` for the parameter `γ = γ(W)`. -/
theorem dL_gammaOf_div_two (W : Weights) :
    dL (gammaOf W) / 2 = Real.arccos W.rho / Real.pi := by
  have hpi := Real.pi_pos
  have hsq : gammaOf W ^ 2 = 4 / Real.pi * Real.arccos (-W.rho) := by
    unfold gammaOf
    exact Real.sq_sqrt (mul_nonneg (by positivity) (Real.arccos_nonneg _))
  unfold dL
  rw [hsq, Real.arccos_neg]
  field_simp
  ring

/-- Proposition 2.1, conditional on the functional equation (4.5) and Lemma 5.3. -/
theorem prop_2_1_of_funceq_lemma53 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hFE : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.ldp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.ldp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1) = 1)
    (h53 : ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|) :
    ∃ cℓ : ℝ, 0 < cℓ ∧
      ((fun y : ℝ => laplacePsi W XDPKind.ldp X y -
          (1 - ((cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dL (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.ldp Y y -
          (1 - (((W.sigmaR / W.sigmaL) * cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dL (gammaOf W) / 2)) := by
  have hcore := coreHyp_of_weights W X hX hBX Y hY hBY hFE h53
  obtain ⟨c₁, h1, h2⟩ := core_expansion hcore
  have hκ := dL_gammaOf_div_two W
  rw [← hκ] at h1 h2
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  refine ⟨√(W.sigmaL / W.sigmaR) * Real.exp (c₁ / 2), by positivity, ?_, ?_⟩
  · refine (h1.neg_left).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have : laplacePsi W XDPKind.ldp X y = lawChar (qGOf W X) (I * y) := by
      unfold laplacePsi
      exact charFunG_eq_lawChar hX hBX _ (by simp [hy'.le])
    simp only [this]
    unfold lawDefect
    ring
  · have hc : (W.sigmaR / W.sigmaL) * (√(W.sigmaL / W.sigmaR) * Real.exp (c₁ / 2)) =
        √(W.sigmaR / W.sigmaL) * Real.exp (c₁ / 2) := by
      have ha : 0 < W.sigmaL / W.sigmaR := by positivity
      have e1 : W.sigmaR / W.sigmaL = (W.sigmaL / W.sigmaR)⁻¹ := (inv_div _ _).symm
      rw [e1, Real.sqrt_inv]
      have hs : 0 < √(W.sigmaL / W.sigmaR) := Real.sqrt_pos.2 ha
      have hsq : √(W.sigmaL / W.sigmaR) ^ 2 = W.sigmaL / W.sigmaR := Real.sq_sqrt ha.le
      field_simp
      rw [hsq]
      field_simp
    refine (h2.neg_left).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have : laplacePhi W XDPKind.ldp Y y = lawChar (qHOf W Y) (I * y) := by
      unfold laplacePhi
      exact charFunH_eq_lawChar hY hBY _ (by simp [hy'.le])
    simp only [this]
    unfold lawDefect
    rw [← hc]
    push_cast
    ring

end BipolarUniversality.Sec5
