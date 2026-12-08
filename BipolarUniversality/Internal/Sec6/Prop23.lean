module

public import BipolarUniversality.Internal.Sec6.Exponent
public import BipolarUniversality.Internal.Sec6.InstLaws
public import BipolarUniversality.Internal.Sec5.InstEq
public import BipolarUniversality.Infrastructure.CharFun.Lemma51
public import BipolarUniversality.Frozen.Anchors.prop_4_3_sdp
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec

/-!
# Proposition 2.3 from the functional equation (4.6) and the zero means of Lemma 6.3

The conditional theorem `prop_2_3_of_zero_means`: the binders and the conclusion are those of
`BipolarUniversality.prop_2_3`; the extra hypotheses are exactly the zero-mean statement of Lemma 6.3
(`E[X(1) - X(0)] = 0` and `E[Y(1) - Y(0)] = 0`, with the integrability implicit in the paper's finite means).
The functional equation (4.6) is the sealed `prop_4_3_sdp`.  Proof: the `SdpLaw` packages are
satisfiable for the real objects (`sdpLaw_qGOfS`, `sdpLaw_qHOfS`), `Rel61` follows from Lemma 6.1
(`lemma_6_1_expansion`) and the functional equation, and `sdp_expansion` gives the expansions with the
exponent `2 - arccos ρ / π = d_S(γ)/2`.
-/

@[expose] public section

namespace BipolarUniversality.Sec6

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics Complex
open scoped Topology
open BipolarUniversality.CharFun BipolarUniversality.Sec6Aux BipolarUniversality.Sec5

/-- `d_S(γ)/2 = 2 - arccos ρ / π` for the parameter `γ = γ(W)`. -/
theorem dS_gammaOf_div_two (W : Weights) :
    dS (gammaOf W) / 2 = 2 - Real.arccos W.rho / Real.pi := by
  have hpi := Real.pi_pos
  have hsq : gammaOf W ^ 2 = 4 / Real.pi * Real.arccos (-W.rho) := by
    unfold gammaOf
    exact Real.sq_sqrt (mul_nonneg (by positivity) (Real.arccos_nonneg _))
  unfold dS
  rw [hsq, Real.arccos_neg]
  field_simp
  ring

/-- Lemma 6.1 for the real objects, from the functional equation (4.6). -/
theorem rel61_of_weights (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    Rel61 W.sigmaL W.sigmaR W.rho (etaOf W) (qGOfS W X) (qHOfS W Y) := by
  obtain ⟨r, hr, hr'⟩ := prop_4_3_sdp W X hX hBX Y hY hBY
  have hGt : ∀ t : ℝ, charFunG W XDPKind.sdp X (t : ℂ) = lawChar (qGOfS W X) t :=
    fun t => charFunG_eq_lawChar_S hX hBX _ (by simp)
  have hHt : ∀ t : ℝ, charFunH W XDPKind.sdp Y (t : ℂ) = lawChar (qHOfS W Y) t :=
    fun t => charFunH_eq_lawChar_S hY hBY _ (by simp)
  have hG1 := hasSum_qGOfS (W := W) hX
  have hH1 := hasSum_qHOfS (W := W) hY
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' pt : ℤ × ℤ, (nuZ W pt : ℂ) *
      (lawChar (qGOfS W X) t ^ pt.2 * (starRingEnd ℂ) (lawChar (qHOfS W Y) t) ^ (-pt.1)) = 1 := by
    have hmem : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    obtain ⟨hG0, hH0, -, hsum⟩ := hr' t ht
    rw [hGt] at hG0
    rw [hHt] at hH0
    have key := tsum_nuZ_eq_tsum_step W ((starRingEnd ℂ) (lawChar (qGOfS W X) t))
      ((starRingEnd ℂ) (lawChar (qHOfS W Y) t)) (by simpa using hG0) (by simpa using hH0)
      (by rw [Complex.norm_conj]; exact norm_lawChar_real_le _ qGOfS_nonneg hG1 t)
      (by rw [Complex.norm_conj]; exact norm_lawChar_real_le _ qHOfS_nonneg hH1 t)
    simp only [Complex.conj_conj] at key
    rw [key]
    simpa only [hGt, hHt] using hsum
  exact lemma_6_1_expansion (nuZ W) (nuZ_nonneg W) (hasSum_nuZ W) (nuZ_supp W) (etaOf W)
    (etaOf_pos W) (etaOf_lt_one W) (hmom_nuZ W) (hL_nuZ W) (hR_nuZ W) W.sigmaL W.sigmaR W.rho
    (hσL_nuZ W) (hσR_nuZ W) (hLR_nuZ W) (qGOfS W X) (qHOfS W Y) qGOfS_nonneg hG1 qHOfS_nonneg hH1 heq

/-- Proposition 2.3, conditional on the zero means of Lemma 6.3. -/
theorem prop_2_3_of_zero_means (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hXint : Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hXmean : ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hYint : Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hYmean : ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) :
    ∃ cs : ℝ, 0 < cs ∧
      ((fun y : ℝ => laplacePsi W XDPKind.sdp X y -
          (1 + ((cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dS (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.sdp Y y -
          (1 + (((W.sigmaR / W.sigmaL) * cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dS (gammaOf W) / 2)) := by
  have hG := sdpLaw_qGOfS hX hBX hXint hXmean
  have hH := sdpLaw_qHOfS hY hBY hYint hYmean
  have h61 := rel61_of_weights W X hX hBX Y hY hBY
  have hσL := BipolarBusemann.Internal.Walk.sigmaL_pos W
  have hσR := BipolarBusemann.Internal.Walk.sigmaR_pos W
  obtain ⟨c₁, h1, h2⟩ := sdp_expansion hσL hσR (BipolarUniversality.Params.neg_one_lt_rho W)
    (BipolarUniversality.Params.rho_lt_zero W) (etaOf_pos W) (etaOf_lt_one W) hG hH h61
  rw [← dS_gammaOf_div_two] at h1 h2
  refine ⟨√(W.sigmaL / W.sigmaR) * Real.exp (c₁ / 2), by positivity, ?_, ?_⟩
  · refine (h1.neg_left).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have : laplacePsi W XDPKind.sdp X y = lawChar (qGOfS W X) (I * y) := by
      unfold laplacePsi
      exact charFunG_eq_lawChar_S hX hBX _ (by simp [hy'.le])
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
    have : laplacePhi W XDPKind.sdp Y y = lawChar (qHOfS W Y) (I * y) := by
      unfold laplacePhi
      exact charFunH_eq_lawChar_S hY hBY _ (by simp [hy'.le])
    simp only [this]
    unfold lawDefect
    rw [← hc]
    push_cast
    ring

end BipolarUniversality.Sec6
