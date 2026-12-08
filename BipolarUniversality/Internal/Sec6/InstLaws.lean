module

public import BipolarUniversality.Internal.Sec6.PmfPos
public import BipolarUniversality.Infrastructure.Sec6Aux.ExplicitLog
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.laplacePsi
public import BipolarUniversality.Frozen.Defs.laplacePhi
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
public import BipolarUniversality.Frozen.Anchors.prop_1_7_iv
public import BipolarUniversality.Frozen.Anchors.prop_4_2_iii
public import BipolarUniversality.Frozen.Anchors.prop_4_2_iv

/-!
# The SDP Busemann increments as probability mass functions

For the Busemann increments `X(1) - X(0)` and `Y(1) - Y(0)` in the SDP case, `qGOfS k = P(X(1) - X(0) = k)`
and `qHOfS k = P(Y(1) - Y(0) = k)` are supported on `ℤ≥-1` (sealed Props 1.7 (iii), 4.2 (iii)), have at least
two atoms (sealed Props 1.7 (iv), 4.2 (iv)), and satisfy `charFunG W sdp X z = lawChar qGOfS z`,
`charFunH W sdp Y z = lawChar qHOfS z` for `0 ≤ Im z`.  `SdpLaw` holds as soon as the increments are
integrable with mean zero (`sdpLaw_qGOfS`, `sdpLaw_qHOfS`: the satisfiability lemmas for the real objects).
-/

@[expose] public section

open MeasureTheory Filter Complex BipolarBusemann
open BipolarUniversality.CharFun BipolarUniversality.Sec6Aux

namespace BipolarUniversality.Sec6

variable (W : Weights)

/-- Mass function of `X 1 - X 0`. -/
noncomputable def qGOfS (X : (ℤ → Step) → ℤ → ℤ) : ℤ → ℝ :=
  pmfPos W.lawZ (fun ξ => X ξ 1 - X ξ 0)

/-- Mass function of `Y 1 - Y 0`. -/
noncomputable def qHOfS (Y : (ℤ → Step) → ℕ → ℤ) : ℤ → ℝ :=
  pmfPos W.lawZ (fun ξ => Y ξ 1 - Y ξ 0)

variable {W}
variable {X : (ℤ → Step) → ℤ → ℤ} {Y : (ℤ → Step) → ℕ → ℤ}

theorem measurable_incrXS (hX : Measurable X) : Measurable (fun ξ => X ξ 1 - X ξ 0) :=
  (measurable_pi_apply (1 : ℤ)).comp hX |>.sub ((measurable_pi_apply (0 : ℤ)).comp hX)

theorem measurable_incrYS (hY : Measurable Y) : Measurable (fun ξ => Y ξ 1 - Y ξ 0) :=
  (measurable_pi_apply (1 : ℕ)).comp hY |>.sub ((measurable_pi_apply (0 : ℕ)).comp hY)

theorem X_zero_aeS
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) : ∀ᵐ ξ ∂W.lawZ, X ξ 0 = 0 := by
  filter_upwards [hBX] with ξ ⟨u, _, h0, _⟩
  exact h0

theorem Y_zero_aeS
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) : ∀ᵐ ξ ∂W.lawZ, Y ξ 0 = 0 := by
  filter_upwards [hBY] with ξ ⟨u, _, h0, _⟩
  simpa using h0

theorem incrX_ge
    (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, -1 ≤ X ξ 1 - X ξ 0 := by
  filter_upwards [prop_1_7_iii W XDPKind.sdp X hX hBX] with ξ h
  have := (h 1 le_rfl).2 rfl
  simpa using this

theorem incrY_ge
    (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, -1 ≤ Y ξ 1 - Y ξ 0 := by
  filter_upwards [prop_4_2_iii W XDPKind.sdp Y hY hBY] with ξ h
  have := (h 1).2 rfl
  simpa using this

theorem charFunG_eq_lawChar_S (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) (z : ℂ) (hz : 0 ≤ z.im) :
    charFunG W XDPKind.sdp X z = lawChar (qGOfS W X) z := by
  unfold charFunG qGOfS
  exact integral_exp_eq_lawChar_pos (measurable_incrXS hX) (incrX_ge hX hBX) z hz

theorem charFunH_eq_lawChar_S (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) (z : ℂ) (hz : 0 ≤ z.im) :
    charFunH W XDPKind.sdp Y z = lawChar (qHOfS W Y) z := by
  unfold charFunH qHOfS
  exact integral_exp_eq_lawChar_pos (measurable_incrYS hY) (incrY_ge hY hBY) z hz

theorem qGOfS_nonneg (k : ℤ) : 0 ≤ qGOfS W X k := pmfPos_nonneg k
theorem qHOfS_nonneg (k : ℤ) : 0 ≤ qHOfS W Y k := pmfPos_nonneg k

theorem hasSum_qGOfS (hX : Measurable X) : HasSum (qGOfS W X) 1 :=
  hasSum_pmfPos (measurable_incrXS hX)

theorem hasSum_qHOfS (hY : Measurable Y) : HasSum (qHOfS W Y) 1 :=
  hasSum_pmfPos (measurable_incrYS hY)

theorem qGOfS_supp (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) : ∀ k < -1, qGOfS W X k = 0 :=
  fun _ hk => pmfPos_eq_zero (measurable_incrXS hX) (incrX_ge hX hBX) hk

theorem qHOfS_supp (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k < -1, qHOfS W Y k = 0 :=
  fun _ hk => pmfPos_eq_zero (measurable_incrYS hY) (incrY_ge hY hBY) hk

theorem qGOfS_two_pos (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ k l : ℤ, 0 < qGOfS W X k ∧ 0 < qGOfS W X l ∧ k ≠ l := by
  refine pmfPos_two_pos (measurable_incrXS hX) ?_
  have hmap : W.lawZ.map (fun ξ => X ξ 1 - X ξ 0) = W.lawZ.map fun ξ => X ξ 1 := by
    refine Measure.map_congr ?_
    filter_upwards [X_zero_aeS hBX] with ξ h
    simp [h]
  rw [hmap]
  exact prop_1_7_iv W XDPKind.sdp X hX hBX

theorem qHOfS_two_pos (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ k l : ℤ, 0 < qHOfS W Y k ∧ 0 < qHOfS W Y l ∧ k ≠ l := by
  refine pmfPos_two_pos (measurable_incrYS hY) ?_
  have hmap : W.lawZ.map (fun ξ => Y ξ 1 - Y ξ 0) = W.lawZ.map fun ξ => Y ξ 1 := by
    refine Measure.map_congr ?_
    filter_upwards [Y_zero_aeS hBY] with ξ h
    simp [h]
  rw [hmap]
  exact prop_4_2_iv W XDPKind.sdp Y hY hBY

/-- Satisfiability of `SdpLaw` for the real object `qGOfS`: it holds exactly when the increment is integrable
with mean zero (Lemma 6.3). -/
theorem sdpLaw_qGOfS (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hint : Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hmean : ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) : SdpLaw (qGOfS W X) where
  nonneg := qGOfS_nonneg
  sum_one := hasSum_qGOfS hX
  supp := qGOfS_supp hX hBX
  mean := by
    have := hasSum_mean_pmfPos (P := W.lawZ) (measurable_incrXS hX) hint
    rwa [hmean] at this
  two_pos := qGOfS_two_pos hX hBX

theorem sdpLaw_qHOfS (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hint : Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hmean : ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0) : SdpLaw (qHOfS W Y) where
  nonneg := qHOfS_nonneg
  sum_one := hasSum_qHOfS hY
  supp := qHOfS_supp hY hBY
  mean := by
    have := hasSum_mean_pmfPos (P := W.lawZ) (measurable_incrYS hY) hint
    rwa [hmean] at this
  two_pos := qHOfS_two_pos hY hBY

end BipolarUniversality.Sec6
