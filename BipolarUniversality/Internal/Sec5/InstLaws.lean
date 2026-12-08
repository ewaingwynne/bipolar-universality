module

public import BipolarUniversality.Internal.Sec5.PmfNeg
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
# The laws of the Busemann increments as probability mass functions

For the Busemann increments `X(1) - X(0)` and `Y(1) - Y(0)` in the LDP case, the mass functions
`qG k = P(X(1) - X(0) = -k)` and `qH k = P(Y(1) - Y(0) = -k)` are supported on `ℤ≥1`, have at least two
atoms (sealed Props 1.7 (iii), (iv), 4.2 (iii), (iv)), and satisfy `charFunG W ldp X z = lawChar qG z`,
`charFunH W ldp Y z = lawChar qH z` for `0 ≤ Im z`.  The facts `X 0 = 0` and `Y 0 = 0` almost surely
come from the Busemann property.
-/

@[expose] public section

open MeasureTheory Filter Complex BipolarBusemann
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec5

variable (W : Weights)

/-- Mass function of `-(X 1 - X 0)`. -/
noncomputable def qGOf (X : (ℤ → Step) → ℤ → ℤ) : ℤ → ℝ :=
  pmfNeg W.lawZ (fun ξ => X ξ 1 - X ξ 0)

/-- Mass function of `-(Y 1 - Y 0)`. -/
noncomputable def qHOf (Y : (ℤ → Step) → ℕ → ℤ) : ℤ → ℝ :=
  pmfNeg W.lawZ (fun ξ => Y ξ 1 - Y ξ 0)

variable {W}
variable {X : (ℤ → Step) → ℤ → ℤ} {Y : (ℤ → Step) → ℕ → ℤ}

theorem measurable_incrX (hX : Measurable X) : Measurable (fun ξ => X ξ 1 - X ξ 0) :=
  (measurable_pi_apply (1 : ℤ)).comp hX |>.sub ((measurable_pi_apply (0 : ℤ)).comp hX)

theorem measurable_incrY (hY : Measurable Y) : Measurable (fun ξ => Y ξ 1 - Y ξ 0) :=
  (measurable_pi_apply (1 : ℕ)).comp hY |>.sub ((measurable_pi_apply (0 : ℕ)).comp hY)

theorem X_zero_ae
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) : ∀ᵐ ξ ∂W.lawZ, X ξ 0 = 0 := by
  filter_upwards [hBX] with ξ ⟨u, _, h0, _⟩
  exact h0

theorem Y_zero_ae
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) : ∀ᵐ ξ ∂W.lawZ, Y ξ 0 = 0 := by
  filter_upwards [hBY] with ξ ⟨u, _, h0, _⟩
  simpa using h0

theorem incrX_le
    (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, X ξ 1 - X ξ 0 ≤ -1 := by
  filter_upwards [prop_1_7_iii W XDPKind.ldp X hX hBX] with ξ h
  have := (h 1 le_rfl).1 rfl
  simpa using this

theorem incrY_le
    (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, Y ξ 1 - Y ξ 0 ≤ -1 := by
  filter_upwards [prop_4_2_iii W XDPKind.ldp Y hY hBY] with ξ h
  have := (h 1).1 rfl
  simpa using this

theorem charFunG_eq_lawChar (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) (z : ℂ) (hz : 0 ≤ z.im) :
    charFunG W XDPKind.ldp X z = lawChar (qGOf W X) z := by
  unfold charFunG qGOf
  rw [← integral_exp_eq_lawChar (measurable_incrX hX) (incrX_le hX hBX) z hz]

theorem charFunH_eq_lawChar (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) (z : ℂ) (hz : 0 ≤ z.im) :
    charFunH W XDPKind.ldp Y z = lawChar (qHOf W Y) z := by
  unfold charFunH qHOf
  rw [← integral_exp_eq_lawChar (measurable_incrY hY) (incrY_le hY hBY) z hz]

theorem qGOf_nonneg (k : ℤ) : 0 ≤ qGOf W X k := pmfNeg_nonneg k
theorem qHOf_nonneg (k : ℤ) : 0 ≤ qHOf W Y k := pmfNeg_nonneg k

theorem hasSum_qGOf (hX : Measurable X) : HasSum (qGOf W X) 1 :=
  hasSum_pmfNeg (measurable_incrX hX)

theorem hasSum_qHOf (hY : Measurable Y) : HasSum (qHOf W Y) 1 :=
  hasSum_pmfNeg (measurable_incrY hY)

theorem qGOf_supp (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) : ∀ k < 1, qGOf W X k = 0 :=
  fun _ hk => pmfNeg_eq_zero (measurable_incrX hX) (incrX_le hX hBX) hk

theorem qHOf_supp (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k < 1, qHOf W Y k = 0 :=
  fun _ hk => pmfNeg_eq_zero (measurable_incrY hY) (incrY_le hY hBY) hk

theorem qGOf_two_pos (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ k l : ℤ, 0 < qGOf W X k ∧ 0 < qGOf W X l ∧ k ≠ l := by
  refine pmfNeg_two_pos (measurable_incrX hX) ?_
  have hmap : W.lawZ.map (fun ξ => X ξ 1 - X ξ 0) = W.lawZ.map fun ξ => X ξ 1 := by
    refine Measure.map_congr ?_
    filter_upwards [X_zero_ae hBX] with ξ h
    simp [h]
  rw [hmap]
  exact prop_1_7_iv W XDPKind.ldp X hX hBX

theorem qHOf_two_pos (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ k l : ℤ, 0 < qHOf W Y k ∧ 0 < qHOf W Y l ∧ k ≠ l := by
  refine pmfNeg_two_pos (measurable_incrY hY) ?_
  have hmap : W.lawZ.map (fun ξ => Y ξ 1 - Y ξ 0) = W.lawZ.map fun ξ => Y ξ 1 := by
    refine Measure.map_congr ?_
    filter_upwards [Y_zero_ae hBY] with ξ h
    simp [h]
  rw [hmap]
  exact prop_4_2_iv W XDPKind.ldp Y hY hBY

end BipolarUniversality.Sec5
