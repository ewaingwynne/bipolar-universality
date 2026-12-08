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
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
public import BipolarUniversality.Frozen.Anchors.thm_1_9_va
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb_centered
public import BipolarUniversality.Infrastructure.StableFCLT.Tail.TightnessInput
public import BipolarUniversality.Internal.Thm16.Reduction
public import BipolarUniversality.Internal.Thm16.Tails

/-!
# Packet S7-C1: sup-tightness of the Busemann function (T3 of the §7 design)

For a measurable version `X` of the Busemann function (LDP, resp. SDP), with `d = dL (gammaOf W)`
(resp. `dS (gammaOf W)`):
`∀ ε > 0, ∃ A > 1, ∀ k ≥ 1, P(max_{|l| ≤ k} |X(l)| ≤ A k^{2/d}) ≥ 1 - ε`
(`busemannSup_ldp`, `busemannSup_sdp`).

Route (the design's fallback for risk R4, not the Skorokhod sup-functional): the increments
`X(k) - X(k-1)` are independent and identically distributed on `k ≥ 1` and on `k ≤ 0`
(sealed Proposition 1.7 (i), (ii)), `X(0) = 0` almost surely, and the tails of Theorem 1.9 give
`P(|ξ| > x) ≤ C x^{-α}` with `α = d/2`.  The maximal inequality for heavy-tailed walks of DLQG1
(`twoSidedWalk_max_le` for `1 < α < 2` with centred increments, `twoSidedWalk_max_le_lt_one` for
`α < 1` without centering; both are generic, Apache-2.0) then gives
`P(max_{|l| ≤ k} |X l| > A k^{1/α}) ≤ C' A^{-α}` uniformly in `k ≥ 1`.
The consumption is through the verbatim conclusions of the sealed anchors `thm_1_9_va`, `thm_1_9_vb`,
`thm_1_9_vb_centered`.
-/

public section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics DirectedDistances.Probability
open BipolarUniversality.Thm16
open scoped Topology

/-- The increment `X(k) - X(k-1)` as a real random variable. -/
@[expose] noncomputable def xi' (X : (ℤ → Step) → ℤ → ℤ) (k : ℤ) (ξ : ℤ → Step) : ℝ :=
  ((X ξ k - X ξ (k - 1) : ℤ) : ℝ)

theorem measurable_xi' {X : (ℤ → Step) → ℤ → ℤ} (hX : Measurable X) (k : ℤ) :
    Measurable (xi' X k) := by
  have h1 : ∀ j, Measurable fun ξ => X ξ j := fun j => (measurable_pi_iff.mp hX) j
  have : Measurable fun ξ => X ξ k - X ξ (k - 1) := (h1 k).sub (h1 (k - 1))
  exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp this

/-- Almost surely `X(0) = 0` and `X` is the two-sided walk of its increments. -/
theorem ae_twoSidedWalk_xi' (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ j : ℤ,
      ((X ξ j : ℤ) : ℝ) = twoSidedWalk (fun k ξ' => xi' X k ξ') j ξ := by
  filter_upwards [hB] with ξ hξ j
  obtain ⟨u, _, h0, _⟩ := hξ
  have h0' : X ξ 0 = 0 := h0
  have := StableFCLT.twoSidedWalk_telescope (fun k ξ' => ((X ξ' k : ℤ) : ℝ)) ξ (by simp [h0']) j
  rw [← this]
  congr 1
  funext k ξ'
  simp [xi']

/-- Generic form: a measurable Busemann version whose four increment tails are regularly varying
of index `α ∈ (0,2) \ {1}` (centred if `α > 1`) satisfies the maximal bound with exponent `1/α`. -/
theorem busemannSup_of_tails (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    {α CRp CRm CLp CLm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hRup : (fun x : ℝ => W.lawZ.real {ξ | x < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} - CRp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hRlow : (fun x : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -x} - CRm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hLup : (fun x : ℝ => W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} - CLp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hLlow : (fun x : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -x} - CLm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hmeanR : 1 < α → Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hmeanL : 1 < α → Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 < A ∧ ∀ k : ℕ, 1 ≤ k →
      1 - ε ≤ W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |((X ξ l : ℤ) : ℝ)| ≤ A * (k : ℝ) ^ (1 / α)} := by
  have hind : iIndepFun (fun k => xi' X k) W.lawZ := by
    have h := prop_1_7_i W xdp X hX hB
    exact h.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_of_countable _)
  obtain ⟨hiR, hiL⟩ := prop_1_7_ii W xdp X hX hB
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hidR : ∀ k : ℤ, 1 ≤ k → IdentDistrib (xi' X k) (xi' X 1) W.lawZ W.lawZ :=
    fun k hk => (hiR k hk).comp hcast
  have hidL : ∀ k : ℤ, k ≤ 0 → IdentDistrib (xi' X k) (xi' X 0) W.lawZ W.lawZ :=
    fun k hk => by
      exact (hiL k hk).comp hcast
  have e1 : xi' X 1 = fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by funext ξ; simp [xi']
  have e0 : xi' X 0 = fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) := by funext ξ; simp [xi']
  have hR1 : (fun x : ℝ => W.lawZ.real {ξ | x < xi' X 1 ξ} - CRp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α) := hRup
  have hR2 : (fun x : ℝ => W.lawZ.real {ξ | x < -xi' X 1 ξ} - CRm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α) := by
    rw [e1]; simpa only [lt_neg] using hRlow
  have hL1 : (fun x : ℝ => W.lawZ.real {ξ | x < xi' X 0 ξ} - CLp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α) := hLup
  have hL2 : (fun x : ℝ => W.lawZ.real {ξ | x < -xi' X 0 ξ} - CLm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α) := by
    rw [e0]; simpa only [lt_neg] using hLlow
  obtain ⟨Cp, hCp, hTp⟩ := StableFCLT.exists_abs_tail_bound W.lawZ hα0 hR1 hR2
  obtain ⟨Cn, hCn, hTn⟩ := StableFCLT.exists_abs_tail_bound W.lawZ hα0 hL1 hL2
  have hmeas := measurable_xi' hX
  obtain ⟨C', hC', hmax⟩ : ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k → ∀ A : ℝ, 1 ≤ A →
      1 - C' * A ^ (-α) ≤ W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |twoSidedWalk (fun k ξ' => xi' X k ξ') l ξ| ≤ A * (k : ℝ) ^ (1 / α)} := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact twoSidedWalk_max_le_lt_one (P := W.lawZ) (xi := fun k => xi' X k) hmeas hind hidR hidL
        α Cp Cn hα0 hlt hCp hCn hTp hTn
    · obtain ⟨hiR', hmR⟩ := hmeanR hgt
      obtain ⟨hiL', hmL⟩ := hmeanL hgt
      exact twoSidedWalk_max_le (P := W.lawZ) (xi := fun k => xi' X k) hmeas hind hidR hidL
        α Cp Cn hα0 hα2 hCp hCn hTp hTn
        (Or.inr ⟨hgt, by rw [e1]; exact hiR', by rw [e1]; exact hmR⟩)
        (Or.inr ⟨hgt, by rw [e0]; exact hiL', by rw [e0]; exact hmL⟩)
  intro ε hε
  set A : ℝ := max 2 ((C' / ε) ^ (1 / α) + 1) with hA
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA1, fun k hk => ?_⟩
  have hbound : C' * A ^ (-α) ≤ ε := by
    have h1 : (C' / ε) ^ (1 / α) < A := by
      have := le_max_right 2 ((C' / ε) ^ (1 / α) + 1)
      linarith
    have h2 : C' / ε < A ^ α := by
      have hnn : 0 ≤ (C' / ε) ^ (1 / α) := Real.rpow_nonneg (by positivity) _
      have := Real.rpow_lt_rpow hnn h1 hα0
      rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hA0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hA0 _)]
    have := (div_lt_iff₀ hε).mp h2
    linarith
  have hk' := hmax k hk A hA1.le
  have hcongr : W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |twoSidedWalk (fun k ξ' => xi' X k ξ') l ξ| ≤ A * (k : ℝ) ^ (1 / α)} =
      W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |((X ξ l : ℤ) : ℝ)| ≤ A * (k : ℝ) ^ (1 / α)} := by
    apply measureReal_congr
    filter_upwards [ae_twoSidedWalk_xi' W xdp X hB] with ξ hξ
    apply propext
    constructor <;> intro h l h1 h2
    · rw [hξ l]; exact h l h1 h2
    · rw [← hξ l]; exact h l h1 h2
  rw [hcongr] at hk'
  linarith

/-- **S7-C1, LDP (T3).** For every measurable version `X` of the LDP Busemann function (binders as in the frozen
`thm_1_9_va`) and every `ε > 0` there is `A > 1` with
`P(max_{|l| ≤ k} |X(l)| ≤ A k^{2/d_L}) ≥ 1 - ε` for all `k ≥ 1`. -/
theorem busemannSup_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 < A ∧ ∀ k : ℕ, 1 ≤ k →
      1 - ε ≤ W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |((X ξ l : ℤ) : ℝ)| ≤ A * (k : ℝ) ^ (2 / dL (gammaOf W))} := by
  obtain ⟨cL, hcL, h114, h115, h116⟩ := thm_1_9_va W X hX hB
  obtain ⟨hα0, hα1⟩ := alpha_L_mem W
  have hα2 : dL (gammaOf W) / 2 < 2 := by linarith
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
  intro ε hε
  obtain ⟨A, hA, hAk⟩ := busemannSup_of_tails W XDPKind.ldp X hX hB
    (CRp := 0) (CRm := cL)
    (CLp := cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    (CLm := cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    hα0 hα2 hα1.ne h0 h114 h115 h116
    (fun h => absurd h (not_lt.mpr hα1.le)) (fun h => absurd h (not_lt.mpr hα1.le)) ε hε
  refine ⟨A, hA, fun k hk => ?_⟩
  have e : 1 / (dL (gammaOf W) / 2) = 2 / dL (gammaOf W) := by field_simp
  have := hAk k hk
  rwa [e] at this

/-- **S7-C1, SDP (T3).** The same for the SDP Busemann function (binders as in the frozen `thm_1_9_vb`), with
`d = d_S`: `P(max_{|l| ≤ k} |X(l)| ≤ A k^{2/d_S}) ≥ 1 - ε` for all `k ≥ 1`. -/
theorem busemannSup_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 < A ∧ ∀ k : ℕ, 1 ≤ k →
      1 - ε ≤ W.lawZ.real {ξ | ∀ l : ℤ, -(k : ℤ) ≤ l → l ≤ k →
        |((X ξ l : ℤ) : ℝ)| ≤ A * (k : ℝ) ^ (2 / dS (gammaOf W))} := by
  obtain ⟨cS, hcS, h118, h119, h120⟩ := thm_1_9_vb W X hX hB
  obtain ⟨hc1, hc2, hc3, hc4⟩ := thm_1_9_vb_centered W X hX hB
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
  intro ε hε
  obtain ⟨A, hA, hAk⟩ := busemannSup_of_tails W XDPKind.sdp X hX hB
    (CRp := cS) (CRm := 0)
    (CLp := cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal))
    (CLm := cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)))
    hα0 hα2 hα1.ne' h118 h0 h119 h120
    (fun _ => ⟨hc2, hc4⟩) (fun _ => ⟨hc1, hc3⟩) ε hε
  refine ⟨A, hA, fun k hk => ?_⟩
  have e : 1 / (dS (gammaOf W) / 2) = 2 / dS (gammaOf W) := by field_simp
  have := hAk k hk
  rwa [e] at this

end BipolarUniversality.Section7
