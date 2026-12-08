module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.Tauberian611
public import BipolarUniversality.Internal.Sec5.TailAlg
public import DirectedDistances.Tauberian.GeneratingFunctionLaw
public import BipolarUniversality.Internal.Sec6.Prop23Proof
public import BipolarUniversality.Internal.Params.Rho
public import BipolarUniversality.Internal.Params.Gamma
public import BipolarUniversality.Internal.Sec5.InstNu

/-!
# Proof of (1.18) and (6.33): tails of the SDP Busemann increments

Source: `paper.txt:L4216-L4232` (proof of (1.18) via Lemma 6.11 applied to `X(1) - X(0) + 1`, and (6.33)).

`tails_118`: with `α = d_S / 2 ∈ (1, 2)`, there is `c_S > 0` with `k^α P(X(1) - X(0) > k) → c_S` and
`k^α P(Y(1) - Y(0) > k) → (σ_R/σ_L) c_S` (`Sec5.TailLim`).  Steps: the Laplace transforms `laplacePsi`,
`laplacePhi` are `∫ exp (-y D)` (`laplacePsi_eq`, `laplacePhi_eq`); the `ℕ`-valued variable `D + 1` has
`∑ f_n e^{-yn} = e^{-y} E e^{-yD}` (`laplace_series`), whose expansion follows from (2.6)/(2.7)
(`expansion_shift`); then `tail_isLittleO_of_laplace` (Lemma 6.11, `Tauberian611`) and a unit shift
(`tailLim_of_laplace`).  The constant is `c_S = c_s (α - 1) / Γ(2 - α)` (Remark 2.4).
-/

@[expose] public section
namespace BipolarUniversality.Sec6
open MeasureTheory ProbabilityTheory Filter Asymptotics Set BipolarBusemann
open scoped Topology

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the ℕ-valued shifted variable -/
def shiftNat (D : Ω → ℤ) (ω : Ω) : ℕ := (D ω + 1).toNat

theorem measurable_shiftNat {D : Ω → ℤ} (hD : Measurable D) : Measurable (shiftNat D) :=
  (measurable_of_countable (fun z : ℤ => (z + 1).toNat)).comp hD

theorem shiftNat_cast {D : Ω → ℤ} {ω : Ω} (h : -1 ≤ D ω) : ((shiftNat D ω : ℕ) : ℝ) = (D ω : ℝ) + 1 := by
  unfold shiftNat
  have : ((D ω + 1).toNat : ℤ) = D ω + 1 := Int.toNat_of_nonneg (by omega)
  have h2 : (((D ω + 1).toNat : ℕ) : ℝ) = (((D ω + 1).toNat : ℤ) : ℝ) := by norm_cast
  rw [h2, this]; push_cast; ring

theorem laplace_series {D : Ω → ℤ} (hD : Measurable D) (hlow : ∀ᵐ ω ∂P, -1 ≤ D ω) {y : ℝ} (hy : 0 ≤ y) :
    ∑' n : ℕ, P.real (shiftNat D ⁻¹' {n}) * Real.exp (-y) ^ n =
      Real.exp (-y) * ∫ ω, Real.exp (-y * (D ω : ℝ)) ∂P := by
  have hN := measurable_shiftNat hD
  have hz : ‖((Real.exp (-y) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h1 := DirectedDistances.Tauberian.integral_pow_eq_tsum_probability_fiber (μ := P) hN hz
  have h2 : (∫ ω, ((Real.exp (-y) : ℝ) : ℂ) ^ shiftNat D ω ∂P) =
      ((∫ ω, Real.exp (-y) ^ shiftNat D ω ∂P : ℝ) : ℂ) := by
    have := integral_ofReal (μ := P) (𝕜 := ℂ) (f := fun ω => Real.exp (-y) ^ shiftNat D ω)
    simpa using this
  have h3 : (∫ ω, Real.exp (-y) ^ shiftNat D ω ∂P) = Real.exp (-y) * ∫ ω, Real.exp (-y * (D ω : ℝ)) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hlow] with ω hω
    rw [← Real.exp_nat_mul, shiftNat_cast hω, ← Real.exp_add]
    congr 1; ring
  have h4 : ((∑' n : ℕ, P.real (shiftNat D ⁻¹' {n}) * Real.exp (-y) ^ n : ℝ) : ℂ) =
      ∑' k : ℕ, ((P (shiftNat D ⁻¹' {k})).toReal : ℂ) * ((Real.exp (-y) : ℝ) : ℂ) ^ k := by
    rw [Complex.ofReal_tsum]; simp [measureReal_def]
  have := h4.trans (h1.symm.trans h2)
  rw [← h3]
  exact_mod_cast this

end Laplace

theorem tendsto_rpow_mul_shift {α c : ℝ} {F : ℝ → ℝ}
    (h : Tendsto (fun k : ℝ => k ^ α * F k) atTop (𝓝 c)) (d : ℝ) :
    Tendsto (fun k : ℝ => k ^ α * F (k + d)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun k : ℝ => k + d) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h2 : Tendsto (fun k : ℝ => (k / (k + d)) ^ α) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℝ => k / (k + d)) atTop (𝓝 1) := by
      have h3 : Tendsto (fun k : ℝ => 1 / (1 + d / k)) atTop (𝓝 1) := by
        have : Tendsto (fun k : ℝ => d / k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have := (tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).add this)
          (by norm_num : (1:ℝ) + 0 ≠ 0)
        convert this using 2; norm_num
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-d)] with k hk hkd
      have : k + d ≠ 0 := by linarith
      field_simp
    have h4 := (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp this
    rw [Real.one_rpow] at h4
    exact h4
  have := (h.comp h1).mul h2
  simp only [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-d)] with k hk hkd
  have hkd' : 0 < k + d := by linarith
  simp only [Function.comp]
  rw [Real.div_rpow hk.le hkd'.le]
  have : (k + d) ^ α ≠ 0 := (Real.rpow_pos_of_pos hkd' _).ne'
  field_simp

theorem isLittleO_rpow_nhdsGT {a b : ℝ} (h : b < a) :
    (fun y : ℝ => y ^ a) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ b := by
  have hz : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y ^ b = 0 → y ^ a = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy h0
    exact absurd h0 (Real.rpow_pos_of_pos hy _).ne'
  rw [isLittleO_iff_tendsto' hz]
  have h1 : Tendsto (fun y : ℝ => y ^ (a - b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (a - b) (Or.inr (by linarith))).tendsto
    simp only [Real.zero_rpow (by linarith : a - b ≠ 0)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  rw [Real.rpow_sub hy]

theorem expansion_shift {ψ : ℝ → ℝ} {α C : ℝ} (hα2 : α < 2)
    (h : (fun y : ℝ => ψ y - (1 + C * y ^ α)) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ α) :
    (fun y : ℝ => Real.exp (-y) * ψ y - (1 - 1 * y + C * y ^ α)) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ α := by
  have hbd : (fun y : ℝ => Real.exp (-y)) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_one, one_mul]
    exact Real.exp_le_one_iff.2 (by linarith)
  have t1 : (fun y : ℝ => Real.exp (-y) * (ψ y - (1 + C * y ^ α))) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ α := by
    have := hbd.mul_isLittleO h
    simpa using this
  have t2 : (fun y : ℝ => Real.exp (-y) - 1 + y) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ α := by
    have hO : (fun y : ℝ => Real.exp (-y) - 1 + y) =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (2 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      have hlt : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y < 1 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      filter_upwards [eventually_mem_nhdsWithin, hlt] with y hy hy1
      have hy' : (0 : ℝ) < y := hy
      have hb := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_pos hy']; exact hy1.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy' _), Real.rpow_two, one_mul]
      calc _ = |Real.exp (-y) - 1 - -y| := by congr 1; ring
        _ ≤ (-y) ^ 2 := hb
        _ = y ^ 2 := by ring
    exact hO.trans_isLittleO (isLittleO_rpow_nhdsGT hα2)
  have t3 : (fun y : ℝ => C * y ^ α * (Real.exp (-y) - 1)) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ α := by
    have h0 : (fun y : ℝ => Real.exp (-y) - 1) =o[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun y : ℝ => Real.exp (-y) - 1) (𝓝 (0 : ℝ)) (𝓝 (Real.exp (-0) - 1)) := by
        apply Continuous.tendsto; fun_prop
      simp only [neg_zero, Real.exp_zero, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (isBigO_refl (fun y : ℝ => y ^ α) (𝓝[>] (0 : ℝ))).const_mul_left C |>.mul_isLittleO h0
    simpa [mul_assoc] using this
  have := (t1.add t2).add t3
  refine this.congr_left ?_
  intro y
  ring


section TailOfLaplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tailLim_of_laplace {D : Ω → ℤ} (hD : Measurable D) (hlow : ∀ᵐ ω ∂P, -1 ≤ D ω)
    {α C : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hC : 0 < C)
    (hψ : (fun y : ℝ => (∫ ω, Real.exp (-y * (D ω : ℝ)) ∂P) - (1 + C * y ^ α)) =o[𝓝[>] (0 : ℝ)]
      fun y : ℝ => y ^ α) :
    Sec5.TailLim P (fun ω => (D ω : ℝ)) α ((α - 1) * C / Real.Gamma (2 - α)) := by
  have hN := measurable_shiftNat hD
  have e1 : 1 + (α - 1) = α := by ring
  have hb : (fun y : ℝ => (∑' n : ℕ, P.real (shiftNat D ⁻¹' {n}) * Real.exp (-y) ^ n) -
      (1 - 1 * y + C * y ^ (1 + (α - 1)))) =o[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ (1 + (α - 1)) := by
    rw [e1]
    have := expansion_shift hα2 hψ
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    rw [laplace_series hD hlow hy'.le]
  have h1 := tail_isLittleO_of_laplace hN (ν := α - 1) (μ := 1) (C := C) (by linarith) (by linarith)
    one_pos hC hb
  have e2 : -(α - 1) - 1 = -α := by ring
  rw [e2] at h1
  have h2 : Sec5.TailLim P (fun ω => ((shiftNat D ω : ℕ) : ℝ)) α
      ((α - 1) * C / Real.Gamma (1 - (α - 1))) :=
    (Sec5.tailAsymp_iff P _ α _).1 h1
  have e3 : 1 - (α - 1) = 2 - α := by ring
  rw [e3] at h2
  unfold Sec5.TailLim at h2 ⊢
  have h3 := tendsto_rpow_mul_shift h2 1
  refine h3.congr fun k => ?_
  congr 1
  refine measureReal_congr ?_
  filter_upwards [hlow] with ω hω
  have := shiftNat_cast hω
  apply propext
  show k + 1 < ((shiftNat D ω : ℕ) : ℝ) ↔ k < (D ω : ℝ)
  rw [this]; constructor <;> intro h <;> linarith

end TailOfLaplace


section Vb118

variable (W : Weights)

theorem laplacePsi_eq (X : (ℤ → Step) → ℤ → ℤ) (y : ℝ) :
    laplacePsi W XDPKind.sdp X y =
      ((∫ ξ, Real.exp (-y * ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) ∂W.lawZ : ℝ) : ℂ) := by
  unfold laplacePsi charFunG
  have hh := integral_ofReal (𝕜 := ℂ) (μ := W.lawZ) (f := fun ξ => Real.exp (-y * ((X ξ 1 - X ξ 0 : ℤ) : ℝ)))
  refine Eq.trans ?_ hh
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only []
  refine Eq.trans ?_ (Complex.ofReal_exp _).symm
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem laplacePhi_eq (Y : (ℤ → Step) → ℕ → ℤ) (y : ℝ) :
    laplacePhi W XDPKind.sdp Y y =
      ((∫ ξ, Real.exp (-y * ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) ∂W.lawZ : ℝ) : ℂ) := by
  unfold laplacePhi charFunH
  have hh := integral_ofReal (𝕜 := ℂ) (μ := W.lawZ) (f := fun ξ => Real.exp (-y * ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)))
  refine Eq.trans ?_ hh
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only []
  refine Eq.trans ?_ (Complex.ofReal_exp _).symm
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem alphaS_mem : 1 < dS (gammaOf W) / 2 ∧ dS (gammaOf W) / 2 < 2 := by
  obtain ⟨h1, h0⟩ := Params.rho_mem_Ioo W
  obtain ⟨g0, g1, -⟩ := Params.gamma_spec h1 h0
  have := Params.alpha_ranges g0 g1
  unfold dS gammaOf
  constructor <;> linarith [this.2.2.1, this.2.2.2]

/-- (1.18) and (6.33): the tails of the SDP Busemann increments. -/
theorem tails_118 (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cS : ℝ, 0 < cS ∧
      Sec5.TailLim W.lawZ (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) (dS (gammaOf W) / 2) cS ∧
      Sec5.TailLim W.lawZ (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) (dS (gammaOf W) / 2)
        (W.sigmaR / W.sigmaL * cS) := by
  obtain ⟨cs, hcs, h1, h2⟩ := prop_2_3_proof W X hX hBX Y hY hBY
  obtain ⟨hα1, hα2⟩ := alphaS_mem W
  set α := dS (gammaOf W) / 2 with hα
  have hσ : 0 < W.sigmaR / W.sigmaL :=
    div_pos (BipolarBusemann.Internal.Walk.sigmaR_pos W) (BipolarBusemann.Internal.Walk.sigmaL_pos W)
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hα' : 0 < α - 1 := by linarith
  refine ⟨(α - 1) * cs / Real.Gamma (2 - α), by positivity, ?_, ?_⟩
  · refine tailLim_of_laplace (measurable_incrXS hX) (incrX_ge hX hBX) hα1 hα2 hcs ?_
    rw [← Complex.isLittleO_ofReal_left]
    refine h1.congr_left fun y => ?_
    rw [laplacePsi_eq]; push_cast; ring
  · have := tailLim_of_laplace (P := W.lawZ) (D := fun ξ => Y ξ 1 - Y ξ 0) (measurable_incrYS hY)
      (incrY_ge hY hBY) hα1 hα2 (mul_pos hσ hcs) (by
        rw [← Complex.isLittleO_ofReal_left]
        refine h2.congr_left fun y => ?_
        rw [laplacePhi_eq]; push_cast; ring)
    convert this using 2
    ring
end Vb118

end BipolarUniversality.Sec6
