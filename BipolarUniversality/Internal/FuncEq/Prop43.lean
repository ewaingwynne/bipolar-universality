module

public import BipolarUniversality.Internal.FuncEq.FirstStepLaw
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH

/-!
# Proposition 4.3 (proof)

From the undivided identity `P Q = ν(east) + ∑ ν(face x y) P^{y+1} Q^{x+1}` (`firstStep_identity`) for all
real `t`, with `(P, Q) = (conj G, H)` (LDP) and `(P, Q) = (G, conj H)` (SDP), choose `r > 0` by continuity at
`0` with `P, Q ≠ 0` on `(-r, r)` and divide by `P Q`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Walk MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem eI_eq (t : ℝ) (z : ℤ) : eI t z = Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) := by
  unfold eI; push_cast; ring_nf

theorem conj_eI (t : ℝ) (z : ℤ) :
    starRingEnd ℂ (eI t z) = Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) := by
  rw [eI_eq, ← Complex.exp_conj]
  congr 1
  simp [map_mul]

theorem cfZ_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ) (t : ℝ) :
    cfZ μ f t = ∫ ω, Complex.exp (Complex.I * (t : ℂ) * ((f ω : ℤ) : ℂ)) ∂μ := by
  simp only [cfZ_eq, eI_eq]

theorem conj_cfZ_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ) (t : ℝ) :
    starRingEnd ℂ (cfZ μ f t) = ∫ ω, Complex.exp (-Complex.I * (t : ℂ) * ((f ω : ℤ) : ℂ)) ∂μ := by
  rw [cfZ_eq, ← integral_conj]
  simp only [conj_eI]

theorem cfZ_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℤ) : cfZ μ f 0 = 1 := by
  rw [cfZ_eq]
  simp [eI]

theorem continuous_cfZ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℤ} (hf : Measurable f) : Continuous (cfZ μ f) := by
  have : cfZ μ f = fun t => ∫ ω, eI t (f ω) ∂μ := funext fun t => cfZ_eq μ f t
  rw [this]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun t => ((measurable_eI t).comp hf).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun ω => (norm_eI t _).le) (integrable_const 1)
    (Filter.Eventually.of_forall fun ω => ?_)
  unfold eI
  fun_prop

theorem exists_r_ne_zero (W : Weights) (X : XDPKind) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r → PPc W X t ≠ 0 ∧ QQc W X t ≠ 0 := by
  have hPc : Continuous (PPc W X) :=
    continuous_cfZ _ ((measurable_pi_apply 1).comp (measurable_Xcan X))
  have hQc : Continuous (QQc W X) :=
    continuous_cfZ _ (((measurable_pi_apply 1).comp (measurable_Ycan X)).neg)
  have hP0 : PPc W X 0 = 1 := cfZ_zero _ _
  have hQ0 : QQc W X 0 = 1 := cfZ_zero _ _
  have hopen : IsOpen {t : ℝ | PPc W X t ≠ 0 ∧ QQc W X t ≠ 0} :=
    (isOpen_ne_fun hPc continuous_const).inter (isOpen_ne_fun hQc continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simp [hP0, hQ0])
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  rw [Real.ball_eq_Ioo]
  simpa using ht

/-! ### The characteristic functions in terms of `P`, `Q` -/

theorem charFunG_ldp_eq (W : Weights) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) (t : ℝ) :
    charFunG W XDPKind.ldp X (t : ℂ) = starRingEnd ℂ (PPc W XDPKind.ldp t) := by
  unfold PPc
  rw [conj_cfZ_exp, charFunG]
  refine integral_congr_ae ?_
  filter_upwards [ae_X_eq W XDPKind.ldp X hBX] with ξ h
  have : X ξ 1 - X ξ 0 = Xcan XDPKind.ldp ξ 1 := by
    rw [h 1, h 0, busLim_zero]; simp [Xcan]
  rw [this]

theorem charFunG_sdp_eq (W : Weights) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) (t : ℝ) :
    charFunG W XDPKind.sdp X (t : ℂ) = PPc W XDPKind.sdp t := by
  unfold PPc
  rw [cfZ_exp, charFunG]
  refine integral_congr_ae ?_
  filter_upwards [ae_X_eq W XDPKind.sdp X hBX] with ξ h
  have : X ξ 1 - X ξ 0 = Xcan XDPKind.sdp ξ 1 := by
    rw [h 1, h 0, busLim_zero]; simp [Xcan]
  rw [this]

theorem charFunH_ldp_eq (W : Weights) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) (t : ℝ) :
    charFunH W XDPKind.ldp Y (t : ℂ) = QQc W XDPKind.ldp t := by
  unfold QQc
  rw [cfZ_exp, charFunH]
  refine integral_congr_ae ?_
  filter_upwards [ae_Y_eq W XDPKind.ldp Y hBY] with ξ h
  have : Y ξ 1 - Y ξ 0 = Ycan XDPKind.ldp ξ 1 := by
    rw [h 1, h 0, busLimY_zero]; simp [Ycan]
  rw [this]
  congr 1
  push_cast
  ring

theorem charFunH_sdp_eq (W : Weights) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) (t : ℝ) :
    charFunH W XDPKind.sdp Y (t : ℂ) = starRingEnd ℂ (QQc W XDPKind.sdp t) := by
  unfold QQc
  rw [conj_cfZ_exp, charFunH]
  refine integral_congr_ae ?_
  filter_upwards [ae_Y_eq W XDPKind.sdp Y hBY] with ξ h
  have : Y ξ 1 - Y ξ 0 = Ycan XDPKind.sdp ξ 1 := by
    rw [h 1, h 0, busLimY_zero]; simp [Ycan]
  rw [this]
  congr 1
  push_cast
  ring

/-! ### Dividing by `P Q` -/

theorem divided_identity (W : Weights) (X : XDPKind) (t : ℝ)
    (hP0 : PPc W X t ≠ 0) (hQ0 : QQc W X t ≠ 0) :
    Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (PPc W X t) ^ st.vec.2 * (QQc W X t) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (PPc W X t) ^ st.vec.2 * (QQc W X t) ^ (-st.vec.1) = 1 := by
  set P := PPc W X t with hP
  set Q := QQc W X t with hQ
  set g : Step → ℂ := fun st => ((W.nuMass st).toReal : ℂ) * P ^ st.vec.2 * Q ^ (-st.vec.1) with hg
  have hgE : g Step.east = ((W.nuMass Step.east).toReal : ℂ) * P⁻¹ * Q⁻¹ := by
    simp [hg, Step.vec]
  have hgF : ∀ x y : ℕ, g (Step.face x y) =
      ((W.nuMass (Step.face x y)).toReal : ℂ) * P ^ y * Q ^ x := fun x y => by
    simp [hg, Step.vec]
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP0
  have hQn : 0 < ‖Q‖ := norm_pos_iff.2 hQ0
  have hP1 : ‖P‖ ≤ 1 := norm_PPc_le W X t
  have hQ1 : ‖Q‖ ≤ 1 := norm_QQc_le W X t
  set C : ℝ := ‖P‖⁻¹ * ‖Q‖⁻¹ with hC
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_inv₀ hPn |>.2 hP1)
    (one_le_inv₀ hQn |>.2 hQ1)
  have hs : Summable g := by
    refine Summable.of_norm_bounded ((summable_nuMass_real W).mul_right C) (fun st => ?_)
    have hν : (0 : ℝ) ≤ (W.nuMass st).toReal := ENNReal.toReal_nonneg
    cases st with
    | east =>
      rw [hgE, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν,
        norm_inv, norm_inv]
      exact le_of_eq (by rw [hC]; ring)
    | face x y =>
      rw [hgF, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hν]
      have h1 : ‖P‖ ^ y ≤ 1 := pow_le_one₀ hPn.le hP1
      have h2 : ‖Q‖ ^ x ≤ 1 := pow_le_one₀ hQn.le hQ1
      have h3 : ‖P‖ ^ y * ‖Q‖ ^ x ≤ 1 := by
        nlinarith [pow_nonneg hPn.le y, pow_nonneg hQn.le x]
      calc (W.nuMass (Step.face x y)).toReal * ‖P‖ ^ y * ‖Q‖ ^ x
          = (W.nuMass (Step.face x y)).toReal * (‖P‖ ^ y * ‖Q‖ ^ x) := by ring
        _ ≤ (W.nuMass (Step.face x y)).toReal * 1 := mul_le_mul_of_nonneg_left h3 hν
        _ ≤ (W.nuMass (Step.face x y)).toReal * C := mul_le_mul_of_nonneg_left hC1 hν
  refine ⟨hs, ?_⟩
  have hid := firstStep_identity W X t
  rw [tsum_step_split hs, hgE]
  have hF : ∀ p : ℕ × ℕ, g (Step.face p.1 p.2) =
      (P * Q)⁻¹ * (((W.nuMass (Step.face p.1 p.2)).toReal : ℂ) * (P ^ (p.2 + 1) * Q ^ (p.1 + 1))) :=
    fun p => by
      rw [hgF]; field_simp; ring
  rw [tsum_congr hF, tsum_mul_left]
  have h : (P * Q)⁻¹ * (P * Q) = 1 := inv_mul_cancel₀ (mul_ne_zero hP0 hQ0)
  linear_combination (-(P * Q)⁻¹) * hid + h

/-! ### The main theorems -/

theorem prop_4_3_ldp_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.ldp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.ldp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1) = 1 := by
  obtain ⟨r, hr, hne⟩ := exists_r_ne_zero W XDPKind.ldp
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨hP0, hQ0⟩ := hne t ht
  rw [charFunG_ldp_eq W X hBX t, charFunH_ldp_eq W Y hBY t]
  simp only [Complex.conj_conj]
  exact ⟨(map_ne_zero _).2 hP0, hQ0, divided_identity W XDPKind.ldp t hP0 hQ0⟩

theorem prop_4_3_sdp_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.sdp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.sdp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1) = 1 := by
  obtain ⟨r, hr, hne⟩ := exists_r_ne_zero W XDPKind.sdp
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨hP0, hQ0⟩ := hne t ht
  rw [charFunG_sdp_eq W X hBX t, charFunH_sdp_eq W Y hBY t]
  simp only [Complex.conj_conj]
  exact ⟨hP0, (map_ne_zero _).2 hQ0, divided_identity W XDPKind.sdp t hP0 hQ0⟩

end BipolarUniversality.FuncEq

end
