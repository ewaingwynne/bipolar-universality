module

public import BipolarUniversality.Infrastructure.StableFCLT.Tail.AbelianPos
public import DirectedDistances.Probability.SkewedStableHexpOfPos

/-!
# Stable FCLT packet P3: tail asymptotics give the characteristic-function expansion

For `Z` with two-sided regularly varying tails `P(Z > x) ~ Cp x^{-α}`, `P(-Z > x) ~ Cm x^{-α}`,
`α ∈ (0,1) ∪ (1,2)`, and `E Z = 0` when `α > 1`, the characteristic function satisfies
`φ(t) = 1 - κ_± |t|^α + o(|t|^α)` at `0`, with `κ = levyKappa α Cp Cm` for `t ≥ 0` and its complex
conjugate for `t < 0` (design `review/plans/fclt-design.md`, §3.4, packet P3).

The positive half is `abelian_pos` applied to `Z` and to `-Z` (using `g_α(-y) = conj g_α(y)`); the
`t < 0` side is DLQG1 `charFun_hexp_of_pos_expansion`.
-/

open MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `g_α(-y) = conj g_α(y)`. -/
theorem gAlpha_neg (α y : ℝ) : gAlpha α (-y) = star (gAlpha α y) := by
  unfold gAlpha
  split_ifs <;> simp [← Complex.exp_conj, map_mul]

/-- `g_α(0) = 0`. -/
theorem gAlpha_zero (α : ℝ) : gAlpha α 0 = 0 := by simp [gAlpha]

/-- The characteristic function minus one is the mean of `g_α(sZ)`. -/
theorem charFun_sub_one_eq_integral_gAlpha (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) {α : ℝ} (hmean : 1 < α → Integrable Z P ∧ ∫ ω, Z ω ∂P = 0) (s : ℝ) :
    Integrable (fun ω => gAlpha α (s * Z ω)) P ∧
    charFun (P.map Z) s - 1 = ∫ ω, gAlpha α (s * Z ω) ∂P := by
  have hexp : Integrable (fun ω => Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ))) P := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (hZ.const_mul s)))).aestronglyMeasurable
    · exact (Complex.norm_exp_I_mul_ofReal _).le
  have hcf : charFun (P.map Z) s = ∫ ω, Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    congr 1; ext ω; congr 1; push_cast; ring
  by_cases h : 1 < α
  · obtain ⟨hint, hm0⟩ := hmean h
    have hl : Integrable (fun ω => Complex.I * ((s * Z ω : ℝ) : ℂ)) P := by
      have hZc : Integrable (fun ω => ((Z ω : ℝ) : ℂ)) P := hint.ofReal
      have := hZc.const_mul (Complex.I * (s : ℂ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Complex.ofReal_mul]; ring
    have hg : (fun ω => gAlpha α (s * Z ω)) =
        fun ω => Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * Z ω : ℝ) : ℂ) := by
      ext ω; simp [gAlpha, h]
    rw [hg]
    refine ⟨(hexp.sub (integrable_const _)).sub hl, ?_⟩
    have hz : ∫ ω, Complex.I * ((s * Z ω : ℝ) : ℂ) ∂P = 0 := by
      have : (fun ω => Complex.I * ((s * Z ω : ℝ) : ℂ)) =
          fun ω => (Complex.I * (s : ℂ)) * ((Z ω : ℝ) : ℂ) := by ext ω; push_cast; ring
      rw [this, integral_const_mul, integral_complex_ofReal, hm0]; simp
    have e1 := integral_sub (hexp.sub (integrable_const (1 : ℂ))) hl
    have e2 := integral_sub hexp (integrable_const (1 : ℂ))
    simp only [Pi.sub_apply] at e1 e2
    rw [e1, e2, hz, hcf]
    simp
  · have hg : (fun ω => gAlpha α (s * Z ω)) =
        fun ω => Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) - 1 := by
      ext ω; simp [gAlpha, h]
    rw [hg]
    refine ⟨hexp.sub (integrable_const _), ?_⟩
    have e2 := integral_sub hexp (integrable_const (1 : ℂ))
    rw [e2, hcf]
    simp

/-- Splitting the mean of `g_α(sZ)` into the parts on `{Z > 0}` and `{-Z > 0}`. -/
theorem integral_gAlpha_eq_pos_add_neg (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) {α s : ℝ} (hint : Integrable (fun ω => gAlpha α (s * Z ω)) P) :
    ∫ ω, gAlpha α (s * Z ω) ∂P =
      ∫ ω in {ω | 0 < Z ω}, gAlpha α (s * Z ω) ∂P +
        star (∫ ω in {ω | 0 < -Z ω}, gAlpha α (s * (-Z ω)) ∂P) := by
  set f : Ω → ℂ := fun ω => gAlpha α (s * Z ω) with hf
  have hpos : MeasurableSet {ω | 0 < Z ω} := measurableSet_lt measurable_const hZ
  have hneg : MeasurableSet {ω | Z ω < 0} := measurableSet_lt hZ measurable_const
  have hz : MeasurableSet {ω | Z ω = 0} := measurableSet_eq_fun hZ measurable_const
  have hc : {ω | 0 < Z ω}ᶜ = {ω | Z ω < 0} ∪ {ω | Z ω = 0} := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_lt]
    exact le_iff_lt_or_eq
  have hd : Disjoint {ω | Z ω < 0} {ω | Z ω = 0} :=
    Set.disjoint_left.mpr fun ω h h' => absurd h' (ne_of_lt h)
  have h0 : ∫ ω in {ω | Z ω = 0}, f ω ∂P = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω h => by
      simp only [hf]; rw [show Z ω = 0 from h]; simp [gAlpha_zero]
  have hconj : ∫ ω in {ω | 0 < -Z ω}, gAlpha α (s * (-Z ω)) ∂P =
      star (∫ ω in {ω | Z ω < 0}, f ω ∂P) := by
    have e : {ω | 0 < -Z ω} = {ω | Z ω < 0} := by ext ω; simp
    rw [e, show star (∫ ω in {ω | Z ω < 0}, f ω ∂P) =
      starRingEnd ℂ (∫ ω in {ω | Z ω < 0}, f ω ∂P) from rfl, ← integral_conj]
    congr 1; ext ω
    change _ = star (gAlpha α (s * Z ω))
    rw [← gAlpha_neg]; congr 1; ring
  rw [hconj, star_star, ← integral_add_compl hpos hint, hc,
    setIntegral_union hd hz hint.integrableOn hint.integrableOn, h0, add_zero]

/-- The positive-half expansion of the characteristic function at `0⁺`. -/
theorem charFun_pos_expansion_of_regularTails (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -Z ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable Z P ∧ ∫ ω, Z ω ∂P = 0) :
    (fun t : ℝ => charFun (P.map Z) t - (1 - levyKappa α Cp Cm * ((t ^ α : ℝ) : ℂ)))
      =o[𝓝[>] 0] fun t : ℝ => t ^ α := by
  have h1 := abelian_pos P Z hZ hα0 hα2 hα1 hup
  have h2 := abelian_pos P (fun ω => -Z ω) hZ.neg hα0 hα2 hα1 hlow
  have h2' := (continuous_star.tendsto _).comp h2
  have h3 := h1.add h2'
  set J : ℂ := ∫ y in Ioi 0, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ) with hJ
  have hJ' : J = levyJ α := rfl
  set L : ℂ := ((Cp * α : ℝ) : ℂ) * J + star (((Cm * α : ℝ) : ℂ) * J) with hL
  have hLκ : L = -levyKappa α Cp Cm := by
    rw [hL, hJ']; unfold levyKappa; simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have key : Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) * (charFun (P.map Z) s - 1))
      (𝓝[>] 0) (𝓝 L) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hi, he⟩ := charFun_sub_one_eq_integral_gAlpha P hZ hmean s
    rw [he, integral_gAlpha_eq_pos_add_neg P hZ hi]
    simp only [Function.comp_apply, mul_add, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hz : Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) * (charFun (P.map Z) s - 1) +
      levyKappa α Cp Cm) (𝓝[>] 0) (𝓝 0) := by
    have := key.add_const (levyKappa α Cp Cm)
    rwa [hLκ, neg_add_cancel] at this
  have hlo : (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) * (charFun (P.map Z) s - 1) +
      levyKappa α Cp Cm) =o[𝓝[>] 0] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).mpr hz
  have hbig : (fun s : ℝ => ((s ^ α : ℝ) : ℂ)) =O[𝓝[>] 0] fun s : ℝ => s ^ α :=
    Asymptotics.isBigO_of_le _ fun s => by simp
  have hprod := hbig.mul_isLittleO hlo
  refine hprod.congr' ?_ (Eventually.of_forall fun s => by simp)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have : ((s ^ α : ℝ) : ℂ) * ((s ^ (-α) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hs0]; simp
  calc ((s ^ α : ℝ) : ℂ) * (((s ^ (-α) : ℝ) : ℂ) * (charFun (P.map Z) s - 1) + levyKappa α Cp Cm)
      = (((s ^ α : ℝ) : ℂ) * ((s ^ (-α) : ℝ) : ℂ)) * (charFun (P.map Z) s - 1) +
        levyKappa α Cp Cm * ((s ^ α : ℝ) : ℂ) := by ring
    _ = _ := by rw [this]; ring

/-- **(P3)** Tail asymptotics give the characteristic-function expansion
`φ(t) = 1 - κ_± |t|^α + o(|t|^α)` at `0` (two-sided). -/
theorem charFun_expansion_of_regularTails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -Z ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable Z P ∧ ∫ ω, Z ω ∂P = 0) :
    (fun t : ℝ => charFun (P.map Z) t -
        (1 - ((if 0 ≤ t then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) *
          ((|t| ^ α : ℝ) : ℂ)))) =o[𝓝 0] fun t : ℝ => |t| ^ α := by
  have : IsProbabilityMeasure (P.map Z) := ⟨by rw [Measure.map_apply hZ MeasurableSet.univ]; simp⟩
  exact DirectedDistances.Probability.charFun_hexp_of_pos_expansion hα0
    (charFun_pos_expansion_of_regularTails P Z hZ hα0 hα2 hα1 hup hlow hmean)

end

end

end BipolarUniversality.StableFCLT
