module

public import BipolarBusemann.Internal.Walk.Donsker
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.Walk.StepBasic

/-!
# The correlation `ρ` lies in `(-1, 0)`

The paper's (1.9): for the frozen weights `W`, the correlation `ρ = Cov(L, R) / (σ_L σ_R)` of the
step law `ν` satisfies `-1 < ρ < 0`.

Proof.  `E L = E R = 0` by (1.4), and every step `(L, R) ∈ I` has `L R ≤ 0`, with `L R = -1` at the
east step, which has positive mass; hence `Cov(L, R) = E[L R] < 0`.  If `ρ = -1`, the variable
`L/σ_L + R/σ_R` has second moment `2 + 2ρ = 0`, hence vanishes on every step of positive mass.  The
east step gives `σ_L = σ_R`, and then every face step of positive mass has `x = y`, contradicting
the non-diagonal assumption (1.3) (`W.nonDiag`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BipolarUniversality.Params

open BipolarBusemann BipolarBusemann.Internal.Walk

variable (W : Weights)

private theorem memLp_two_Lstep : MemLp (fun s : Step => ((Lstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_Lstep_sq W)

private theorem memLp_two_Rstep : MemLp (fun s : Step => ((Rstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_sq_Rstep W)

private theorem integrable_LR :
    Integrable (fun s : Step => ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) W.nu := by
  refine ((integrable_Lstep_sq W).add (integrable_sq_Rstep W)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul]
  nlinarith [abs_nonneg ((Lstep s : ℤ) : ℝ), abs_nonneg ((Rstep s : ℤ) : ℝ),
    sq_abs ((Lstep s : ℤ) : ℝ), sq_abs ((Rstep s : ℤ) : ℝ),
    sq_nonneg (|((Lstep s : ℤ) : ℝ)| - |((Rstep s : ℤ) : ℝ)|)]

/-- `ρ σ_L σ_R = E[L R]` (the means vanish by (1.4)). -/
private theorem rho_mul_sigma :
    W.rho * (W.sigmaL * W.sigmaR) =
      ∫ s, ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ) ∂W.nu := by
  have hσ : W.sigmaL * W.sigmaR ≠ 0 := (mul_pos (sigmaL_pos W) (sigmaR_pos W)).ne'
  have h := covariance_eq_sub (memLp_two_Lstep W) (memLp_two_Rstep W)
  rw [integral_Lstep W, integral_Rstep W] at h
  unfold Weights.rho
  rw [div_mul_cancel₀ _ hσ]
  have h' : covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) (fun s : Step => ((s.vec.2 : ℤ) : ℝ))
      W.nu = _ := h
  rw [h']
  simp [Lstep, Rstep]

/-- Every step has `L R ≤ 0`. -/
private theorem LR_nonpos (s : Step) : ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ) ≤ 0 := by
  cases s with
  | east => simp
  | face x y =>
    simp only [Lstep_face, Rstep_face, Int.cast_neg, Int.cast_natCast]
    have : (0 : ℝ) ≤ (x : ℝ) * y := by positivity
    linarith

/-- (1.9), upper half: `ρ < 0`. -/
theorem rho_lt_zero : W.rho < 0 := by
  have hσ : 0 < W.sigmaL * W.sigmaR := mul_pos (sigmaL_pos W) (sigmaR_pos W)
  have hint : ∫ s, ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ) ∂W.nu < 0 := by
    have hpos : 0 < ∫ s, -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) ∂W.nu := by
      rw [integral_pos_iff_support_of_nonneg (fun s => neg_nonneg.2 (LR_nonpos s))
        (integrable_LR W).neg]
      refine lt_of_lt_of_le ?_ (measure_mono (s := {Step.east}) fun s hs => ?_)
      · rw [nu_singleton, nuMass_east]; exact c_pos W
      · simp only [Set.mem_singleton_iff] at hs
        subst hs
        simp [Function.mem_support]
    rw [integral_neg] at hpos
    linarith
  have h := rho_mul_sigma W
  by_contra hr
  push Not at hr
  nlinarith

/-- The second moment of `L/σ_L + R/σ_R` is `2 + 2ρ`. -/
private theorem second_moment :
    ∫ s, (((Lstep s : ℤ) : ℝ) / W.sigmaL + ((Rstep s : ℤ) : ℝ) / W.sigmaR) ^ 2 ∂W.nu =
      2 + 2 * W.rho := by
  have hL := (sigmaL_pos W).ne'
  have hR := (sigmaR_pos W).ne'
  have e1 : ∫ s, ((Lstep s : ℤ) : ℝ) ^ 2 ∂W.nu = W.sigmaL ^ 2 := by
    rw [sigmaL_sq, variance_Lstep_eq]
  have e2 : ∫ s, ((Rstep s : ℤ) : ℝ) ^ 2 ∂W.nu = W.sigmaR ^ 2 := by
    rw [sigmaR_sq, variance_Rstep_eq]
  have e3 := rho_mul_sigma W
  have hexp : (fun s : Step =>
      (((Lstep s : ℤ) : ℝ) / W.sigmaL + ((Rstep s : ℤ) : ℝ) / W.sigmaR) ^ 2) =
      fun s => (1 / W.sigmaL ^ 2) * ((Lstep s : ℤ) : ℝ) ^ 2 +
        (1 / W.sigmaR ^ 2) * ((Rstep s : ℤ) : ℝ) ^ 2 +
        (2 / (W.sigmaL * W.sigmaR)) * (((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) := by
    funext s; field_simp; ring
  rw [hexp, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    e1, e2, ← e3]
  · field_simp; ring
  · exact (integrable_Lstep_sq W).const_mul _
  · exact (integrable_sq_Rstep W).const_mul _
  · exact ((integrable_Lstep_sq W).const_mul _).add ((integrable_sq_Rstep W).const_mul _)
  · exact (integrable_LR W).const_mul _

/-- (1.9), lower half: `-1 < ρ`. -/
theorem neg_one_lt_rho : -1 < W.rho := by
  have hsq := rho_sq_le_one W
  by_contra hr
  push Not at hr
  have hρ : W.rho = -1 := by nlinarith [rho_lt_zero W]
  have hL := sigmaL_pos W
  have hR := sigmaR_pos W
  have hm := second_moment W
  rw [hρ] at hm
  norm_num at hm
  set Z : Step → ℝ :=
    fun s => (((Lstep s : ℤ) : ℝ) / W.sigmaL + ((Rstep s : ℤ) : ℝ) / W.sigmaR) with hZ
  have hint : Integrable (fun s => (Z s) ^ 2) W.nu := by
    have : (fun s => (Z s) ^ 2) = fun s => (1 / W.sigmaL ^ 2) * ((Lstep s : ℤ) : ℝ) ^ 2 +
        (1 / W.sigmaR ^ 2) * ((Rstep s : ℤ) : ℝ) ^ 2 +
        (2 / (W.sigmaL * W.sigmaR)) * (((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) := by
      funext s; simp only [hZ]; field_simp; ring
    rw [this]
    exact (((integrable_Lstep_sq W).const_mul _).add ((integrable_sq_Rstep W).const_mul _)).add
      ((integrable_LR W).const_mul _)
  have hae : (fun s => (Z s) ^ 2) =ᵐ[W.nu] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _) hint).1 hm
  -- every step of positive mass has `Z = 0`
  have hZ0 : ∀ s : Step, W.nuMass s ≠ 0 → Z s = 0 := by
    intro s hs
    by_contra hne
    have hsub : {t : Step | (Z t) ^ 2 ≠ 0} ⊇ {s} := fun t ht => by
      simp only [Set.mem_singleton_iff] at ht; subst ht
      simpa using hne
    have h0 : W.nu {t : Step | (Z t) ^ 2 ≠ 0} = 0 := hae
    have := measure_mono_null hsub h0
    rw [nu_singleton] at this
    exact hs this
  have hE : Z .east = 0 := hZ0 _ (by rw [nuMass_east]; exact (c_pos W).ne')
  have hσ : W.sigmaL = W.sigmaR := by
    simp only [hZ, Lstep_east, Rstep_east] at hE
    push_cast at hE
    field_simp at hE
    linarith
  obtain ⟨a, b, hab, hω⟩ := W.nonDiag
  have hmass : W.nuMass (facePair (a, b)) ≠ 0 := by
    rw [nuMass_facePair]
    refine mul_ne_zero (c_pos W).ne' ?_
    exact_mod_cast hω
  have hF := hZ0 _ hmass
  simp only [hZ, facePair, Lstep_face, Rstep_face, Int.cast_neg, Int.cast_natCast] at hF
  rw [← hσ] at hF
  have h2 : ((b.natPred : ℕ) : ℝ) = (a.natPred : ℕ) := by
    field_simp at hF
    linarith
  have h3 : b.natPred = a.natPred := by exact_mod_cast h2
  apply hab
  have := PNat.natPred_inj.1 h3.symm
  exact this

/-- **(1.9)**: the correlation `ρ` of the step law lies in `(-1, 0)`. -/
theorem rho_mem_Ioo (W : Weights) : -1 < W.rho ∧ W.rho < 0 :=
  ⟨neg_one_lt_rho W, rho_lt_zero W⟩

end BipolarUniversality.Params
