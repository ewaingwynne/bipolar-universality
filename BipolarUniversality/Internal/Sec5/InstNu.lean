module

public import BipolarBusemann.Internal.Walk.Donsker
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.Walk.StepBasic
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarUniversality.Infrastructure.Sec5Aux.CountableMass
public import BipolarUniversality.Internal.Params.Rho

/-!
# The step law `ν` as a mass function on `ℤ × ℤ`

`nuZ W pt = ν(L, R) = pt` is the law of `(L, R) = Step.vec` under `W.nu`.  We transfer the facts about
`W.nu` (probability, support in the step set `ℐ`, vanishing means, second moments `σL²`, `σR²`,
correlation `ρ σL σR`, finite `(2 + η')`-moments for `η' ≤ W.η`) to `nuZ W`, in the form required by
`BipolarUniversality.CharFun.lemma_5_1_expansion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace BipolarUniversality.Sec5

open BipolarBusemann BipolarBusemann.Internal.Walk

/-- The law of `Step.vec` under `W.nu`, as a mass function on `ℤ × ℤ`. -/
noncomputable def nuZ (W : Weights) (pt : ℤ × ℤ) : ℝ := (W.nu.map Step.vec).real {pt}

variable (W : Weights)

theorem measurable_vec : Measurable Step.vec := measurable_of_countable _

theorem nuZ_nonneg (pt : ℤ × ℤ) : 0 ≤ nuZ W pt := measureReal_nonneg

theorem hasSum_nuZ_smul (g : ℤ × ℤ → ℝ) (hg : Integrable (fun s => g s.vec) W.nu) :
    HasSum (fun pt => nuZ W pt * g pt) (∫ s, g s.vec ∂W.nu) := by
  simpa [nuZ] using Sec5Aux.hasSum_map_measureReal_smul (μ := W.nu) (measurable_vec) hg

theorem hasSum_nuZ : HasSum (nuZ W) 1 := by
  have := hasSum_nuZ_smul W (fun _ => 1) (integrable_const 1)
  simpa using this

theorem nuZ_supp (pt : ℤ × ℤ) (h : nuZ W pt ≠ 0) : (0 ≤ pt.2 ∧ pt.1 ≤ 0) ∨ pt = (1, -1) := by
  by_contra hc
  apply h
  unfold nuZ
  rw [measureReal_def, Measure.map_apply measurable_vec (MeasurableSet.singleton _)]
  have : Step.vec ⁻¹' {pt} = ∅ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hs
    apply hc
    cases s with
    | east => right; rw [← hs]; rfl
    | face x y =>
      left; rw [← hs]
      exact ⟨by simp [Step.vec], by simp [Step.vec]⟩
  rw [this]; simp

theorem integrable_Lstep_moment :
    Integrable (fun s => |((Lstep s : ℤ) : ℝ)| ^ (2 + W.η)) W.nu := by
  refine integrable_of_le_mom W _ (K := 1) ENNReal.one_ne_top fun s => ?_
  cases s with
  | east => simp [mom]
  | face x y =>
    have hp : 0 ≤ 2 + W.η := by linarith [W.η_pos]
    have h1 : (x : ℝ≥0∞) ^ (2 + W.η) ≤ ((x : ℝ≥0∞) + 1) ^ (2 + W.η) :=
      ENNReal.rpow_le_rpow le_self_add hp
    simp only [Lstep_face, mom, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, one_mul]
    rw [enorm_nat_rpow x hp]
    exact h1.trans le_self_add

/-- The exponent used in Lemma 5.1: `η' = min η (1/2) ∈ (0, 1)`. -/
noncomputable def etaOf : ℝ := min W.η (1 / 2)

theorem etaOf_pos : 0 < etaOf W := lt_min W.η_pos (by norm_num)
theorem etaOf_lt_one : etaOf W < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
theorem etaOf_le : etaOf W ≤ W.η := min_le_left _ _

theorem rpow_le_one_add (η' η : ℝ) (h0 : 0 ≤ η') (hle : η' ≤ η) (a : ℝ) :
    |a| ^ (2 + η') ≤ 1 + |a| ^ (2 + η) := by
  have hpos : 0 ≤ |a| := abs_nonneg a
  rcases le_total |a| 1 with h | h
  · have : |a| ^ (2 + η') ≤ 1 := Real.rpow_le_one hpos h (by linarith)
    have : 0 ≤ |a| ^ (2 + η) := Real.rpow_nonneg hpos _
    linarith
  · have : |a| ^ (2 + η') ≤ |a| ^ (2 + η) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    linarith

theorem integrable_moment_eta :
    Integrable (fun s : Step => |((Lstep s : ℤ) : ℝ)| ^ (2 + etaOf W) +
      |((Rstep s : ℤ) : ℝ)| ^ (2 + etaOf W)) W.nu := by
  have h : Integrable (fun s : Step => (2 : ℝ) + (|((Lstep s : ℤ) : ℝ)| ^ (2 + W.η) +
      |((Rstep s : ℤ) : ℝ)| ^ (2 + W.η))) W.nu :=
    (integrable_const 2).add ((integrable_Lstep_moment W).add (integrable_Rstep_moment W))
  refine h.mono' (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall
    fun s => ?_)
  have hn : 0 ≤ |((Lstep s : ℤ) : ℝ)| ^ (2 + etaOf W) + |((Rstep s : ℤ) : ℝ)| ^ (2 + etaOf W) :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.norm_of_nonneg hn]
  have h1 := rpow_le_one_add (etaOf W) W.η (etaOf_pos W).le (etaOf_le W) ((Lstep s : ℤ) : ℝ)
  have h2 := rpow_le_one_add (etaOf W) W.η (etaOf_pos W).le (etaOf_le W) ((Rstep s : ℤ) : ℝ)
  linarith

theorem hmom_nuZ :
    Summable fun pt : ℤ × ℤ => nuZ W pt * (|(pt.1 : ℝ)| ^ (2 + etaOf W) +
      |(pt.2 : ℝ)| ^ (2 + etaOf W)) :=
  (hasSum_nuZ_smul W (fun pt => |(pt.1 : ℝ)| ^ (2 + etaOf W) + |(pt.2 : ℝ)| ^ (2 + etaOf W))
    (integrable_moment_eta W)).summable

theorem hL_nuZ : ∑' pt, nuZ W pt * (pt.1 : ℝ) = 0 := by
  rw [(hasSum_nuZ_smul W (fun pt => (pt.1 : ℝ)) (integrable_Lstep W)).tsum_eq]
  exact integral_Lstep W

theorem hR_nuZ : ∑' pt, nuZ W pt * (pt.2 : ℝ) = 0 := by
  rw [(hasSum_nuZ_smul W (fun pt => (pt.2 : ℝ)) (integrable_Rstep W)).tsum_eq]
  exact integral_Rstep W

theorem hσL_nuZ : ∑' pt, nuZ W pt * (pt.1 : ℝ) ^ 2 = W.sigmaL ^ 2 := by
  rw [(hasSum_nuZ_smul W (fun pt => (pt.1 : ℝ) ^ 2) (integrable_Lstep_sq W)).tsum_eq,
    sigmaL_sq, variance_Lstep_eq]
  rfl

theorem hσR_nuZ : ∑' pt, nuZ W pt * (pt.2 : ℝ) ^ 2 = W.sigmaR ^ 2 := by
  rw [(hasSum_nuZ_smul W (fun pt => (pt.2 : ℝ) ^ 2) (integrable_sq_Rstep W)).tsum_eq,
    sigmaR_sq, variance_Rstep_eq]
  rfl

theorem memLp_two_Lstep' : MemLp (fun s : Step => ((Lstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_Lstep_sq W)

theorem memLp_two_Rstep' : MemLp (fun s : Step => ((Rstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_sq_Rstep W)

theorem integrable_LR_nuZ :
    Integrable (fun s : Step => ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) W.nu := by
  refine ((integrable_Lstep_sq W).add (integrable_sq_Rstep W)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul]
  nlinarith [abs_nonneg ((Lstep s : ℤ) : ℝ), abs_nonneg ((Rstep s : ℤ) : ℝ),
    sq_abs ((Lstep s : ℤ) : ℝ), sq_abs ((Rstep s : ℤ) : ℝ),
    sq_nonneg (|((Lstep s : ℤ) : ℝ)| - |((Rstep s : ℤ) : ℝ)|)]

/-- `ρ σ_L σ_R = E[L R]` (copy of the private lemma in `Internal/Params/Rho.lean`). -/
theorem rho_mul_sigma' :
    W.rho * (W.sigmaL * W.sigmaR) =
      ∫ s, ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ) ∂W.nu := by
  have hσ : W.sigmaL * W.sigmaR ≠ 0 := (mul_pos (sigmaL_pos W) (sigmaR_pos W)).ne'
  have h := covariance_eq_sub (memLp_two_Lstep' W) (memLp_two_Rstep' W)
  rw [integral_Lstep W, integral_Rstep W] at h
  unfold Weights.rho
  rw [div_mul_cancel₀ _ hσ]
  have h' : covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) (fun s : Step => ((s.vec.2 : ℤ) : ℝ))
      W.nu = _ := h
  rw [h']
  simp [Lstep, Rstep]

theorem hLR_nuZ : ∑' pt, nuZ W pt * ((pt.1 : ℝ) * pt.2) = W.rho * W.sigmaL * W.sigmaR := by
  rw [(hasSum_nuZ_smul W (fun pt => (pt.1 : ℝ) * pt.2) (integrable_LR_nuZ W)).tsum_eq,
    mul_assoc, rho_mul_sigma']
  rfl

end BipolarUniversality.Sec5
