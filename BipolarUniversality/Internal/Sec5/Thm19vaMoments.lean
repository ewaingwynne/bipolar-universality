/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Params.Rho
public import BipolarUniversality.Frozen.Defs.EEvent
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.Walk.Donsker

/-!
# The weights of the events `E^k_{ij}` and their moments

`paper.txt:L3499-3520`, PDF p. 56 (Step 4 of the proof of (1.15)-(1.16)).  The events `E^k_{ij}`
(`i ≥ k ≥ 1`, `j ≥ 0`) are indexed by `EIdx`, the sigma type of pairs `(i, j)` with `u < i` standing
for `k = u + 1`.  With the weights `ν(-i,j)/ν(1,-1)` (`eWeight`), we prove in `ℝ≥0∞`:

* `eWeight_tsum`: the weights sum to `1`, i.e. `ν(1,-1) = ∑ i ν(-i,j)` (zero mean of `L`);
* `eWeight_tsum_a`: `2 ∑ w a = σ_L² / ν(1,-1)`, i.e. `E[A] = σ_L² / (2 ν(1,-1))`, `a = i + 1 - k`;
* `eWeight_tsum_b`: `∑ w b = -ρ σ_L σ_R / ν(1,-1)`, i.e. `E[B] = -ρ σ_L σ_R / ν(1,-1)`, `b = j + 1`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Sec5

open BipolarBusemann BipolarBusemann.Internal.Walk MeasureTheory
open scoped ENNReal


def faceIdx : ℕ × ℕ ≃ ℕ+ × ℕ+ where
  toFun p := (p.2.succPNat, p.1.succPNat)
  invFun q := (q.2.natPred, q.1.natPred)
  left_inv p := by simp
  right_inv q := by simp

theorem facePair_faceIdx (p : ℕ × ℕ) : facePair (faceIdx p) = Step.face p.1 p.2 := by
  simp [faceIdx, facePair]

theorem tsum_face (g : Step → ℝ≥0∞) :
    ∑' q : ℕ+ × ℕ+, g (facePair q) = ∑' p : ℕ × ℕ, g (Step.face p.1 p.2) := by
  rw [← faceIdx.tsum_eq]
  simp only [facePair_faceIdx]

theorem lintegral_nu_face (W : Weights) (f : Step → ℝ≥0∞) :
    ∫⁻ s, f s ∂W.nu = W.nuMass Step.east * f Step.east +
      ∑' p : ℕ × ℕ, W.nuMass (Step.face p.1 p.2) * f (Step.face p.1 p.2) := by
  rw [lintegral_nu_tsum, tsum_step, tsum_face (fun s => W.nuMass s * f s)]



variable (W : Weights)

theorem tsum_face_mass_fst :
    ∑' p : ℕ × ℕ, (p.1 : ℝ≥0∞) * W.nuMass (Step.face p.1 p.2) = W.nuMass Step.east := by
  have h := lintegral_ofReal_neg_Lstep W
  rw [lintegral_nu_face] at h
  simp only [Lstep_east, Lstep_face] at h
  have e : ENNReal.ofReal (-((1 : ℤ) : ℝ)) = 0 := ENNReal.ofReal_of_nonpos (by norm_num)
  rw [e, mul_zero, zero_add] at h
  rw [nuMass_east]
  rw [← h]
  refine tsum_congr fun p => ?_
  simp [mul_comm]

theorem tsum_face_mass_A :
    ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) * ((p.1 : ℝ≥0∞) + 1)) * W.nuMass (Step.face p.1 p.2) =
      ENNReal.ofReal (W.sigmaL ^ 2) := by
  have hint : ∫ s, ((Lstep s : ℤ) : ℝ) ^ 2 ∂W.nu = W.sigmaL ^ 2 := by
    rw [sigmaL_sq, variance_Lstep_eq]
  rw [← hint, ofReal_integral_eq_lintegral_ofReal (integrable_Lstep_sq W)
    (Filter.Eventually.of_forall fun s => sq_nonneg _)]
  rw [lintegral_nu_face]
  simp only [Lstep_east, Lstep_face]
  have e : ENNReal.ofReal (((1 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [e, mul_one]
  have e2 : ∀ p : ℕ × ℕ, ENNReal.ofReal ((((-(p.1 : ℤ)) : ℤ) : ℝ) ^ 2) = (p.1 : ℝ≥0∞) ^ 2 := by
    intro p
    simp [ENNReal.ofReal_pow, ENNReal.ofReal_natCast]
  simp only [e2]
  rw [← tsum_face_mass_fst W]
  rw [← tsum_add]
  exact tsum_congr fun p => by ring



theorem integrable_LR_nu :
    Integrable (fun s : Step => ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) W.nu := by
  refine ((integrable_Lstep_sq W).add (integrable_sq_Rstep W)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul]
  nlinarith [abs_nonneg ((Lstep s : ℤ) : ℝ), abs_nonneg ((Rstep s : ℤ) : ℝ),
    sq_abs ((Lstep s : ℤ) : ℝ), sq_abs ((Rstep s : ℤ) : ℝ),
    sq_nonneg (|((Lstep s : ℤ) : ℝ)| - |((Rstep s : ℤ) : ℝ)|)]

theorem memLp_two_Lstep_nu : MemLp (fun s : Step => ((Lstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_Lstep_sq W)

theorem memLp_two_Rstep_nu : MemLp (fun s : Step => ((Rstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_sq_Rstep W)

theorem rho_mul_sigma_eq :
    W.rho * (W.sigmaL * W.sigmaR) =
      ∫ s, ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ) ∂W.nu := by
  have hσ : W.sigmaL * W.sigmaR ≠ 0 := (mul_pos (sigmaL_pos W) (sigmaR_pos W)).ne'
  have h := ProbabilityTheory.covariance_eq_sub (memLp_two_Lstep_nu W) (memLp_two_Rstep_nu W)
  rw [integral_Lstep W, integral_Rstep W] at h
  unfold Weights.rho
  rw [div_mul_cancel₀ _ hσ]
  have h' : ProbabilityTheory.covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ))
      (fun s : Step => ((s.vec.2 : ℤ) : ℝ)) W.nu = _ := h
  rw [h']
  simp [Lstep, Rstep]

theorem tsum_face_mass_B :
    ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) * ((p.2 : ℝ≥0∞) + 1)) * W.nuMass (Step.face p.1 p.2) =
      ENNReal.ofReal (-(W.rho * (W.sigmaL * W.sigmaR))) := by
  have hint : ∫ s, -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) ∂W.nu =
      -(W.rho * (W.sigmaL * W.sigmaR)) := by
    rw [integral_neg, rho_mul_sigma_eq]
  have hnn : ∀ s : Step, 0 ≤ -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) := by
    intro s
    cases s with
    | east => simp
    | face x y =>
      simp only [Lstep_face, Rstep_face, Int.cast_neg, Int.cast_natCast]
      have : (0 : ℝ) ≤ (x : ℝ) * y := by positivity
      linarith
  have hI : Integrable (fun s : Step => -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ))) W.nu :=
    (integrable_LR_nu W).neg
  rw [← hint, ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn)]
  rw [lintegral_nu_face]
  simp only [Lstep_east, Rstep_east, Lstep_face, Rstep_face]
  have e : ENNReal.ofReal (-(((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ))) = 1 := by simp
  rw [e, mul_one]
  have e2 : ∀ p : ℕ × ℕ, ENNReal.ofReal (-((((-(p.1 : ℤ)) : ℤ) : ℝ) * ((p.2 : ℤ) : ℝ))) =
      (p.1 : ℝ≥0∞) * (p.2 : ℝ≥0∞) := by
    intro p
    have : -((((-(p.1 : ℤ)) : ℤ) : ℝ) * ((p.2 : ℤ) : ℝ)) = (p.1 : ℝ) * (p.2 : ℝ) := by
      push_cast; ring
    rw [this, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp only [e2]
  rw [← tsum_face_mass_fst W]
  rw [← tsum_add]
  exact tsum_congr fun p => by ring



/-- Index set of the events `E^k_{ij}`: `⟨(i, j), u⟩` with `u < i` stands for `k = u + 1`. -/
abbrev EIdx := Σ p : ℕ × ℕ, Fin p.1

namespace EIdx

/-- The index `k` of `E^k_{ij}`. -/
def k (t : EIdx) : ℕ := (t.2 : ℕ) + 1
/-- The index `i`. -/
def i (t : EIdx) : ℕ := t.1.1
/-- The index `j`. -/
def j (t : EIdx) : ℕ := t.1.2
/-- `a = i + 1 - k`. -/
def a (t : EIdx) : ℕ := t.1.1 - (t.2 : ℕ)
/-- `b = j + 1`. -/
def b (t : EIdx) : ℕ := t.1.2 + 1

theorem one_le_k (t : EIdx) : 1 ≤ t.k := Nat.le_add_left _ _
theorem k_le_i (t : EIdx) : t.k ≤ t.i := t.2.2
theorem a_eq (t : EIdx) : t.i + 1 - t.k = t.a := by
  unfold k i a; omega

end EIdx

theorem tsum_eidx (F : EIdx → ℝ≥0∞) :
    ∑' t : EIdx, F t = ∑' p : ℕ × ℕ, ∑ u : Fin p.1, F ⟨p, u⟩ := by
  rw [tsum_sigma']
  exact tsum_congr fun p => tsum_fintype _

theorem sum_range_sub_mul_two (n : ℕ) : 2 * ∑ u ∈ Finset.range n, (n - u) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : ∑ u ∈ Finset.range n, (n + 1 - u) = ∑ u ∈ Finset.range n, (n - u) + n := by
      have h : ∑ u ∈ Finset.range n, (n + 1 - u) = ∑ u ∈ Finset.range n, ((n - u) + 1) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have := Finset.mem_range.1 hu
        omega
      rw [h, Finset.sum_add_distrib]
      simp
    rw [this]
    simp only [Nat.add_sub_cancel_left] at *
    nlinarith [ih]

/-- Weight of `E^k_{ij}`: `ν(-i,j) / ν(1,-1)`. -/
noncomputable def eWeight (W : Weights) (t : EIdx) : ℝ≥0∞ :=
  W.nuMass (Step.face t.i t.j) / W.nuMass Step.east

theorem eWeight_tsum (W : Weights) : ∑' t : EIdx, eWeight W t = 1 := by
  rw [tsum_eidx]
  have : ∀ p : ℕ × ℕ, ∑ u : Fin p.1, eWeight W ⟨p, u⟩ =
      (p.1 : ℝ≥0∞) * W.nuMass (Step.face p.1 p.2) / W.nuMass Step.east := by
    intro p
    simp only [eWeight, EIdx.i, EIdx.j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_div_assoc]
  simp only [this]
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_face_mass_fst W]
  exact ENNReal.mul_inv_cancel (by rw [nuMass_east]; exact (c_pos W).ne') (by rw [nuMass_east]; exact c_ne_top W)

theorem eWeight_tsum_a (W : Weights) :
    2 * ∑' t : EIdx, eWeight W t * (t.a : ℝ≥0∞) =
      ENNReal.ofReal (W.sigmaL ^ 2) / W.nuMass Step.east := by
  rw [tsum_eidx, ← ENNReal.tsum_mul_left, ← tsum_face_mass_A W]
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  have h1 : ∑ u : Fin p.1, eWeight W ⟨p, u⟩ * (EIdx.a ⟨p, u⟩ : ℝ≥0∞) =
      W.nuMass (Step.face p.1 p.2) * (W.nuMass Step.east)⁻¹ * ((∑ u ∈ Finset.range p.1, (p.1 - u) : ℕ) : ℝ≥0∞) := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => p.1 - u) p.1, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [eWeight, EIdx.a, EIdx.i, EIdx.j, div_eq_mul_inv]
  rw [h1]
  have h2 : (2 : ℝ≥0∞) * ((∑ u ∈ Finset.range p.1, (p.1 - u) : ℕ) : ℝ≥0∞) =
      (p.1 : ℝ≥0∞) * ((p.1 : ℝ≥0∞) + 1) := by
    have := sum_range_sub_mul_two p.1
    exact_mod_cast this
  calc 2 * (W.nuMass (Step.face p.1 p.2) * (W.nuMass Step.east)⁻¹ *
        ((∑ u ∈ Finset.range p.1, (p.1 - u) : ℕ) : ℝ≥0∞))
      = W.nuMass (Step.face p.1 p.2) * (W.nuMass Step.east)⁻¹ *
        (2 * ((∑ u ∈ Finset.range p.1, (p.1 - u) : ℕ) : ℝ≥0∞)) := by ring
    _ = _ := by rw [h2]; ring



theorem eWeight_tsum_b (W : Weights) :
    ∑' t : EIdx, eWeight W t * (t.b : ℝ≥0∞) =
      ENNReal.ofReal (-(W.rho * (W.sigmaL * W.sigmaR))) / W.nuMass Step.east := by
  rw [tsum_eidx, ← tsum_face_mass_B W]
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [eWeight, EIdx.b, EIdx.j, EIdx.i, div_eq_mul_inv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring


theorem nuMass_east_toReal_pos (W : Weights) : 0 < (W.nuMass Step.east).toReal := by
  rw [nuMass_east]
  exact ENNReal.toReal_pos (c_pos W).ne' (c_ne_top W)

theorem nuMass_ne_top (W : Weights) (s : Step) : W.nuMass s ≠ ⊤ := by
  rw [← nu_singleton W s]
  exact measure_ne_top _ _

theorem eWeight_ne_top (W : Weights) (t : EIdx) : eWeight W t ≠ ⊤ := by
  unfold eWeight
  refine ENNReal.div_ne_top (nuMass_ne_top W _) ?_
  rw [nuMass_east]; exact (c_pos W).ne'

theorem eWeight_real_tsum_a (W : Weights) :
    Summable (fun t : EIdx => (eWeight W t).toReal * (t.a : ℝ)) ∧
      ∑' t : EIdx, (eWeight W t).toReal * (t.a : ℝ) =
        W.sigmaL ^ 2 / (2 * (W.nuMass Step.east).toReal) := by
  have hc := nuMass_east_toReal_pos W
  have hne : W.nuMass Step.east ≠ 0 := by rw [nuMass_east]; exact (c_pos W).ne'
  have hS : ∑' t : EIdx, eWeight W t * (t.a : ℝ≥0∞) ≠ ⊤ := by
    intro h
    have h2 := eWeight_tsum_a W
    rw [h] at h2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.mul_top] at h2
    have : ENNReal.ofReal (W.sigmaL ^ 2) / W.nuMass Step.east ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.ofReal_ne_top hne
    exact this h2.symm
  have hterm : ∀ t : EIdx, eWeight W t * (t.a : ℝ≥0∞) ≠ ⊤ := fun t =>
    ENNReal.mul_ne_top (eWeight_ne_top W t) (ENNReal.natCast_ne_top _)
  have hsum : Summable (fun t : EIdx => (eWeight W t * (t.a : ℝ≥0∞)).toReal) :=
    ENNReal.summable_toReal hS
  have hreal : ∀ t : EIdx, (eWeight W t * (t.a : ℝ≥0∞)).toReal =
      (eWeight W t).toReal * (t.a : ℝ) := fun t => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [hreal] at hsum
  refine ⟨hsum, ?_⟩
  have h1 : ∑' t : EIdx, (eWeight W t).toReal * (t.a : ℝ) =
      (∑' t : EIdx, eWeight W t * (t.a : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq hterm]
    exact tsum_congr fun t => (hreal t).symm
  rw [h1]
  have h2 := congrArg ENNReal.toReal (eWeight_tsum_a W)
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  simp only [ENNReal.toReal_ofNat] at h2
  have h3 : (∑' t : EIdx, eWeight W t * (t.a : ℝ≥0∞)).toReal =
      W.sigmaL ^ 2 / (W.nuMass Step.east).toReal / 2 := by linarith
  rw [h3]
  field_simp

theorem eWeight_real_tsum_b (W : Weights) :
    Summable (fun t : EIdx => (eWeight W t).toReal * (t.b : ℝ)) ∧
      ∑' t : EIdx, (eWeight W t).toReal * (t.b : ℝ) =
        -(W.rho * (W.sigmaL * W.sigmaR)) / (W.nuMass Step.east).toReal := by
  have hc := nuMass_east_toReal_pos W
  have hne : W.nuMass Step.east ≠ 0 := by rw [nuMass_east]; exact (c_pos W).ne'
  have hS : ∑' t : EIdx, eWeight W t * (t.b : ℝ≥0∞) ≠ ⊤ := by
    rw [eWeight_tsum_b]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hne
  have hterm : ∀ t : EIdx, eWeight W t * (t.b : ℝ≥0∞) ≠ ⊤ := fun t =>
    ENNReal.mul_ne_top (eWeight_ne_top W t) (ENNReal.natCast_ne_top _)
  have hsum : Summable (fun t : EIdx => (eWeight W t * (t.b : ℝ≥0∞)).toReal) :=
    ENNReal.summable_toReal hS
  have hreal : ∀ t : EIdx, (eWeight W t * (t.b : ℝ≥0∞)).toReal =
      (eWeight W t).toReal * (t.b : ℝ) := fun t => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [hreal] at hsum
  refine ⟨hsum, ?_⟩
  have h1 : ∑' t : EIdx, (eWeight W t).toReal * (t.b : ℝ) =
      (∑' t : EIdx, eWeight W t * (t.b : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq hterm]
    exact tsum_congr fun t => (hreal t).symm
  rw [h1, eWeight_tsum_b, ENNReal.toReal_div]
  have hnn : 0 ≤ -(W.rho * (W.sigmaL * W.sigmaR)) := by
    have := BipolarUniversality.Params.rho_lt_zero W
    have h2 : 0 < W.sigmaL * W.sigmaR :=
      mul_pos (sigmaL_pos W) (sigmaR_pos W)
    nlinarith
  rw [ENNReal.toReal_ofReal hnn]

end BipolarUniversality.Sec5

end
