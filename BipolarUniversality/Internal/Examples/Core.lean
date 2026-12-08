module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Internal.Walk.Donsker

/-!
# Weights from moment data (§1.4 examples)

A generic constructor for `Weights` from an array `ω' i j` (`i = a - 1`, `j = b - 1`) together with the
values of the six sums needed in (1.3)-(1.5) and (1.9); gives the step law mass `c` and `ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BipolarUniversality.Examples

open BipolarBusemann BipolarBusemann.Internal.Walk

/-- The reindexing `ℕ × ℕ ≃ ℕ+ × ℕ+`, `(i, j) ↦ (i + 1, j + 1)`. -/
def succEquiv : ℕ × ℕ ≃ ℕ+ × ℕ+ :=
  Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm

theorem succEquiv_apply (q : ℕ × ℕ) : succEquiv q = (q.1.succPNat, q.2.succPNat) := rfl

theorem tsum_pnat_prod (g : ℕ+ × ℕ+ → ℝ≥0∞) :
    ∑' p : ℕ+ × ℕ+, g p = ∑' q : ℕ × ℕ, g (q.1.succPNat, q.2.succPNat) :=
  (succEquiv.tsum_eq g).symm

theorem pow_succ_cube (i : ℕ) : (i + 1) ^ 3 ≤ 4 * (i ^ 3 + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · norm_num
  · have h2 : i ≤ i ^ 2 := by nlinarith
    have h3 : i ^ 2 ≤ i ^ 3 := by nlinarith [pow_pos h 2]
    nlinarith


theorem natPred_succPNat' (i : ℕ) : i.succPNat.natPred = i := Nat.natPred_succPNat i

/-- The weights built from `ω'`. -/
def mkOmega (ω' : ℕ → ℕ → ℝ≥0) (a b : ℕ+) : ℝ≥0 := ω' a.natPred b.natPred

theorem exists_weights
    (ω' : ℕ → ℕ → ℝ≥0) (hnd : ∃ i j, i ≠ j ∧ ω' i j ≠ 0) (Z : ℝ)
    (hZ : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) = ENNReal.ofReal Z)
    (h1 : ∑' p : ℕ × ℕ, (p.1 : ℝ≥0∞) * ω' p.1 p.2 = 1)
    (h1' : ∑' p : ℕ × ℕ, (p.2 : ℝ≥0∞) * ω' p.1 p.2 = 1)
    (h3 : ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ 3 + (p.2 : ℝ≥0∞) ^ 3) * ω' p.1 p.2 ≠ ⊤) :
    ∃ W : Weights, (∀ a b : ℕ+, W.ω a b = ω' a.natPred b.natPred) := by
  have hZt : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) ≠ ⊤ := by rw [hZ]; exact ENNReal.ofReal_ne_top
  refine ⟨⟨mkOmega ω', 1, one_pos, ?_, ?_, ?_, ?_⟩, fun a b => rfl⟩
  · obtain ⟨i, j, hij, h⟩ := hnd
    refine ⟨i.succPNat, j.succPNat, ?_, ?_⟩
    · intro h'; apply hij; have := congrArg PNat.natPred h'
      simpa [natPred_succPNat'] using this
    · simpa [mkOmega, natPred_succPNat'] using h
  · rw [tsum_pnat_prod]
    simpa [mkOmega, natPred_succPNat'] using h1
  · rw [tsum_pnat_prod]
    simpa [mkOmega, natPred_succPNat'] using h1'
  · rw [tsum_pnat_prod]
    have hc : ∀ n : ℕ, ((n.succPNat : ℕ) : ℝ≥0∞) ^ (2 + (1 : ℝ)) ≤ 4 * ((n : ℝ≥0∞) ^ 3 + 1) := by
      intro n
      have e : (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
      rw [e, ENNReal.rpow_natCast, Nat.succPNat_coe]
      have := pow_succ_cube n
      exact_mod_cast this
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun q : ℕ × ℕ =>
      4 * (((q.1 : ℝ≥0∞) ^ 3 + (q.2 : ℝ≥0∞) ^ 3) * ω' q.1 q.2) + 8 * (ω' q.1 q.2 : ℝ≥0∞))
      (fun q => ?_)) ?_
    · simp only [mkOmega, natPred_succPNat']
      calc _ ≤ (4 * ((q.1 : ℝ≥0∞) ^ 3 + 1) + 4 * ((q.2 : ℝ≥0∞) ^ 3 + 1)) * ω' q.1 q.2 := by
            gcongr <;> exact hc _
        _ = _ := by ring
    · rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · exact ENNReal.mul_lt_top (by simp) h3.lt_top
      · exact ENNReal.mul_lt_top (by simp) (hZ ▸ ENNReal.ofReal_lt_top)


section rho

variable (W : Weights) (ω' : ℕ → ℕ → ℝ≥0)
  (hW : ∀ i j : ℕ, W.ω i.succPNat j.succPNat = ω' i j)

include hW in
theorem lint_eq (f : Step → ℝ≥0∞) (g : ℕ → ℕ → ℝ≥0∞) (hf : ∀ i j, f (.face j i) = g i j) :
    ∫⁻ s, f s ∂W.nu = W.c * (f .east + ∑' q : ℕ × ℕ, (ω' q.1 q.2 : ℝ≥0∞) * g q.1 q.2) := by
  rw [lintegral_nu, tsum_pnat_prod]
  have : ∀ q : ℕ × ℕ, (W.ω q.1.succPNat q.2.succPNat : ℝ≥0∞) * f (facePair (q.1.succPNat, q.2.succPNat))
      = (ω' q.1 q.2 : ℝ≥0∞) * g q.1 q.2 := fun q => by
    rw [hW, ← hf]
    simp [facePair]
  simp only [this]

include hW in
theorem c_eq (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) = ENNReal.ofReal Z) :
    W.c = ENNReal.ofReal (1 / (1 + Z)) := by
  unfold Weights.c
  rw [tsum_pnat_prod]
  have : ∑' q : ℕ × ℕ, (W.ω q.1.succPNat q.2.succPNat : ℝ≥0∞) = ENNReal.ofReal Z := by
    rw [← hZ]; exact tsum_congr fun q => by rw [hW]
  rw [this, one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_add (by norm_num) hZ0,
    ENNReal.ofReal_one]


include hW in
theorem integral_nonneg_eq (h : Step → ℝ) (hnn : ∀ s, 0 ≤ h s) (hint : Integrable h W.nu)
    (g : ℕ → ℕ → ℝ≥0∞) (e0 : ℝ≥0∞)
    (hf : ∀ i j, ENNReal.ofReal (h (.face j i)) = g i j) (he : ENNReal.ofReal (h .east) = e0) :
    ∫ s, h s ∂W.nu = (W.c * (e0 + ∑' q : ℕ × ℕ, (ω' q.1 q.2 : ℝ≥0∞) * g q.1 q.2)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hint.aestronglyMeasurable]
  rw [lint_eq W ω' hW (fun s => ENNReal.ofReal (h s)) g hf, he]


include hW in
theorem integral_formula (Z : ℝ) (hZ0 : 0 ≤ Z)
    (hZ : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) = ENNReal.ofReal Z)
    (h : Step → ℝ) (hnn : ∀ s, 0 ≤ h s) (hint : Integrable h W.nu)
    (g : ℕ → ℕ → ℝ≥0∞) (X : ℝ) (hX : 0 ≤ X)
    (hf : ∀ i j, ENNReal.ofReal (h (.face j i)) = g i j) (he : h .east = 1)
    (hsum : ∑' q : ℕ × ℕ, (ω' q.1 q.2 : ℝ≥0∞) * g q.1 q.2 = ENNReal.ofReal X) :
    ∫ s, h s ∂W.nu = 1 / (1 + Z) * (1 + X) := by
  rw [integral_nonneg_eq W ω' hW h hnn hint g 1 hf (by rw [he]; simp), hsum,
    c_eq W ω' hW Z hZ0 hZ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hX,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]

theorem memLp_L : MemLp (fun s : Step => ((Lstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_Lstep_sq W)

theorem memLp_R : MemLp (fun s : Step => ((Rstep s : ℤ) : ℝ)) 2 W.nu :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_sq_Rstep W)

theorem integrable_LR' :
    Integrable (fun s : Step => ((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) W.nu := by
  refine ((integrable_Lstep_sq W).add (integrable_sq_Rstep W)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul]
  nlinarith [abs_nonneg ((Lstep s : ℤ) : ℝ), abs_nonneg ((Rstep s : ℤ) : ℝ),
    sq_abs ((Lstep s : ℤ) : ℝ), sq_abs ((Rstep s : ℤ) : ℝ),
    sq_nonneg (|((Lstep s : ℤ) : ℝ)| - |((Rstep s : ℤ) : ℝ)|)]

include hW in
theorem rho_eq (Z S2 T2 M : ℝ) (hZ0 : 0 ≤ Z) (hS0 : 0 ≤ S2) (hT0 : 0 ≤ T2) (hM0 : 0 ≤ M)
    (hZ : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) = ENNReal.ofReal Z)
    (hS2 : ∑' p : ℕ × ℕ, (p.1 : ℝ≥0∞) ^ 2 * ω' p.1 p.2 = ENNReal.ofReal S2)
    (hT2 : ∑' p : ℕ × ℕ, (p.2 : ℝ≥0∞) ^ 2 * ω' p.1 p.2 = ENNReal.ofReal T2)
    (hM : ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) * (p.2 : ℝ≥0∞)) * ω' p.1 p.2 = ENNReal.ofReal M) :
    W.rho = -(1 + M) / (Real.sqrt (1 + T2) * Real.sqrt (1 + S2)) := by
  have eL : ∫ s, ((Lstep s : ℤ) : ℝ) ^ 2 ∂W.nu = 1 / (1 + Z) * (1 + T2) := by
    refine integral_formula W ω' hW Z hZ0 hZ _ (fun s => sq_nonneg _) (integrable_Lstep_sq W)
      (fun i j => (j : ℝ≥0∞) ^ 2) T2 hT0 (fun i j => ?_) (by simp) ?_
    · simp only [Lstep_face, Int.cast_neg, Int.cast_natCast, neg_sq]
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [← hT2]; exact tsum_congr fun q => mul_comm _ _
  have eR : ∫ s, ((Rstep s : ℤ) : ℝ) ^ 2 ∂W.nu = 1 / (1 + Z) * (1 + S2) := by
    refine integral_formula W ω' hW Z hZ0 hZ _ (fun s => sq_nonneg _) (integrable_sq_Rstep W)
      (fun i j => (i : ℝ≥0∞) ^ 2) S2 hS0 (fun i j => ?_) (by simp) ?_
    · simp only [Rstep_face, Int.cast_natCast]
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [← hS2]; exact tsum_congr fun q => mul_comm _ _
  have eM : ∫ s, -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ)) ∂W.nu = 1 / (1 + Z) * (1 + M) := by
    refine integral_formula W ω' hW Z hZ0 hZ (fun s => -(((Lstep s : ℤ) : ℝ) * ((Rstep s : ℤ) : ℝ))) (fun s => ?_) (integrable_LR' W).neg
      (fun i j => (i : ℝ≥0∞) * (j : ℝ≥0∞)) M hM0 (fun i j => ?_) (by simp) ?_
    · cases s with
      | east => simp
      | face x y =>
        simp only [Lstep_face, Rstep_face, Int.cast_neg, Int.cast_natCast]
        have : (0 : ℝ) ≤ (x : ℝ) * y := by positivity
        linarith
    · simp only [Lstep_face, Rstep_face, Int.cast_neg, Int.cast_natCast]
      rw [show -(-(j : ℝ) * (i : ℝ)) = (i : ℝ) * (j : ℝ) by ring, ENNReal.ofReal_mul (by positivity)]
      simp
    · rw [← hM]; exact tsum_congr fun q => mul_comm _ _
  have hcov := covariance_eq_sub (memLp_L W) (memLp_R W)
  rw [integral_Lstep W, integral_Rstep W] at hcov
  have hσL : W.sigmaL = Real.sqrt (1 / (1 + Z) * (1 + T2)) := by
    unfold Weights.sigmaL
    have := variance_Lstep_eq W
    rw [eL] at this
    exact congrArg Real.sqrt this
  have hσR : W.sigmaR = Real.sqrt (1 / (1 + Z) * (1 + S2)) := by
    unfold Weights.sigmaR
    have := variance_Rstep_eq W
    rw [eR] at this
    exact congrArg Real.sqrt this
  have hcov' : covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) (fun s : Step => ((s.vec.2 : ℤ) : ℝ))
      W.nu = -(1 / (1 + Z) * (1 + M)) := by
    have h' : covariance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) (fun s : Step => ((s.vec.2 : ℤ) : ℝ))
      W.nu = _ := hcov
    rw [h', ← eM, integral_neg]
    simp [Pi.mul_apply]
  unfold Weights.rho
  rw [hcov', hσL, hσR]
  have hc : (0 : ℝ) < 1 / (1 + Z) := by positivity
  have h1 : 0 < Real.sqrt (1 + T2) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (1 + S2) := Real.sqrt_pos.2 (by linarith)
  rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
  have hs := Real.mul_self_sqrt hc.le
  have hs0 : 0 < Real.sqrt (1 / (1 + Z)) := Real.sqrt_pos.2 hc
  generalize 1 / (1 + Z) = c at *
  generalize Real.sqrt c = t at *
  generalize Real.sqrt (1 + T2) = a at *
  generalize Real.sqrt (1 + S2) = b at *
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((1 + M) * a * b) * hs

end rho


/-- The full constructor: weights `ω'` with prescribed sums give the step law data. -/
theorem exists_weights_rho
    (ω' : ℕ → ℕ → ℝ≥0) (hnd : ∃ i j, i ≠ j ∧ ω' i j ≠ 0) (Z S2 T2 M : ℝ)
    (hZ0 : 0 ≤ Z) (hS0 : 0 ≤ S2) (hT0 : 0 ≤ T2) (hM0 : 0 ≤ M)
    (hZ : ∑' p : ℕ × ℕ, (ω' p.1 p.2 : ℝ≥0∞) = ENNReal.ofReal Z)
    (h1 : ∑' p : ℕ × ℕ, (p.1 : ℝ≥0∞) * ω' p.1 p.2 = 1)
    (h1' : ∑' p : ℕ × ℕ, (p.2 : ℝ≥0∞) * ω' p.1 p.2 = 1)
    (hS2 : ∑' p : ℕ × ℕ, (p.1 : ℝ≥0∞) ^ 2 * ω' p.1 p.2 = ENNReal.ofReal S2)
    (hT2 : ∑' p : ℕ × ℕ, (p.2 : ℝ≥0∞) ^ 2 * ω' p.1 p.2 = ENNReal.ofReal T2)
    (hM : ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) * (p.2 : ℝ≥0∞)) * ω' p.1 p.2 = ENNReal.ofReal M)
    (h3 : ∑' p : ℕ × ℕ, ((p.1 : ℝ≥0∞) ^ 3 + (p.2 : ℝ≥0∞) ^ 3) * ω' p.1 p.2 ≠ ⊤) :
    ∃ W : Weights, (∀ a b : ℕ+, W.ω a b = ω' a.natPred b.natPred) ∧
      W.nuMass .east = ENNReal.ofReal (1 / (1 + Z)) ∧
      (∀ x y : ℕ, W.nuMass (.face x y) = ENNReal.ofReal (1 / (1 + Z)) * ω' y x) ∧
      W.rho = -(1 + M) / (Real.sqrt (1 + T2) * Real.sqrt (1 + S2)) := by
  obtain ⟨W, hW⟩ := exists_weights ω' hnd Z hZ h1 h1' h3
  have hW' : ∀ i j : ℕ, W.ω i.succPNat j.succPNat = ω' i j := fun i j => by
    rw [hW]; simp
  have hc := c_eq W ω' hW' Z hZ0 hZ
  refine ⟨W, hW, hc, fun x y => ?_, rho_eq W ω' hW' Z S2 T2 M hZ0 hS0 hT0 hM0 hZ hS2 hT2 hM⟩
  simp only [Weights.nuMass, hc, hW, natPred_succPNat']

theorem gammaOf_eq (W : BipolarBusemann.Weights) :
    gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos (-W.rho)) := rfl

end BipolarUniversality.Examples
