/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.FirstStepAe
public import BipolarBusemann.Frozen.Anchors.thm_1_7_i
public import BipolarBusemann.Frozen.Anchors.thm_1_7_ii
public import BipolarBusemann.Frozen.Anchors.prop_1_8_i
public import BipolarBusemann.Frozen.Anchors.prop_1_8_ii
public import BipolarBusemann.Frozen.Anchors.prop_1_8_v

/-!
# Proposition 4.3, characteristic-function bookkeeping (packet P8)

`cfZ μ f t = ∫ exp(i t f) dμ` for an integer-valued `f`; additivity under independence, invariance under
`IdentDistrib`, and the power law for sums of i.i.d. integer variables.  For the canonical Busemann
functions `Xcan`, `Ycan`, `Zcan` (`busLim`, `busLimY`, `busLimZ` of `shiftSeq ξ 0`, which a.s. satisfy
the Busemann hypotheses) and `P(t) = E e^{itX(1)}`, `Q(t) = E e^{-itY(1)}`:

* `cfZ_Xpow`: `E e^{itX(m)} = P(t)^m`; `cfZ_negYpow`: `E e^{-itY(m)} = Q(t)^m`;
* `cfZ_X_negY`: `E e^{it(X(a) - Y(b))} = P(t)^a Q(t)^b` (`X(1)`, `Y(1)` independent: `prop_1_8_v`);
* `cfZ_S`: `E e^{it(X(1) - Y(1))} = P(t) Q(t)` (eq. (4.15)).
-/

@[expose] public section

noncomputable section

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant MeasureTheory ProbabilityTheory

namespace BipolarUniversality.FuncEq

/-- Characteristic function of an integer-valued random variable at a real argument. -/
noncomputable def cfZ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((t * (f ω : ℝ) : ℝ) : ℂ)) ∂μ

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_expInt (t : ℝ) : Measurable fun z : ℤ => Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)) :=
  Measurable.of_discrete

theorem cfZ_add_indep [IsProbabilityMeasure μ] {f g : Ω → ℤ} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g μ) (t : ℝ) : cfZ μ (fun ω => f ω + g ω) t = cfZ μ f t * cfZ μ g t := by
  unfold cfZ
  have e : ∀ ω, Complex.exp (Complex.I * ((t * ((f ω + g ω : ℤ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (f ω : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * (g ω : ℝ) : ℝ) : ℂ)) := fun ω => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  have hi := h.comp (measurable_expInt t) (measurable_expInt t)
  exact hi.integral_fun_mul_eq_mul_integral
    ((measurable_expInt t).comp hf).aestronglyMeasurable ((measurable_expInt t).comp hg).aestronglyMeasurable

theorem cfZ_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {f : Ω → ℤ} {g : Ω' → ℤ}
    (h : IdentDistrib f g μ ν) (t : ℝ) : cfZ μ f t = cfZ ν g t := by
  unfold cfZ
  have h1 := integral_map h.aemeasurable_fst
    (f := fun z : ℤ => Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)))
    (measurable_expInt t).aestronglyMeasurable
  have h2 := integral_map h.aemeasurable_snd
    (f := fun z : ℤ => Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)))
    (measurable_expInt t).aestronglyMeasurable
  rw [← h1, ← h2, h.map_eq]

theorem cfZ_congr_ae {f g : Ω → ℤ} (h : f =ᵐ[μ] g) (t : ℝ) : cfZ μ f t = cfZ μ g t := by
  unfold cfZ
  refine integral_congr_ae (h.mono fun ω hω => ?_)
  simp only [hω]

theorem cfZ_sum_iid [IsProbabilityMeasure μ] {g : ℕ → Ω → ℤ} (hm : ∀ k, Measurable (g k))
    (hind : iIndepFun g μ) (hid : ∀ k, IdentDistrib (g k) (g 0) μ μ) (m : ℕ) (t : ℝ) :
    cfZ μ (fun ω => ∑ k : Fin m, g k ω) t = (cfZ μ (g 0) t) ^ m := by
  have hind' : iIndepFun (fun k : Fin m => g k) μ := hind.precomp Fin.val_injective
  have e : ∀ ω, Complex.exp (Complex.I * ((t * ((∑ k : Fin m, g k ω : ℤ) : ℝ) : ℝ) : ℂ)) =
      ∏ k : Fin m, Complex.exp (Complex.I * ((t * (g k ω : ℝ) : ℝ) : ℂ)) := fun ω => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold cfZ
  simp only [e]
  rw [hind'.integral_fun_prod_comp (𝓧 := fun _ => ℤ)
    (f := fun (_ : Fin m) (z : ℤ) => Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ)))
    (fun k => (hm k).aemeasurable) (fun _ => (measurable_expInt t).aestronglyMeasurable)]
  have : ∀ k : Fin m, ∫ ω, Complex.exp (Complex.I * ((t * (g k ω : ℝ) : ℝ) : ℂ)) ∂μ = cfZ μ (g 0) t :=
    fun k => cfZ_identDistrib (hid k) t
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

end


/-! ### The canonical Busemann functions on the two-sided walk -/

/-- The canonical version of `𝒳` on `ξ : ℤ → Step`. -/
noncomputable def Xcan (X : XDPKind) (ξ : ℤ → Step) (k : ℤ) : ℤ := busLim X (shiftSeq ξ 0) k

/-- The canonical version of `𝒴` on `ξ : ℤ → Step`. -/
noncomputable def Ycan (X : XDPKind) (ξ : ℤ → Step) (k : ℕ) : ℤ := busLimY X (shiftSeq ξ 0) k

/-- The canonical version of `𝒴_{-1}` on `ξ : ℤ → Step`. -/
noncomputable def Zcan (X : XDPKind) (ξ : ℤ → Step) (k : ℕ) : ℤ := busLimZ X (shiftSeq ξ 0) k

theorem measurable_Xcan (X : XDPKind) : Measurable (Xcan X) := measurable_busLim_shift X 0
theorem measurable_Ycan (X : XDPKind) : Measurable (Ycan X) := measurable_busLimY_shift X 0
theorem measurable_Zcan (X : XDPKind) : Measurable (Zcan X) := measurable_busLimZ_shift X 0

theorem Xcan_zero (X : XDPKind) (ξ : ℤ → Step) : Xcan X ξ 0 = 0 := busLim_zero' X _
theorem Ycan_zero (X : XDPKind) (ξ : ℤ → Step) : Ycan X ξ 0 = 0 := busLimY_zero' X _

theorem hBX_can (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => Xcan X ξ k.1) :=
  (ae_thm16 W X).mono fun _ h => h.2

theorem hBY_can (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Ycan X ξ k.1.toNat) :=
  (ae_prop18_y W X).mono fun _ h => h.2

theorem hBZ_can (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Zcan X ξ k.1.toNat) :=
  (prop18_z_unconditional W X).mono fun _ h => h.2

/-- `P(t) = E e^{itX(1)}`. -/
noncomputable def PPc (W : Weights) (X : XDPKind) (t : ℝ) : ℂ := cfZ W.lawZ (fun ξ => Xcan X ξ 1) t

/-- `Q(t) = E e^{-itY(1)}`. -/
noncomputable def QQc (W : Weights) (X : XDPKind) (t : ℝ) : ℂ := cfZ W.lawZ (fun ξ => -Ycan X ξ 1) t

theorem cfZ_Xpow (W : Weights) (X : XDPKind) (m : ℕ) (t : ℝ) :
    cfZ W.lawZ (fun ξ => Xcan X ξ m) t = PPc W X t ^ m := by
  have hind := thm_1_7_i W X (Xcan X) (measurable_Xcan X) (hBX_can W X)
  have hid := (thm_1_7_ii W X (Xcan X) (measurable_Xcan X) (hBX_can W X)).1
  set g : ℕ → (ℤ → Step) → ℤ := fun k ξ => Xcan X ξ ((k : ℤ) + 1) - Xcan X ξ (k : ℤ) with hg
  have hgm : ∀ k, Measurable (g k) := fun k =>
    ((measurable_pi_apply _).comp (measurable_Xcan X)).sub ((measurable_pi_apply _).comp (measurable_Xcan X))
  have hind' : iIndepFun g W.lawZ := by
    have := hind.precomp (g := fun k : ℕ => (k : ℤ) + 1) (fun a b h => by simpa using h)
    convert this using 2 with k
    funext ξ
    simp [hg]
  have hid' : ∀ k, IdentDistrib (g k) (g 0) W.lawZ W.lawZ := fun k => by
    have := hid ((k : ℤ) + 1) (by omega)
    have e0 : g 0 = fun ξ => Xcan X ξ 1 - Xcan X ξ 0 := by funext ξ; simp [hg]
    rw [e0]
    simpa [hg] using this
  have := cfZ_sum_iid hgm hind' hid' m t
  have e1 : (fun ξ => ∑ k : Fin m, g k ξ) = fun ξ => Xcan X ξ m := by
    funext ξ
    simp only [hg]
    rw [Fin.sum_univ_eq_sum_range (fun k => Xcan X ξ ((k : ℤ) + 1) - Xcan X ξ (k : ℤ)) m]
    have := Finset.sum_range_sub (fun k : ℕ => Xcan X ξ (k : ℤ)) m
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this, Nat.cast_zero, Xcan_zero]; ring
  have e2 : g 0 = fun ξ => Xcan X ξ 1 := by funext ξ; simp [hg, Xcan_zero]
  rw [e1, e2] at this
  exact this


theorem cfZ_negYpow (W : Weights) (X : XDPKind) (m : ℕ) (t : ℝ) :
    cfZ W.lawZ (fun ξ => -Ycan X ξ m) t = QQc W X t ^ m := by
  have hind := prop_1_8_i W X (Ycan X) (measurable_Ycan X) (hBY_can W X)
  have hid := prop_1_8_ii W X (Ycan X) (measurable_Ycan X) (hBY_can W X)
  set g : ℕ → (ℤ → Step) → ℤ := fun k ξ => -(Ycan X ξ (k + 1) - Ycan X ξ k) with hg
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (((measurable_pi_apply _).comp (measurable_Ycan X)).sub
      ((measurable_pi_apply _).comp (measurable_Ycan X))).neg
  have hind' : iIndepFun g W.lawZ := by
    have h1 := hind.precomp (g := Nat.succPNat) (fun a b h => by simpa using h)
    have h2 := h1.comp (fun _ => fun z : ℤ => -z) (fun _ => measurable_neg)
    convert h2 using 2 with k
    funext ξ
    simp [hg]
  have hid' : ∀ k, IdentDistrib (g k) (g 0) W.lawZ W.lawZ := fun k => by
    have h1 := (hid (Nat.succPNat k)).comp (u := fun z : ℤ => -z) measurable_neg
    have e0 : g 0 = (fun z : ℤ => -z) ∘ fun ξ => Ycan X ξ 1 - Ycan X ξ 0 := by
      funext ξ; simp [hg]
    have ek : g k = (fun z : ℤ => -z) ∘ fun ξ => Ycan X ξ (Nat.succPNat k) - Ycan X ξ ((Nat.succPNat k : ℕ) - 1) := by
      funext ξ; simp [hg]
    rw [e0, ek]
    exact h1
  have := cfZ_sum_iid hgm hind' hid' m t
  have e1 : (fun ξ => ∑ k : Fin m, g k ξ) = fun ξ => -Ycan X ξ m := by
    funext ξ
    simp only [hg]
    rw [Fin.sum_univ_eq_sum_range (fun k => -(Ycan X ξ (k + 1) - Ycan X ξ k)) m, Finset.sum_neg_distrib]
    have := Finset.sum_range_sub (fun k : ℕ => Ycan X ξ k) m
    rw [this, Ycan_zero]; ring
  have e2 : g 0 = fun ξ => -Ycan X ξ 1 := by funext ξ; simp [hg, Ycan_zero]
  rw [e1, e2] at this
  exact this

theorem indep_Xcan_Ycan (W : Weights) (X : XDPKind) (a b : ℕ) :
    IndepFun (fun ξ => Xcan X ξ (a : ℤ)) (fun ξ => -Ycan X ξ b) W.lawZ := by
  have h := prop_1_8_v W X (Xcan X) (measurable_Xcan X) (hBX_can W X) (Ycan X) (measurable_Ycan X)
    (hBY_can W X)
  have h' := h.symm.comp (φ := fun x : ℕ → ℤ => x a) (ψ := fun y : ℕ → ℤ => -y b) (_mγ := inferInstance) (_mγ' := inferInstance)
    (by fun_prop) (by fun_prop)
  exact h'

theorem cfZ_X_negY (W : Weights) (X : XDPKind) (a b : ℕ) (t : ℝ) :
    cfZ W.lawZ (fun ξ => Xcan X ξ (a : ℤ) + -Ycan X ξ b) t = PPc W X t ^ a * QQc W X t ^ b := by
  rw [cfZ_add_indep (f := fun ξ => Xcan X ξ (a : ℤ)) (g := fun ξ => -Ycan X ξ b)
    ((measurable_pi_apply _).comp (measurable_Xcan X))
    (((measurable_pi_apply _).comp (measurable_Ycan X)).neg) (indep_Xcan_Ycan W X a b) t,
    cfZ_Xpow, cfZ_negYpow]

theorem cfZ_S (W : Weights) (X : XDPKind) (t : ℝ) :
    cfZ W.lawZ (fun ξ => Xcan X ξ 1 - Ycan X ξ 1) t = PPc W X t * QQc W X t := by
  have := cfZ_X_negY W X 1 1 t
  simpa [sub_eq_add_neg] using this

end BipolarUniversality.FuncEq

end
