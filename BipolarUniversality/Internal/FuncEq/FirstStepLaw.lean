module

public import BipolarUniversality.Internal.FuncEq.Prop43Char
public import BipolarUniversality.Internal.FuncEq.Prop46

/-!
# The first-step identity for Proposition 4.3

Decomposing `e^{it(X(1) - Y(1))}` according to the first step `ζ 0` of the walk (independent of the
shifted walk), with the three cases of `FirstStepAe` (face with `x ≥ 1`, face `(0, y)`, east, the last
through the events `E^1_{i+1,j}` and Proposition 4.6), gives for all real `t`
`P(t) Q(t) = ν(east) + ∑_{x,y} ν(face x y) P(t)^{y+1} Q(t)^{x+1}` (`firstStep_identity`).
-/

@[expose] public section

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Walk MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BipolarUniversality.FuncEq

noncomputable section

/-- `e^{itz}` for an integer `z`. -/
def eI (t : ℝ) (z : ℤ) : ℂ := Complex.exp (Complex.I * ((t * (z : ℝ) : ℝ) : ℂ))

theorem cfZ_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ) (t : ℝ) :
    cfZ μ f t = ∫ ω, eI t (f ω) ∂μ := rfl

theorem eI_add (t : ℝ) (a b : ℤ) : eI t (a + b) = eI t a * eI t b := by
  unfold eI
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem measurable_eI (t : ℝ) : Measurable (eI t) := Measurable.of_discrete

theorem norm_eI (t : ℝ) (z : ℤ) : ‖eI t z‖ = 1 := by
  unfold eI
  rw [Complex.norm_exp]
  simp

/-- The quantity `-X'(-1) + (Z'(0) - Z'(1))` of the shifted map, i.e. `A + B + C` on `E^1_{ij}`. -/
def Tfun (X : XDPKind) (ζ : ℕ → Step) : ℤ :=
  -busLim X ζ (-1) + (busLimZ X ζ 0 - busLimZ X ζ 1)

theorem measurable_Tfun (X : XDPKind) : Measurable (Tfun X) := by
  unfold Tfun
  exact ((measurable_busLim X (-1)).neg).add ((measurable_busLimZ X 0).sub (measurable_busLimZ X 1))

theorem integral_lawN (W : Weights) {F : (ℕ → Step) → ℂ} (hF : Measurable F) :
    ∫ ζ, F ζ ∂W.lawN = ∫ ξ, F (shiftSeq ξ 0) ∂W.lawZ := by
  rw [← map_shiftSeq_zero W]
  exact integral_map (measurable_shiftSeq 0).aemeasurable hF.aestronglyMeasurable

instance lawN_prob (W : Weights) : IsProbabilityMeasure W.lawN :=
  show IsProbabilityMeasure (iidLaw W.nu) from inferInstance

theorem integral_Epair (W : Weights) (X : XDPKind) (t : ℝ) (i j : ℕ) (hi : 1 ≤ i) :
    ∫ ζ in EsetN 1 i j, eI t (Tfun X ζ) ∂W.lawN =
      (((W.nuMass (Step.face i j) / W.nuMass Step.east).toReal : ℝ) : ℂ) *
        (QQc W X t ^ i * PPc W X t ^ (j + 1) * QQc W X t) := by
  have hE : MeasurableSet (EsetN 1 i j) := measurableSet_EsetN 1 i j
  have hF : Measurable fun ζ => eI t (Tfun X ζ) := (measurable_eI t).comp (measurable_Tfun X)
  rw [← map_shiftSeq_zero W, setIntegral_map hE hF.aestronglyMeasurable
    (measurable_shiftSeq 0).aemeasurable]
  have hpre : (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' EsetN 1 i j = EEvent 1 i j := by
    ext ξ; exact (mem_EEvent_iff 1 i j le_rfl hi ξ).symm
  rw [hpre]
  have hprob : IsProbabilityMeasure W.lawZ := inferInstance
  by_cases hν : W.nuMass (Step.face i j) = 0
  · have h0 : W.lawZ (EEvent 1 i j) = 0 := by rw [prop_4_5_proof W 1 i j le_rfl hi, hν]; simp
    rw [setIntegral_measure_zero _ h0]
    simp [hν]
  have hν' : 0 < W.nuMass (Step.face i j) := pos_iff_ne_zero.2 hν
  have hEm := measurableSet_EEvent 1 i j le_rfl hi
  have hpos : W.lawZ (EEvent 1 i j) ≠ 0 := by
    rw [prop_4_5_proof W 1 i j le_rfl hi]
    refine ENNReal.div_ne_zero.2 ⟨hν, ?_⟩
    rw [nuMass_east]
    exact c_ne_top W
  have hfin : W.lawZ (EEvent 1 i j) ≠ ∞ := measure_ne_top _ _
  obtain ⟨hind, hid1, hid2, hid3⟩ := prop_4_6_proof W X (Xcan X) (measurable_Xcan X) (hBX_can W X)
    (Ycan X) (measurable_Ycan X) (hBY_can W X) (Zcan X) (measurable_Zcan X) (hBZ_can W X) 1 i j le_rfl hi hν'
  have hprobc : IsProbabilityMeasure (cond W.lawZ (EEvent 1 i j)) := cond_isProbabilityMeasure hpos
  -- set integral against the conditional expectation
  have hcond : ∫ ξ in EEvent 1 i j, eI t (Tfun X (shiftSeq ξ 0)) ∂W.lawZ =
      (W.lawZ (EEvent 1 i j)).toReal • ∫ ξ, eI t (Tfun X (shiftSeq ξ 0)) ∂(cond W.lawZ (EEvent 1 i j)) := by
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, smul_smul, ENNReal.toReal_inv, mul_inv_cancel₀, one_smul]
    exact ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
  rw [hcond]
  set μE := cond W.lawZ (EEvent 1 i j) with hμE
  have hJ : i + 1 - 1 = i := by omega
  simp only [hJ] at hind hid1 hid2 hid3
  set f1 : (ℤ → Step) → ℤ := fun ξ => Ycan X ξ 0 - Ycan X ξ i with hf1
  set f2 : (ℤ → Step) → ℤ := fun ξ => Ycan X ξ i - Xcan X ξ (-1) with hf2
  set f3 : (ℤ → Step) → ℤ := fun ξ => Zcan X ξ 0 - Zcan X ξ 1 with hf3
  have hsum : ∀ ξ, eI t (Tfun X (shiftSeq ξ 0)) = ∏ k : Fin 3, eI t (![f1, f2, f3] k ξ) := by
    intro ξ
    rw [Fin.prod_univ_three]
    show eI t _ = eI t (f1 ξ) * eI t (f2 ξ) * eI t (f3 ξ)
    rw [← eI_add, ← eI_add]
    congr 1
    have y0 := busLimY_zero' X (shiftSeq ξ 0)
    simp only [hf1, hf2, hf3, Tfun, Xcan, Ycan, Zcan]
    omega
  have hm : ∀ k : Fin 3, AEMeasurable (![f1, f2, f3] k) μE := by
    have m1 := measurable_Ycan X
    have m2 := measurable_Xcan X
    have m3 := measurable_Zcan X
    intro k
    fin_cases k
    · exact (((measurable_pi_apply 0).comp m1).sub ((measurable_pi_apply i).comp m1)).aemeasurable
    · exact (((measurable_pi_apply i).comp m1).sub ((measurable_pi_apply (-1)).comp m2)).aemeasurable
    · exact (((measurable_pi_apply 0).comp m3).sub ((measurable_pi_apply 1).comp m3)).aemeasurable
  have hint : ∫ ξ, eI t (Tfun X (shiftSeq ξ 0)) ∂μE =
      ∏ k : Fin 3, ∫ ξ, eI t (![f1, f2, f3] k ξ) ∂μE := by
    simp only [hsum]
    exact hind.integral_fun_prod_comp (𝓧 := fun _ => ℤ) (f := fun (_ : Fin 3) (z : ℤ) => eI t z) hm
      (fun _ => (measurable_eI t).aestronglyMeasurable)
  rw [hint, Fin.prod_univ_three]
  show (W.lawZ (EEvent 1 i j)).toReal • (cfZ μE f1 t * cfZ μE f2 t * cfZ μE f3 t) = _
  have c1 : cfZ μE f1 t = QQc W X t ^ i := by
    rw [cfZ_identDistrib hid1 t, ← cfZ_negYpow W X i t]
    refine cfZ_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) t
    simp only [hf1, Ycan_zero]; ring
  have c2 : cfZ μE f2 t = PPc W X t ^ (j + 1) := by
    rw [cfZ_identDistrib hid2 t, ← cfZ_Xpow W X (j + 1) t]
    refine cfZ_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) t
    simp [Xcan_zero]
  have c3 : cfZ μE f3 t = QQc W X t := by
    rw [cfZ_identDistrib hid3 t]
    refine cfZ_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) t
    simp [QQc, Ycan_zero]
  rw [c1, c2, c3, prop_4_5_proof W 1 i j le_rfl hi]
  rw [Complex.real_smul]


/-! ### The union `E^1_{ij}`, `i ≥ 1`, and the first-step function -/

/-- `E^1_{i+1, j}` for the pair `(i, j)`. -/
def Epair (p : ℕ × ℕ) : Set (ℕ → Step) := EsetN 1 (p.1 + 1) p.2

/-- The union of the events `E^1_{ij}`, `i ≥ 1`, `j ≥ 0`. -/
def Ecal : Set (ℕ → Step) := ⋃ p, Epair p

theorem measurableSet_Epair (p : ℕ × ℕ) : MeasurableSet (Epair p) := measurableSet_EsetN 1 _ _

theorem measurableSet_Ecal : MeasurableSet Ecal := MeasurableSet.iUnion measurableSet_Epair

theorem Epair_disjoint : Pairwise (Function.onFun Disjoint Epair) := by
  have key : ∀ (ζ : ℕ → Step) (n n' i j : ℕ),
      (∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) → (ZwalkN ζ n).1 = (i : ℤ) - 1 → ζ n = Step.face i j →
      (∀ m ≤ n', 0 ≤ (ZwalkN ζ m).1) → n < n' → False := by
    intro ζ n n' i j hp hL hz hp' hlt
    have h1 := hp' (n + 1) (by omega)
    rw [ZwalkN_fst_succ_of_face hz, hL] at h1
    omega
  intro p q hpq
  refine Set.disjoint_left.2 fun ζ h1 h2 => hpq ?_
  obtain ⟨n, ⟨hp, hL⟩, hz⟩ := mem_EsetN_iff.1 h1
  obtain ⟨n', ⟨hp', hL'⟩, hz'⟩ := mem_EsetN_iff.1 h2
  have hL1 : (ZwalkN ζ n).1 = ((p.1 + 1 : ℕ) : ℤ) - 1 := by rw [hL]; push_cast; omega
  have hL2 : (ZwalkN ζ n').1 = ((q.1 + 1 : ℕ) : ℤ) - 1 := by rw [hL']; push_cast; omega
  have hnn : n = n' := by
    rcases lt_trichotomy n n' with h | h | h
    · exact (key ζ n n' _ _ hp hL1 hz hp' h).elim
    · exact h
    · exact (key ζ n' n _ _ hp' hL2 hz' hp h).elim
  subst hnn
  have := hz.symm.trans hz'
  simp only [Step.face.injEq] at this
  exact Prod.ext (by omega) this.2

open Classical in
/-- The conditional characteristic function given the first step `st`, as a function of the shifted
walk `ζ' = shiftN 1 ζ`. -/
def Hf (X : XDPKind) (t : ℝ) : Step → (ℕ → Step) → ℂ
  | Step.east, ζ' => if ζ' ∈ Ecal then eI t (Tfun X ζ') else 1
  | Step.face x y, ζ' =>
      if x = 0 then eI t (busLim X ζ' ((y + 1 : ℕ) : ℤ) - busLimY X ζ' 1) else 1

theorem measurable_Hf (X : XDPKind) (t : ℝ) (st : Step) : Measurable (Hf X t st) := by
  classical
  cases st with
  | east =>
    unfold Hf
    exact Measurable.ite measurableSet_Ecal ((measurable_eI t).comp (measurable_Tfun X)) measurable_const
  | face x y =>
    unfold Hf
    by_cases hx : x = 0
    · simp only [hx, ite_true]
      exact (measurable_eI t).comp (((measurable_busLim X _)).sub (measurable_busLimY X 1))
    · simp only [hx, ite_false]
      exact measurable_const

theorem measurable_Hf_uncurry (X : XDPKind) (t : ℝ) :
    Measurable (fun p : Step × (ℕ → Step) => Hf X t p.1 p.2) :=
  measurable_from_prod_countable_right fun st => measurable_Hf X t st

theorem norm_Hf_le (X : XDPKind) (t : ℝ) (st : Step) (ζ : ℕ → Step) : ‖Hf X t st ζ‖ ≤ 1 := by
  classical
  cases st with
  | east =>
    simp only [Hf]
    split_ifs
    · exact (norm_eI t _).le
    · simp
  | face x y =>
    simp only [Hf]
    split_ifs
    · exact (norm_eI t _).le
    · simp

theorem ae_expS_eq_Hf (W : Weights) (X : XDPKind) (t : ℝ) :
    ∀ᵐ ξ ∂W.lawZ, eI t (busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1) =
      Hf X t (shiftSeq ξ 0 0) (shiftN 1 (shiftSeq ξ 0)) := by
  filter_upwards [ae_zero_face W X, ae_zero_east W X, ae_case2 W X, ae_case1 W X] with ξ h3 h0e h2 h1
  classical
  cases hz : shiftSeq ξ 0 0 with
  | east =>
    by_cases hE : shiftN 1 (shiftSeq ξ 0) ∈ Ecal
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hE
      have := h1 hz (p.1 + 1) p.2 (by omega) hp
      simp only [Hf, hE, ite_true, this, Tfun]
    · have hz0 := h0e hz (fun i j hi hmem => hE (Set.mem_iUnion.2
        ⟨(i - 1, j), by simpa [Epair, Nat.sub_add_cancel hi] using hmem⟩))
      simp only [Hf, hE, ite_false, hz0]
      simp [eI]
  | face x y =>
    by_cases hx : x = 0
    · subst hx
      simp only [Hf, ite_true]
      rw [h2 y hz]
    · simp only [Hf, hx, ite_false]
      rw [h3 x y (by omega) hz]
      simp [eI]


/-! ### Independence of the first step and the shifted walk -/

theorem lawN_zero_eq (W : Weights) (st : Step) :
    W.lawN {ζ | ζ 0 = st} = W.nuMass st := by
  have := lawN_inter_step W (n := 0) (A := Set.univ) (fun _ _ _ => Iff.rfl) MeasurableSet.univ st
  simpa using this

theorem indep_zero_shift (W : Weights) :
    Indep (MeasurableSpace.comap (fun ζ : ℕ → Step => ζ 0) inferInstance)
      (MeasurableSpace.comap (shiftN (α := Step) 1) inferInstance) W.lawN := by
  rw [Indep_iff]
  rintro _ _ ⟨S, hS, rfl⟩ ⟨B, hB, rfl⟩
  have hA : DepsBelow 1 ((fun ζ : ℕ → Step => ζ 0) ⁻¹' S) := fun a b hab => by
    simp only [Set.mem_preimage, hab 0 (by omega)]
  have h1 := lawN_inter_shift W hA hB
  have h2 := (measurePreserving_shiftN W.nu 1).measure_preimage hB.nullMeasurableSet
  rw [h1]
  congr 1
  exact h2.symm

theorem setIntegral_zero_eq (W : Weights) (X : XDPKind) (t : ℝ) (st : Step) :
    ∫ ζ in {ζ : ℕ → Step | ζ 0 = st}, Hf X t st (shiftN 1 ζ) ∂W.lawN =
      ((W.nuMass st).toReal : ℂ) * ∫ ζ', Hf X t st ζ' ∂W.lawN := by
  have hm : MeasurableSpace.comap (fun ζ : ℕ → Step => ζ 0) inferInstance ≤
      (inferInstance : MeasurableSpace (ℕ → Step)) := (measurable_pi_apply 0).comap_le
  have hA : MeasurableSet[MeasurableSpace.comap (fun ζ : ℕ → Step => ζ 0) inferInstance]
      {ζ : ℕ → Step | ζ 0 = st} := ⟨{st}, measurableSet_singleton st, rfl⟩
  have := Indep.setIntegral_eq_smul (P := W.lawN) (X := shiftN (α := Step) 1) (f := Hf X t st) hm
    (indep_zero_shift W) (measurable_shiftN 1).aemeasurable hA (measurable_Hf X t st).aestronglyMeasurable
  rw [this]
  have e : ∫ ζ, Hf X t st (shiftN 1 ζ) ∂W.lawN = ∫ ζ', Hf X t st ζ' ∂W.lawN := by
    have h := integral_map (μ := W.lawN) (measurable_shiftN (α := Step) 1).aemeasurable
      (f := Hf X t st) (measurable_Hf X t st).aestronglyMeasurable
    have hmap : W.lawN.map (shiftN (α := Step) 1) = W.lawN :=
      (measurePreserving_shiftN W.nu 1).map_eq
    rw [hmap] at h
    exact h.symm
  rw [e, measureReal_def, lawN_zero_eq, Complex.real_smul]


theorem measurable_Hf_step (X : XDPKind) (t : ℝ) :
    Measurable (fun ζ : ℕ → Step => Hf X t (ζ 0) (shiftN 1 ζ)) :=
  (measurable_Hf_uncurry X t).comp ((measurable_pi_apply 0).prodMk (measurable_shiftN 1))

theorem hasSum_firstStep (W : Weights) (X : XDPKind) (t : ℝ) :
    HasSum (fun st : Step => ((W.nuMass st).toReal : ℂ) * ∫ ζ', Hf X t st ζ' ∂W.lawN)
      (∫ ζ, Hf X t (ζ 0) (shiftN 1 ζ) ∂W.lawN) := by
  have hmeas := measurable_Hf_step X t
  have hint : Integrable (fun ζ : ℕ → Step => Hf X t (ζ 0) (shiftN 1 ζ)) W.lawN :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ζ => norm_Hf_le X t _ _)
  have hs := hasSum_integral_iUnion (μ := W.lawN) (f := fun ζ : ℕ → Step => Hf X t (ζ 0) (shiftN 1 ζ))
    (s := fun st : Step => {ζ : ℕ → Step | ζ 0 = st})
    (fun st => (measurableSet_singleton st).preimage (measurable_pi_apply 0))
    (fun a b hab => Set.disjoint_left.2 fun ζ h1 h2 => hab (h1.symm.trans h2)) hint.integrableOn
  have hu : (⋃ st : Step, {ζ : ℕ → Step | ζ 0 = st}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ζ => ⟨ζ 0, rfl⟩
  rw [hu, Measure.restrict_univ] at hs
  have heq : ∀ st : Step, ∫ ζ in {ζ : ℕ → Step | ζ 0 = st}, Hf X t (ζ 0) (shiftN 1 ζ) ∂W.lawN =
      ((W.nuMass st).toReal : ℂ) * ∫ ζ', Hf X t st ζ' ∂W.lawN := fun st => by
    rw [← setIntegral_zero_eq W X t st]
    refine setIntegral_congr_fun ((measurableSet_singleton st).preimage (measurable_pi_apply 0))
      (fun ζ hζ => ?_)
    simp only [Set.mem_ofPred_eq] at hζ
    simp only [hζ]
  convert hs using 1
  funext st
  exact (heq st).symm


/-! ### The values `∫ Hf st` -/

theorem integral_Hf_face_pos (W : Weights) (X : XDPKind) (t : ℝ) {x : ℕ} (hx : 1 ≤ x) (y : ℕ) :
    ∫ ζ', Hf X t (Step.face x y) ζ' ∂W.lawN = 1 := by
  have : ∀ ζ' : ℕ → Step, Hf X t (Step.face x y) ζ' = 1 := fun ζ' => by
    simp only [Hf]; rw [if_neg (by omega)]
  simp [this]

theorem integral_Hf_face_zero (W : Weights) (X : XDPKind) (t : ℝ) (y : ℕ) :
    ∫ ζ', Hf X t (Step.face 0 y) ζ' ∂W.lawN = PPc W X t ^ (y + 1) * QQc W X t := by
  have hF : Measurable fun ζ' : ℕ → Step =>
      eI t (busLim X ζ' ((y + 1 : ℕ) : ℤ) - busLimY X ζ' 1) :=
    (measurable_eI t).comp ((measurable_busLim X _).sub (measurable_busLimY X 1))
  have e : ∀ ζ' : ℕ → Step, Hf X t (Step.face 0 y) ζ' =
      eI t (busLim X ζ' ((y + 1 : ℕ) : ℤ) - busLimY X ζ' 1) := fun ζ' => by simp [Hf]
  simp only [e]
  rw [integral_lawN W hF]
  have := cfZ_X_negY W X (y + 1) 1 t
  rw [pow_one] at this
  rw [← this, cfZ_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Xcan, Ycan, sub_eq_add_neg]

theorem integral_Hf_east (W : Weights) (X : XDPKind) (t : ℝ) :
    ∫ ζ', Hf X t Step.east ζ' ∂W.lawN =
      (1 - ∑' q : ℕ × ℕ, ((W.lawN.real (Epair q) : ℝ) : ℂ)) +
        ∑' q : ℕ × ℕ, ((W.lawN.real (Epair q) : ℝ) : ℂ) *
          (QQc W X t ^ (q.1 + 1) * PPc W X t ^ (q.2 + 1) * QQc W X t) := by
  classical
  have hint : Integrable (Hf X t Step.east) W.lawN :=
    Integrable.of_bound (measurable_Hf X t _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ζ => norm_Hf_le X t _ _)
  rw [← integral_add_compl measurableSet_Ecal hint]
  have hdisj : Pairwise (Function.onFun Disjoint Epair) := Epair_disjoint
  have h1 : ∫ ζ in Ecal, Hf X t Step.east ζ ∂W.lawN =
      ∑' q : ℕ × ℕ, ∫ ζ in Epair q, eI t (Tfun X ζ) ∂W.lawN := by
    have e : ∫ ζ in Ecal, Hf X t Step.east ζ ∂W.lawN = ∫ ζ in Ecal, eI t (Tfun X ζ) ∂W.lawN :=
      setIntegral_congr_fun measurableSet_Ecal (fun ζ hζ => by simp [Hf, hζ])
    rw [e]
    have hI : Integrable (fun ζ => eI t (Tfun X ζ)) W.lawN :=
      Integrable.of_bound ((measurable_eI t).comp (measurable_Tfun X)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ζ => (norm_eI t _).le)
    exact (hasSum_integral_iUnion (μ := W.lawN) (f := fun ζ => eI t (Tfun X ζ)) (s := Epair)
      measurableSet_Epair hdisj hI.integrableOn).tsum_eq.symm
  have hR : HasSum (fun q : ℕ × ℕ => W.lawN.real (Epair q)) (W.lawN.real Ecal) := by
    have := hasSum_integral_iUnion (μ := W.lawN) (f := fun _ : ℕ → Step => (1 : ℝ)) (s := Epair)
      measurableSet_Epair hdisj (integrable_const (1 : ℝ)).integrableOn
    simpa [Ecal] using this
  have h2 : ∫ ζ in Ecalᶜ, Hf X t Step.east ζ ∂W.lawN = 1 - ((W.lawN.real Ecal : ℝ) : ℂ) := by
    have e : ∫ ζ in Ecalᶜ, Hf X t Step.east ζ ∂W.lawN = ∫ ζ in Ecalᶜ, (1 : ℂ) ∂W.lawN :=
      setIntegral_congr_fun measurableSet_Ecal.compl
        (fun ζ hζ => by
          have h : ζ ∉ Ecal := hζ
          simp [Hf, h])
    rw [e, setIntegral_const, measureReal_compl measurableSet_Ecal]
    simp [Complex.real_smul]
  rw [h1, h2, ← hR.tsum_eq, Complex.ofReal_tsum]
  have h3 : ∀ q : ℕ × ℕ, ∫ ζ in Epair q, eI t (Tfun X ζ) ∂W.lawN =
      ((W.lawN.real (Epair q) : ℝ) : ℂ) *
        (QQc W X t ^ (q.1 + 1) * PPc W X t ^ (q.2 + 1) * QQc W X t) := fun q => by
    rw [Epair, integral_Epair W X t (q.1 + 1) q.2 (by omega), measureReal_def,
      lawN_EsetN W 1 (q.1 + 1) q.2 le_rfl (by omega)]
  rw [tsum_congr h3]
  ring


/-! ### Assembling the first-step identity -/

theorem norm_cfZ_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℤ) (t : ℝ) : ‖cfZ μ f t‖ ≤ 1 := by
  rw [cfZ_eq]
  calc ‖∫ ω, eI t (f ω) ∂μ‖ ≤ ∫ ω, ‖eI t (f ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ = 1 := by simp [norm_eI]

theorem norm_PPc_le (W : Weights) (X : XDPKind) (t : ℝ) : ‖PPc W X t‖ ≤ 1 :=
  norm_cfZ_le _ _ _

theorem norm_QQc_le (W : Weights) (X : XDPKind) (t : ℝ) : ‖QQc W X t‖ ≤ 1 :=
  norm_cfZ_le _ _ _

/-- `Unit ⊕ ℕ × ℕ ≃ Step`. -/
def stepEq : Unit ⊕ (ℕ × ℕ) ≃ Step where
  toFun o := o.elim (fun _ => Step.east) (fun p => Step.face p.1 p.2)
  invFun s := match s with
    | Step.east => Sum.inl ()
    | Step.face x y => Sum.inr (x, y)
  left_inv := by rintro (_ | ⟨a, b⟩) <;> rfl
  right_inv := by rintro (_ | ⟨a, b⟩) <;> rfl

theorem tsum_step_split {g : Step → ℂ} (hg : Summable g) :
    ∑' s, g s = g Step.east + ∑' p : ℕ × ℕ, g (Step.face p.1 p.2) := by
  have hs : Summable (g ∘ stepEq) := stepEq.summable_iff.2 hg
  rw [← stepEq.tsum_eq]
  have := Summable.tsum_sum (f := g ∘ stepEq) (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)
  simp only [Function.comp] at this
  rw [this]
  simp [stepEq]

/-- `ℕ ⊕ ℕ × ℕ ≃ ℕ × ℕ`: first coordinate zero, or successor. -/
def natSplit : ℕ ⊕ (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun o := o.elim (fun y => (0, y)) (fun q => (q.1 + 1, q.2))
  invFun p := match p with
    | (0, y) => Sum.inl y
    | (x + 1, y) => Sum.inr (x, y)
  left_inv := by rintro (_ | ⟨a, b⟩) <;> rfl
  right_inv := by rintro ⟨_ | a, b⟩ <;> rfl

theorem tsum_nat_split {g : ℕ × ℕ → ℂ} (hg : Summable g) :
    ∑' p, g p = ∑' y : ℕ, g (0, y) + ∑' q : ℕ × ℕ, g (q.1 + 1, q.2) := by
  have hs : Summable (g ∘ natSplit) := natSplit.summable_iff.2 hg
  rw [← natSplit.tsum_eq]
  have := Summable.tsum_sum (f := g ∘ natSplit) (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)
  simp only [Function.comp] at this
  rw [this]
  simp [natSplit]

theorem summable_nuMass_real (W : Weights) : Summable (fun s : Step => (W.nuMass s).toReal) := by
  have h := lintegral_nu_tsum W (fun _ => (1 : ℝ≥0∞))
  have h1 : IsProbabilityMeasure W.nu := inferInstance
  simp only [lintegral_const, one_mul, measure_univ, mul_one] at h
  exact ENNReal.summable_toReal (by rw [← h]; exact ENNReal.one_ne_top)

theorem nuMass_east_real_mul (W : Weights) (q : ℕ × ℕ) :
    (W.nuMass Step.east).toReal * W.lawN.real (Epair q) =
      (W.nuMass (Step.face (q.1 + 1) q.2)).toReal := by
  rw [measureReal_def, Epair, lawN_EsetN W 1 (q.1 + 1) q.2 le_rfl (by omega), ENNReal.toReal_div]
  have h0 : (W.nuMass Step.east).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨by rw [nuMass_east]; exact (c_pos W).ne', by
      rw [nuMass_east]; exact c_ne_top W⟩
  field_simp


theorem integral_firstStep (W : Weights) (X : XDPKind) (t : ℝ) :
    ∫ ζ, Hf X t (ζ 0) (shiftN 1 ζ) ∂W.lawN = PPc W X t * QQc W X t := by
  rw [integral_lawN W (measurable_Hf_step X t), ← cfZ_S, cfZ_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_expS_eq_Hf W X t] with ξ h
  rw [← h]
  simp only [Xcan, Ycan]

theorem summable_faceTerms (W : Weights) (X : XDPKind) (t : ℝ) :
    Summable (fun p : ℕ × ℕ => ((W.nuMass (Step.face p.1 p.2)).toReal : ℂ) *
      (PPc W X t ^ (p.2 + 1) * QQc W X t ^ (p.1 + 1))) := by
  set P := PPc W X t
  set Q := QQc W X t
  refine Summable.of_norm_bounded
    ((summable_nuMass_real W).comp_injective (i := fun p : ℕ × ℕ => Step.face p.1 p.2)
      (fun a b h => by simpa [Prod.ext_iff] using h)) (fun p => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 := pow_le_one₀ (norm_nonneg P) (norm_PPc_le W X t) (n := p.2 + 1)
  have h2 := pow_le_one₀ (norm_nonneg Q) (norm_QQc_le W X t) (n := p.1 + 1)
  have h3 : ‖P‖ ^ (p.2 + 1) * ‖Q‖ ^ (p.1 + 1) ≤ 1 := by nlinarith [pow_nonneg (norm_nonneg P) (p.2+1), pow_nonneg (norm_nonneg Q) (p.1+1)]
  simpa using mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (W.nuMass (Step.face p.1 p.2)).toReal) h3

/-- The first-step identity, undivided: `P Q = ν_e + ∑_{x,y} ν(face x y) P^{y+1} Q^{x+1}`. -/
theorem firstStep_identity (W : Weights) (X : XDPKind) (t : ℝ) :
    PPc W X t * QQc W X t = ((W.nuMass Step.east).toReal : ℂ) +
      ∑' p : ℕ × ℕ, ((W.nuMass (Step.face p.1 p.2)).toReal : ℂ) *
        (PPc W X t ^ (p.2 + 1) * QQc W X t ^ (p.1 + 1)) := by
  classical
  set P := PPc W X t with hP
  set Q := QQc W X t with hQ
  have hg := hasSum_firstStep W X t
  rw [integral_firstStep] at hg
  have hsplit := tsum_step_split hg.summable
  rw [hg.tsum_eq] at hsplit
  set g : Step → ℂ := fun st => ((W.nuMass st).toReal : ℂ) * ∫ ζ', Hf X t st ζ' ∂W.lawN with hgdef
  have hface0 : ∀ y : ℕ, g (Step.face 0 y) =
      ((W.nuMass (Step.face 0 y)).toReal : ℂ) * (P ^ (y + 1) * Q ^ (0 + 1)) := fun y => by
    simp only [hgdef, integral_Hf_face_zero, zero_add, pow_one]
    rfl
  have hfaceS : ∀ q : ℕ × ℕ, g (Step.face (q.1 + 1) q.2) =
      ((W.nuMass (Step.face (q.1 + 1) q.2)).toReal : ℂ) := fun q => by
    simp only [hgdef, integral_Hf_face_pos W X t (Nat.succ_pos q.1), mul_one]
  have hgF : Summable (fun p : ℕ × ℕ => g (Step.face p.1 p.2)) :=
    hg.summable.comp_injective (i := fun p : ℕ × ℕ => Step.face p.1 p.2)
      (fun a b h => by simpa [Prod.ext_iff] using h)
  have hFsplit := tsum_nat_split hgF
  simp only [hface0, hfaceS] at hFsplit
  -- the east term
  have hE : g Step.east = ((W.nuMass Step.east).toReal : ℂ) -
      ∑' q : ℕ × ℕ, ((W.nuMass (Step.face (q.1 + 1) q.2)).toReal : ℂ) +
      ∑' q : ℕ × ℕ, ((W.nuMass (Step.face (q.1 + 1) q.2)).toReal : ℂ) *
        (P ^ (q.2 + 1) * Q ^ (q.1 + 1 + 1)) := by
    simp only [hgdef, integral_Hf_east]
    have h1 : ((W.nuMass Step.east).toReal : ℂ) * ∑' q : ℕ × ℕ, ((W.lawN.real (Epair q) : ℝ) : ℂ) =
        ∑' q : ℕ × ℕ, ((W.nuMass (Step.face (q.1 + 1) q.2)).toReal : ℂ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [← nuMass_east_real_mul W q]; push_cast; rfl
    have h2 : ((W.nuMass Step.east).toReal : ℂ) * ∑' q : ℕ × ℕ, ((W.lawN.real (Epair q) : ℝ) : ℂ) *
          (Q ^ (q.1 + 1) * P ^ (q.2 + 1) * Q) =
        ∑' q : ℕ × ℕ, ((W.nuMass (Step.face (q.1 + 1) q.2)).toReal : ℂ) *
          (P ^ (q.2 + 1) * Q ^ (q.1 + 1 + 1)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [← nuMass_east_real_mul W q]; push_cast; ring
    rw [mul_add, mul_sub, h2, ← h1, mul_one]
  have hT := summable_faceTerms W X t
  have hTs := tsum_nat_split hT
  have hsplit' : P * Q = g Step.east + ∑' p : ℕ × ℕ, g (Step.face p.1 p.2) := hsplit
  simp only [zero_add, pow_one] at hTs hFsplit
  rw [hsplit', hE, hFsplit, hTs]
  ring

end

end BipolarUniversality.FuncEq
