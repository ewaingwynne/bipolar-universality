module

public import Mathlib
public import BipolarUniversality.Internal.Section7.BusemannSup

/-!
# Lower tail of the Busemann increment and the existence of a large increment (packet S7-D, G2)

For a measurable version `X` of the LDP Busemann function (binders as in the frozen `thm_1_9_va`), with
`α = d_L / 2`:

* `incrementTail_lower` (T2 of the design): there is `c₁ > 0` with
  `P(X(0) - X(-1) > x) ≥ c₁ x^{-α}` for all real `x ≥ 1`.  From the sealed `thm_1_9_va` (1.15) for large `x`
  and monotonicity in `x` for the finitely many small values.
* `prob_exists_big_increment` ((7.6)-(7.7) of [BG25]): the increments `X(-k+1) - X(-k)`, `k ≥ 1`, are i.i.d.
  with the law of `X(0) - X(-1)` (sealed Prop 1.7 (i), (ii)), so if `P(X(0) - X(-1) > a) ≥ p` then
  `P(∀ k ∈ [1, m], X(-k+1) - X(-k) ≤ a) ≤ exp(-m p)`.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics BipolarUniversality.Thm16
open scoped Topology

theorem incrementTail_lower (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 1 ≤ x →
      c₁ * x ^ (-(dL (gammaOf W) / 2)) ≤ W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := by
  obtain ⟨cL, hcL, -, h115, -⟩ := thm_1_9_va W X hX hB
  obtain ⟨hα0, -⟩ := alpha_L_mem W
  set α := dL (gammaOf W) / 2 with hα
  set c' : ℝ := cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal)) with hc'
  have hc'pos : 0 < c' := by
    have h1 := BipolarBusemann.Internal.Walk.sigmaL_pos W
    have h2 := BipolarBusemann.Internal.Walk.sigmaR_pos W
    have h3 := nu_east_pos W
    positivity
  have hev := h115.def (half_pos hc'pos)
  obtain ⟨x₀', hx₀'⟩ := eventually_atTop.1 hev
  set x₀ : ℝ := max x₀' 1 with hx₀
  have hx₀1 : 1 ≤ x₀ := le_max_right _ _
  have hprob : ∀ x : ℝ, W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} ≤ 1 := fun x =>
    measureReal_le_one
  have hmono : ∀ x y : ℝ, x ≤ y → W.lawZ.real {ξ | y < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} ≤
      W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := fun x y hxy =>
    measureReal_mono (fun ξ hξ => lt_of_le_of_lt hxy hξ) (measure_ne_top _ _)
  have hbig : ∀ x : ℝ, x₀ ≤ x → c' / 2 * x ^ (-α) ≤
      W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := by
    intro x hx
    have h := hx₀' x (le_trans (le_max_left _ _) hx)
    have hxpos : 0 < x := lt_of_lt_of_le one_pos (le_trans hx₀1 hx)
    have hpow : 0 < x ^ (-α) := Real.rpow_pos_of_pos hxpos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow] at h
    have := (abs_le.1 h).1
    nlinarith
  refine ⟨c' / 2 * x₀ ^ (-α), by positivity, fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
  have hpowle : x ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hx0le : x₀ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx₀1 (by linarith)
  by_cases hxx : x₀ ≤ x
  · refine le_trans ?_ (hbig x hxx)
    have : 0 ≤ x ^ (-α) := (Real.rpow_pos_of_pos hxpos _).le
    nlinarith [mul_nonneg (half_pos hc'pos).le this]
  · push Not at hxx
    refine le_trans ?_ (hbig x₀ le_rfl |>.trans (hmono x x₀ hxx.le))
    have : 0 ≤ x₀ ^ (-α) := (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hx₀1) _).le
    nlinarith [mul_nonneg (mul_nonneg (half_pos hc'pos).le this) (sub_nonneg.2 hpowle)]

theorem prob_exists_big_increment (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) {p : ℝ}
    (a : ℝ) (m : ℕ)
    (hpa : p ≤ W.lawZ.real {ξ | a < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)}) :
    W.lawZ.real {ξ | ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ((X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ)) : ℤ) : ℝ) ≤ a} ≤ Real.exp (-(m : ℝ) * p) := by
  have hind : iIndepFun (fun k => xi' X k) W.lawZ := by
    have h := prop_1_7_i W XDPKind.ldp X hX hB
    exact h.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_of_countable _)
  obtain ⟨-, hiL⟩ := prop_1_7_ii W XDPKind.ldp X hX hB
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hidL : ∀ k : ℤ, k ≤ 0 → IdentDistrib (xi' X k) (xi' X 0) W.lawZ W.lawZ := fun k hk =>
    (hiL k hk).comp hcast
  set g : ℕ → (ℤ → Step) → ℝ := fun k => xi' X (1 - (k : ℤ)) with hg
  have hgind : iIndepFun g W.lawZ :=
    hind.precomp (g := fun k : ℕ => 1 - (k : ℤ)) (fun x y hxy => by simpa using hxy)
  have hgm : ∀ k, Measurable (g k) := fun k => measurable_xi' hX _
  have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hgind) (Finset.Icc 1 m)
    (sets := fun _ => Set.Iic a) (fun _ _ => measurableSet_Iic)
  set T : Set (ℤ → Step) := ⋂ k ∈ Finset.Icc 1 m, g k ⁻¹' Set.Iic a with hT
  have hTm : MeasurableSet T := by
    refine Finset.measurableSet_biInter _ fun k _ => (hgm k) measurableSet_Iic
  have hset : {ξ | ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ((X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ)) : ℤ) : ℝ) ≤ a} = T := by
    ext ξ
    simp only [Set.mem_ofPred_eq, hT, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Iic, Finset.mem_Icc, hg, xi', and_imp]
    have e1 : ∀ k : ℕ, (1 - (k : ℤ) - 1) = -(k : ℤ) := fun k => by ring
    have e2 : ∀ k : ℕ, -(k : ℤ) + 1 = 1 - k := fun k => by ring
    simp only [e1, e2]
  rw [hset]
  have h1 : W.lawZ T = ∏ k ∈ Finset.Icc 1 m, W.lawZ (g k ⁻¹' Set.Iic a) := hprod
  have hfac : ∀ k ∈ Finset.Icc 1 m, W.lawZ.real (g k ⁻¹' Set.Iic a) ≤ 1 - p := by
    intro k hk
    have hk1 : (1 - (k : ℤ)) ≤ 0 := by
      have := (Finset.mem_Icc.1 hk).1
      omega
    have hid := hidL (1 - (k : ℤ)) hk1
    have e0 : W.lawZ.real (g k ⁻¹' Set.Ioi a) = W.lawZ.real (xi' X 0 ⁻¹' Set.Ioi a) := by
      have := hid.measure_mem_eq (measurableSet_Ioi (a := a))
      simp only [measureReal_def, hg] at this ⊢
      rw [this]
    have e1 : g k ⁻¹' Set.Iic a = (g k ⁻¹' Set.Ioi a)ᶜ := by
      ext ξ; simp
    rw [e1, probReal_compl_eq_one_sub ((hgm k) measurableSet_Ioi), e0]
    have : xi' X 0 ⁻¹' Set.Ioi a = {ξ | a < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := by
      ext ξ; simp [xi']
    rw [this]
    linarith
  have hreal : W.lawZ.real T = ∏ k ∈ Finset.Icc 1 m, W.lawZ.real (g k ⁻¹' Set.Iic a) := by
    simp only [measureReal_def, h1]
    rw [ENNReal.toReal_prod]
  rw [hreal]
  calc ∏ k ∈ Finset.Icc 1 m, W.lawZ.real (g k ⁻¹' Set.Iic a)
      ≤ ∏ k ∈ Finset.Icc 1 m, (1 - p) :=
        Finset.prod_le_prod₀ (fun k _ => measureReal_nonneg) hfac
    _ = (1 - p) ^ m := by simp
    _ ≤ Real.exp (-p) ^ m := by
        have h0 : 0 ≤ 1 - p := by
          have : p ≤ 1 := hpa.trans measureReal_le_one
          linarith
        exact pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-p)]) m
    _ = Real.exp (-(m : ℝ) * p) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end BipolarUniversality.Section7
