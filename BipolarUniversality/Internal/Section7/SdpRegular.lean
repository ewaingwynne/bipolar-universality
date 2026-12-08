module

public import Mathlib
public import BipolarUniversality.Infrastructure.Walk7.FluctRegular
public import BipolarUniversality.Internal.Section7.BusemannSup

/-!
# Packet S7-C2: regularity of `0` for the SDP Busemann function (T5 / G7 of the §7 design)

For a measurable version `X` of the SDP Busemann function (binders as in the frozen `thm_1_9_vb`) and
`d = dS (gammaOf W)`:

* `sdpStay_small`:  `∀ ε > 0, ∃ a > 0, ∃ k₀, ∀ k ≥ k₀,
  P(∀ r ≤ k, -a k^{2/d} ≤ X(r)) ≤ ε`   (the form `P(min_{r ≤ k} X(r) ≥ -a k^{2/d_S}) ≤ ε` of T5);
* `sdpRegular`:  `∀ ε > 0, ∃ a > 0, ∃ k₀, ∀ k ≥ k₀,
  1 - ε ≤ P(∃ r ≤ k, X(r) ≤ -a k^{2/d})`   (the form needed by `cor_1_13` bullet 3, BG25 Lemma 7.6).

Route (the discrete route of the design, but not through hitting times or stable limits): the
increments `X(r+1) - X(r)`, `r ≥ 0`, are i.i.d., `≥ -1`, centred (`thm_1_9_vb_centered`), with
`P(> x) ≥ (c_S/2) x^{-d/2}` for large `x` (`thm_1_9_vb`, (1.18)); the exponential-martingale
persistence estimate `Infrastructure/Walk7/FluctRegular` (`stay_prob_small`) applies.
The exponent is `α = d_S / 2 ∈ (1, 2)`, `1/α = 2/d_S`.
-/

public section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open BipolarUniversality.WalkFluct BipolarUniversality.Thm16
open scoped Topology

/-- **S7-C2 (T5, G7), persistence form.** SDP: for every `ε > 0` there are `a > 0` and `k₀` with
`P(∀ r ≤ k, -a k^{2/d_S} ≤ X(r)) ≤ ε` for all `k ≥ k₀`. -/
theorem sdpStay_small (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      W.lawZ.real {ξ | ∀ r : ℕ, r ≤ k →
        -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)} ≤ ε := by
  intro ε hε
  obtain ⟨cS, hcS, h118, -, -⟩ := thm_1_9_vb W X hX hB
  obtain ⟨-, hc2, -, hc4⟩ := thm_1_9_vb_centered W X hX hB
  obtain ⟨hα1, hα2⟩ := alpha_S_mem W
  set α : ℝ := dS (gammaOf W) / 2 with hα
  have hα0 : 0 < α := by linarith
  -- the i.i.d. increments `ζ i = max (X(i+1) - X(i)) (-1)`
  set ζ : ℕ → (ℤ → Step) → ℝ := fun i ξ => max (xi' X ((i : ℤ) + 1) ξ) (-1) with hζ
  have hmax : Measurable (fun x : ℝ => max x (-1)) := measurable_id.max measurable_const
  have hmeas : ∀ i, Measurable (ζ i) := fun i => hmax.comp (measurable_xi' hX _)
  have hindXi : iIndepFun (fun k => xi' X k) W.lawZ := by
    have h := prop_1_7_i W XDPKind.sdp X hX hB
    exact h.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_of_countable _)
  have hind : iIndepFun ζ W.lawZ := by
    have hinj : Function.Injective (fun i : ℕ => (i : ℤ) + 1) := fun a b h => by simpa using h
    exact (hindXi.precomp hinj).comp (fun _ x => max x (-1)) (fun _ => hmax)
  obtain ⟨hiR, -⟩ := prop_1_7_ii W XDPKind.sdp X hX hB
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hid : ∀ i, IdentDistrib (ζ i) (ζ 0) W.lawZ W.lawZ := by
    intro i
    have h1 : IdentDistrib (xi' X ((i : ℤ) + 1)) (xi' X 1) W.lawZ W.lawZ :=
      (hiR ((i : ℤ) + 1) (by omega)).comp hcast
    have := h1.comp hmax
    simpa [ζ, Function.comp_def] using this
  have hge : ∀ i ω, -1 ≤ ζ i ω := fun i ω => le_max_right _ _
  have hsign : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k → (-1 : ℝ) ≤ xi' X k ξ := by
    filter_upwards [prop_1_7_iii W XDPKind.sdp X hX hB] with ξ hξ k hk
    have := (hξ k hk).2 rfl
    simp only [xi']
    exact_mod_cast this
  have hζ0 : ζ 0 =ᵐ[W.lawZ] fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by
    filter_upwards [hsign] with ξ hξ
    have := hξ 1 le_rfl
    simp only [hζ, xi'] at this ⊢
    simpa using max_eq_left this
  have hint : Integrable (ζ 0) W.lawZ := hc2.congr hζ0.symm
  have hmean : ∫ ξ, ζ 0 ξ ∂W.lawZ = 0 := by
    rw [integral_congr_ae hζ0]
    exact hc4
  -- the tail lower bound
  obtain ⟨x0, hx0pos, htail⟩ : ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (cS / 2) * x ^ (-α) ≤ W.lawZ.real {ξ | x < ζ 0 ξ} := by
    have h := h118.def (half_pos hcS)
    obtain ⟨y, hy⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0 : ℝ)))
    refine ⟨max y 1, by positivity, fun x hx => ?_⟩
    obtain ⟨hyx, hxpos⟩ := hy x (le_trans (le_max_left _ _) hx)
    have hxp : 0 < x ^ (-α) := Real.rpow_pos_of_pos hxpos _
    have hset : {ξ | x < ζ 0 ξ} =ᵐ[W.lawZ] {ξ | x < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} := by
      filter_upwards [hζ0] with ξ hξ
      simp only [eq_iff_iff, Set.mem_ofPred_eq]
      rw [hξ]
    rw [measureReal_congr hset]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxp] at hyx
    have := (abs_le.mp hyx).1
    linarith
  obtain ⟨a, ha, n₀, hn₀⟩ := stay_prob_small (P := W.lawZ) (ζ := ζ) hmeas hind hid hge hint hmean
    hα0 (half_pos hcS) hx0pos htail hε
  refine ⟨a, ha, n₀, fun k hk => ?_⟩
  have hwalk : ∀ᵐ ξ ∂W.lawZ, ∀ r : ℕ, psum ζ r ξ = ((X ξ r : ℤ) : ℝ) := by
    filter_upwards [hsign, hB] with ξ hs hξ
    have hX0 : X ξ 0 = 0 := by
      obtain ⟨u, _, h0, _⟩ := hξ
      exact h0
    intro r
    induction r with
    | zero => simp [psum_zero, hX0]
    | succ r ih =>
      rw [psum_succ, ih]
      have h1 := hs ((r : ℤ) + 1) (by omega)
      have h2 : max (xi' X ((r : ℤ) + 1) ξ) (-1) = xi' X ((r : ℤ) + 1) ξ := max_eq_left h1
      show _ + max (xi' X ((r : ℤ) + 1) ξ) (-1) = _
      rw [h2]
      simp [xi']
  have hrpow : (1 : ℝ) / α = 2 / dS (gammaOf W) := by rw [hα]; field_simp
  have key := hn₀ k hk
  rw [hrpow] at key
  rw [← measureReal_congr (show {ω | ∀ r ≤ k, -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ psum ζ r ω} =ᵐ[W.lawZ]
      {ξ | ∀ r : ℕ, r ≤ k → -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)} from by
        filter_upwards [hwalk] with ξ hξ
        simp only [eq_iff_iff, Set.mem_ofPred_eq, hξ])]
  exact key

/-- **S7-C2 (T5, G7), form used by `cor_1_13` bullet 3.** SDP: for every `ε > 0` there are `a > 0` and `k₀` with
`P(∃ r ≤ k, X(r) ≤ -a k^{2/d_S}) ≥ 1 - ε` for all `k ≥ k₀`. -/
theorem sdpRegular (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      1 - ε ≤ W.lawZ.real {ξ | ∃ r : ℕ, r ≤ k ∧
        ((X ξ r : ℤ) : ℝ) ≤ -(a * (k : ℝ) ^ (2 / dS (gammaOf W)))} := by
  intro ε hε
  obtain ⟨a, ha, k₀, hk₀⟩ := sdpStay_small W X hX hB ε hε
  refine ⟨a, ha, k₀, fun k hk => ?_⟩
  have hstay := hk₀ k hk
  have hXr : ∀ r : ℕ, Measurable (fun ξ : ℤ → Step => ((X ξ r : ℤ) : ℝ)) := fun r =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_iff.mp hX) (r : ℤ))
  have hS : MeasurableSet {ξ : ℤ → Step | ∀ r : ℕ, r ≤ k →
      -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)} := by
    have : {ξ : ℤ → Step | ∀ r : ℕ, r ≤ k →
        -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)} =
        ⋂ r ∈ Finset.range (k + 1), {ξ | -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)} := by
      ext ξ
      simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun r _ => measurableSet_le measurable_const (hXr r)
  have hsub : {ξ : ℤ → Step | ∀ r : ℕ, r ≤ k →
      -(a * (k : ℝ) ^ (2 / dS (gammaOf W))) ≤ ((X ξ r : ℤ) : ℝ)}ᶜ ⊆
      {ξ | ∃ r : ℕ, r ≤ k ∧ ((X ξ r : ℤ) : ℝ) ≤ -(a * (k : ℝ) ^ (2 / dS (gammaOf W)))} := by
    intro ξ hξ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hξ
    obtain ⟨r, hr, hlt⟩ := hξ
    exact ⟨r, hr, hlt.le⟩
  have h1 := measureReal_mono (μ := W.lawZ) hsub
  rw [measureReal_compl hS] at h1
  simp only [probReal_univ] at h1
  linarith

end BipolarUniversality.Section7
