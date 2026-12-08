module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpLowerDet
public import BipolarUniversality.Internal.Section7.SdpRegular

/-!
# The SDP lower bound of Corollary 1.13, bullet 3 (packet S7-F, [BG25, Lemmas 7.5, 7.6])

`cellSdpLower`: for each `δ > 0` there is `C > 1` such that for all `n ≥ 1`, with probability at least
`1 - δ/3` there are `x = x_0` (tail of the root edge) and a lower-right boundary head `y` of the cell `M_{0,n}`
with `⌈C⁻¹ n^{1/d_S}⌉ ≤ SDP(x, y)`; this is the third conjunct of the event of the frozen `cor_1_13`,
with failure probability `δ/3`.

Route: the deterministic inequality `SDP_{M_{0,n}}(x_0, x_r) ≥ -X(r)` (`exists_sdp_pair_of_busemann`, valid
when `η_{r-1} ≤ n`), the regularity of `0` for the SDP Busemann function (`sdpRegular`, S7-C2:
`P(∃ r ≤ m, X(r) ≤ -a m^{2/d_S}) ≥ 1 - ε`), and the right boundary time `τ_m = η_m ≤ n` for
`m = ⌊θ √n⌋` with probability `≥ 1 - δ/6` (`lawN_tauS_tail`).  Small `n` use the root edge.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter BipolarUniversality.Thm16
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
open BipolarUniversality.Walk7 BipolarUniversality.Sec7Base
open BipolarBusemann.Internal.LocalLimit.Exhaust Quiver

/-! ### Right boundary times -/

theorem eta_mono {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {j k : ℕ} (h : j ≤ k) :
    eta ζ j ≤ eta ζ k := by
  by_contra hc
  push Not at hc
  obtain ⟨-, h2⟩ := eta_spec hR j
  obtain ⟨h3, -⟩ := eta_spec hR k
  have h4 := h2 (eta ζ k) hc
  have h5 : (j : ℤ) ≤ k := by exact_mod_cast h
  omega

theorem eta_le_of_tauS_le {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {m n : ℕ}
    (h : tauS m ζ ≤ (n : ℕ∞)) : eta ζ m ≤ n := by
  have hne : tauS m ζ ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  have hk' : tauS m ζ = (k : ℕ∞) := hk.symm
  have h1 : k ≤ n := by rw [hk'] at h; exact_mod_cast h
  obtain ⟨-, h2, -⟩ := (hitEq_eq_coe_iff m _ k).1 hk'
  rw [walkSum_phiR'] at h2
  have hek : eta ζ m ≤ k := by
    by_contra hc
    push Not at hc
    obtain ⟨-, h3⟩ := eta_spec hR m
    have := h3 k hc
    have h4 : Rw2 ζ k = -(m : ℤ) := by
      have : (ZwalkN ζ k).2 = -(m : ℤ) := by omega
      exact this
    omega
  omega

theorem lawZ_tauS_shift_tail (W : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n →
      W.lawZ.real {ξ | (n : ℕ∞) < tauS r (shiftSeq ξ 0)} ≤ C * r / √n := by
  obtain ⟨C, hC, hb⟩ := lawN_tauS_tail W
  refine ⟨C, hC, fun r hr n hn => ?_⟩
  have hS : MeasurableSet {ζ : ℕ → Step | (n : ℕ∞) < tauS r ζ} := by
    have : {ζ : ℕ → Step | (n : ℕ∞) < tauS r ζ} = phiR ⁻¹' {ω | (n : ℕ∞) < hitEq r ω} := rfl
    rw [this]; exact measurable_phiR (measurableSet_lt_of_stopping (isCoordStoppingTime_hitEq r) n)
  have := real_preimage_eq (measurable_shiftSeq 0) (zl_map_shift0 W) hS
  exact (le_of_eq this).trans (hb r hr n hn)

/-! ### The root edge -/

theorem exists_root_sdp_pair (ζ : ℕ → Step) (n : ℕ) :
    ∃ x y : StageVtx (stageN ζ n), x.1 = ((stageN ζ n).edge 0).tail ∧
      IsLRHeadVtx (stageN ζ n) y.1 ∧
      (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.sdp x y := by
  have hg := KState.good_stageN ζ n
  have hnv : 2 ≤ (stageN ζ n).nv := hg.inv.nv2
  have hLR0 : 0 ∈ (stageN ζ n).LR := by
    have hpre := lemma_2_7_mono_LR ζ (Nat.zero_le n)
    have h0 : (stageN ζ 0).LR = [0] := by simp [stageN, KState.init]
    rw [h0] at hpre
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest]; simp
  let x : StageVtx (stageN ζ n) := ⟨0, by omega⟩
  let y : StageVtx (stageN ζ n) := ⟨1, by omega⟩
  have hx : x.1 = ((stageN ζ n).edge 0).tail := by
    show 0 = _
    rw [root_tail_eq_zero]
  have hy : IsLRHeadVtx (stageN ζ n) y.1 := ⟨0, hLR0, root_head_eq_one ζ n⟩
  refine ⟨x, y, hx, hy, ?_⟩
  obtain ⟨hreach, k, hk⟩ := lr_head_reachable_root ζ n x y hx hy
  obtain ⟨P, hP⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hkk : (((DirectedDistances.sdp x y : ℕ∞)) : WithBot ℕ∞) = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := hk
  have hkk' := WithBot.coe_inj.1 hkk
  have hPk : P.length = k := by exact_mod_cast hP.trans hkk'
  have hk1 : 1 ≤ k := by
    by_contra hc
    have h0 : P.length = 0 := by omega
    have := Quiver.Path.eq_of_length_zero P h0
    have h01 : (0 : ℕ) = 1 := congrArg Subtype.val this
    omega
  rw [hk]
  exact_mod_cast hk1

/-! ### Measure-theoretic bookkeeping -/

theorem one_sub_measureReal_le_compl' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Set Ω) : 1 - μ.real Z ≤ μ.real Zᶜ := by
  have h1 : μ.real Set.univ ≤ μ.real (Z ∪ Zᶜ) := by simp
  have h2 := measureReal_union_le (μ := μ) Z Zᶜ
  simp only [probReal_univ] at h1
  linarith

/-- The regularity event is measurable. -/
theorem measurableSet_regEvent (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X) (k : ℕ) (b : ℝ) :
    MeasurableSet {ξ : ℤ → Step | ∃ r : ℕ, r ≤ k ∧ ((X ξ r : ℤ) : ℝ) ≤ -b} := by
  have hXr : ∀ r : ℕ, Measurable (fun ξ : ℤ → Step => ((X ξ r : ℤ) : ℝ)) := fun r =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_iff.mp hX) (r : ℤ))
  have : {ξ : ℤ → Step | ∃ r : ℕ, r ≤ k ∧ ((X ξ r : ℤ) : ℝ) ≤ -b} =
      ⋃ r ∈ Finset.range (k + 1), {ξ | ((X ξ r : ℤ) : ℝ) ≤ -b} := by
    ext ξ
    simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun r _ => measurableSet_le (hXr r) measurable_const

/-! ### The lower bound -/

/-- **Lower bound of Corollary 1.13, bullet 3** ([BG25, Lemmas 7.5, 7.6]): with probability at least
`1 - δ/3`, some lower-right boundary head `y` of the cell `M_{0,n}` has `SDP(x_0, y) ≥ ⌈C⁻¹ n^{1/d_S}⌉`. -/
theorem cellSdpLower (W : Weights) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ / 3 ≤ W.lawZ.real {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} := by
  obtain ⟨X, hXm, hXB⟩ := (prop_1_5 W XDPKind.sdp).2
  obtain ⟨a, ha, k₀, hreg⟩ := sdpRegular W X hXm hXB (δ / 6) (by positivity)
  obtain ⟨CR, hCR, hlad⟩ := lawZ_tauS_shift_tail W
  obtain ⟨hα1, hα2⟩ := alpha_S_mem W
  set d : ℝ := dS (gammaOf W) with hd
  have hd0 : 0 < d := by linarith
  set θ : ℝ := δ / (6 * CR) with hθ
  have hθ0 : 0 < θ := by positivity
  set N₁ : ℝ := ((2 + 2 * (k₀ : ℝ)) / θ) ^ 2 with hN₁
  have hN₁0 : 0 ≤ N₁ := by positivity
  set C₂ : ℝ := (a * (θ / 2) ^ (2 / d))⁻¹ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C : ℝ := max 2 (max (N₁ ^ (1 / d)) C₂) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hCN : N₁ ≤ C ^ d := by
    have h1 : N₁ ^ (1 / d) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN₁0 _) h1 hd0.le
    rwa [← Real.rpow_mul hN₁0, one_div, inv_mul_cancel₀ hd0.ne', Real.rpow_one] at h2
  have hCC : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, by linarith, fun n hn => ?_⟩
  by_cases hsmall : (n : ℝ) ≤ C ^ d
  · -- trivial range: the root edge suffices
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hroot : (n : ℝ) ^ (1 / d) ≤ C := by
      have := Real.rpow_le_rpow hn0 hsmall (show 0 ≤ 1 / d by positivity)
      rwa [← Real.rpow_mul hC0.le, mul_one_div_cancel hd0.ne', Real.rpow_one] at this
    have hceil : ⌈C⁻¹ * (n : ℝ) ^ (1 / d)⌉₊ ≤ 1 := by
      refine Nat.ceil_le.2 ?_
      rw [Nat.cast_one, inv_mul_le_iff₀ hC0]
      linarith
    have hall : ∀ ξ : ℤ → Step, ξ ∈ {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} := by
      intro ξ
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_root_sdp_pair (shiftSeq ξ 0) n
      refine ⟨x, y, hx, hy, le_trans ?_ hxy⟩
      exact_mod_cast hceil
    have : {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} = Set.univ := Set.eq_univ_of_forall hall
    rw [this, probReal_univ]
    linarith
  · push Not at hsmall
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hsmall
    set s : ℝ := √(n : ℝ) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hn0
    have hss : s ^ 2 = n := Real.sq_sqrt hn0.le
    have hθs : 2 + 2 * (k₀ : ℝ) < θ * s := by
      have h1 : N₁ < n := lt_of_le_of_lt hCN hsmall
      have h2 : (2 + 2 * (k₀ : ℝ)) / θ < s := by
        rw [hs]
        exact (Real.lt_sqrt (by positivity)).2 h1
      rw [div_lt_iff₀ hθ0] at h2
      linarith [mul_comm θ s]
    have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
    set m : ℕ := ⌊θ * s⌋₊ with hm
    have hm1 : (m : ℝ) ≤ θ * s := Nat.floor_le (by positivity)
    have hm2 : θ * s - 1 < m := by
      have := Nat.lt_floor_add_one (θ * s)
      linarith
    have hm3 : θ * s / 2 ≤ m := by linarith
    have hmk : k₀ ≤ m := by
      have : (k₀ : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hm1' : 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1'
    -- the right boundary time
    have hLc : W.lawZ.real {ξ | (n : ℕ∞) < tauS m (shiftSeq ξ 0)} ≤ δ / 6 := by
      refine (hlad m hm1' n hn).trans ?_
      rw [div_le_iff₀ hs0]
      calc CR * m ≤ CR * (θ * s) := by gcongr
        _ = δ / 6 * s := by rw [hθ]; field_simp
    -- the regularity event
    set b : ℝ := a * (m : ℝ) ^ (2 / d) with hb
    have hb0 : 0 < b := by positivity
    set Rset : Set (ℤ → Step) := {ξ | ∃ r : ℕ, r ≤ m ∧ ((X ξ r : ℤ) : ℝ) ≤ -b} with hRset
    have hRm : MeasurableSet Rset := measurableSet_regEvent X hXm m b
    have hRreal : 1 - δ / 6 ≤ W.lawZ.real Rset := hreg m hmk
    have hRc : W.lawZ.real Rsetᶜ ≤ δ / 6 := by
      rw [measureReal_compl hRm]
      simp only [probReal_univ]
      linarith
    -- exponent comparison
    set a' : ℝ := C⁻¹ * (n : ℝ) ^ (1 / d) with ha'
    have ha'b : a' ≤ b := by
      have h1 : (θ / 2 * s) ^ (2 / d) ≤ (m : ℝ) ^ (2 / d) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have h2 : (θ / 2 * s) ^ (2 / d) = (θ / 2) ^ (2 / d) * (n : ℝ) ^ (1 / d) := by
        rw [Real.mul_rpow (by positivity) hs0.le, hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
        congr 2
        field_simp
      have h3 : C⁻¹ ≤ a * (θ / 2) ^ (2 / d) := by
        have : C₂⁻¹ = a * (θ / 2) ^ (2 / d) := by rw [hC₂, inv_inv]
        rw [← this]
        exact inv_anti₀ hC₂0 hCC
      calc a' = C⁻¹ * (n : ℝ) ^ (1 / d) := rfl
        _ ≤ (a * (θ / 2) ^ (2 / d)) * (n : ℝ) ^ (1 / d) := by gcongr
        _ = a * ((θ / 2) ^ (2 / d) * (n : ℝ) ^ (1 / d)) := by ring
        _ = a * (θ / 2 * s) ^ (2 / d) := by rw [h2]
        _ ≤ a * (m : ℝ) ^ (2 / d) := by gcongr
    set Lbad : Set (ℤ → Step) := {ξ | (n : ℕ∞) < tauS m (shiftSeq ξ 0)} with hLbad
    have hsub : (Rsetᶜ ∪ Lbad)ᶜ ≤ᵐ[W.lawZ] {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} := by
      filter_upwards [ae_oscZ W, hXB, ae_east_admissible W] with ξ hO hBξ hadm hξ
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, hRset, hLbad, Set.mem_ofPred_eq,
        not_not, not_lt] at hξ
      obtain ⟨hξR, hξL⟩ := hξ
      obtain ⟨r, hrm, hr⟩ := hξR
      have hR := hR_of_oscZ hO
      have hX0 : X ξ 0 = 0 := by
        obtain ⟨u, _, h0, _⟩ := hBξ
        exact h0
      have hr1 : 1 ≤ r := by
        by_contra hc
        have : r = 0 := by omega
        subst this
        simp only [Nat.cast_zero] at hr
        rw [hX0] at hr
        simp only [Int.cast_zero] at hr
        linarith
      have hη : eta (shiftSeq ξ 0) (r - 1) ≤ n :=
        le_trans (eta_mono hR (show r - 1 ≤ m by omega)) (eta_le_of_tauS_le hR hξL)
      exact exists_sdp_pair_of_busemann X hO hBξ hadm hr1 hη (a := a') (by linarith)
    have h1 := one_sub_measureReal_le_compl' W.lawZ (Rsetᶜ ∪ Lbad)
    have h2 := measureReal_union_le (μ := W.lawZ) Rsetᶜ Lbad
    have h3 : W.lawZ.real (Rsetᶜ ∪ Lbad)ᶜ ≤ W.lawZ.real {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    linarith

end BipolarUniversality.Section7
