module

public import Mathlib
public import BipolarUniversality.Frozen.Anchors.prop_1_5
public import BipolarUniversality.Internal.Section7.LongPath
public import BipolarUniversality.Internal.Section7.CellLdpLowerTail
public import BipolarUniversality.Internal.Section7.StepWalkTails
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarBusemann.Internal.Section4.Thm16East
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc

/-!
# The lower bound of Corollary 1.12 (packet S7-D, [BG25, Lemma 7.2])

`cellLdpLower`: for each `δ ∈ (0,1)` there is `C > 1` such that for all `n ≥ 1`,
`P(∃ x y ∈ M_{0,n}, ⌈C⁻¹ n^{1/d_L}⌉ ≤ LDP(x, y)) ≥ 1 - δ/2`; this is the left conjunct of the event of the
frozen `cor_1_12`, with failure probability `δ/2`.

Route: `long_path_det` (deterministic, `M_{0,τ_{-k}}` contains a path of length `X(-k+1) - X(-k)`); the
increments `X(-k+1) - X(-k)` are i.i.d. with lower tail `≥ c₁ x^{-d_L/2}` (`CellLdpLowerTail`), so with
`m = ⌊θ √n⌋` of them one is at least `C⁻¹ n^{1/d_L}` with probability `≥ 1 - δ/4`; the ladder time
`τ_{-m} ≤ n` with probability `≥ 1 - δ/4` (`lawN_ladderTime_tail`).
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

/-! ### Ladder times along the positive half of the two-sided walk -/

theorem lawZ_ladder_tail (W : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ n →
      W.lawZ.real {ξ | (n : ℕ∞) < ladderTime m (phiL (shiftSeq ξ 0))} ≤ C * m / √n := by
  obtain ⟨C, hC, hb⟩ := lawN_ladderTime_tail W
  refine ⟨C, hC, fun m n hn => ?_⟩
  have hS : MeasurableSet {ζ : ℕ → Step | (n : ℕ∞) < ladderTime m (phiL ζ)} :=
    measurable_phiL (measurableSet_lt_of_stopping (isCoordStoppingTime_ladderTime m) n)
  have := real_preimage_eq (measurable_shiftSeq 0) (zl_map_shift0 W) hS
  exact (le_of_eq this).trans (hb m n hn)

/-! ### From a large increment to a long path in the cell -/

theorem exists_pair_of_increment {ξ : ℤ → Step} (X : (ℤ → Step) → ℤ → ℤ)
    (hO : OscZ ξ)
    (hBξ : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hadm : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    {m n : ℕ} (hmn : Tk (shiftSeq ξ 0) m ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {a : ℝ}
    (h : a < ((X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ)) : ℤ) : ℝ)) :
    ∃ x y : StageVtx (stage ξ 0 n),
      (((⌈a⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  obtain ⟨u, hu, hU⟩ := hBξ
  have hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hlk : k - 1 < k := by omega
  obtain ⟨a', b', hab⟩ := long_path_det (ζ := shiftSeq ξ 0) hL hR u hu'
    (fun j => X ξ j.1) hU _ (hadm u hu') hlk
  have hTk : Tk (shiftSeq ξ 0) k ≤ n :=
    le_trans ((Tk_strictMono hL).monotone hkm) hmn
  refine ⟨(stageEmb (shiftSeq ξ 0) hTk).obj a', (stageEmb (shiftSeq ξ 0) hTk).obj b', ?_⟩
  refine le_trans ?_ (stageEmb_ldp_le (shiftSeq ξ 0) hTk a' b')
  refine le_trans ?_ hab
  have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  simp only [hk']
  have e : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by ring
  rw [e]
  have h1 : a ≤ ((((max (X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ))) 0).toNat : ℕ) : ℤ) : ℝ) := by
    refine le_trans h.le ?_
    exact_mod_cast le_trans (le_max_left _ _) (Int.self_le_toNat _)
  have h2 : ⌈a⌉₊ ≤ (max (X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ))) 0).toNat := by
    refine Nat.ceil_le.2 ?_
    exact_mod_cast h1
  exact_mod_cast h2

/-! ### The root edge -/

theorem exists_root_edge_pair (ζ : ℕ → Step) (n : ℕ) :
    ∃ x y : StageVtx (stageN ζ n),
      (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  have hnv : 2 ≤ (stageN ζ n).nv := (KState.good_stageN ζ n).inv.nv2
  obtain ⟨x, hx⟩ : ∃ x : StageVtx (stageN ζ n), x.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : StageVtx (stageN ζ n), y.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hE : 0 < (stageN ζ n).E.length := by
    have h0 : 0 < (stageN ζ 0).E.length := by simp [stageN, KState.init]
    exact lt_of_lt_of_le h0 (KState.stageN_E_mono ζ (Nat.zero_le n))
  refine ⟨x, y, ?_⟩
  have arr : x ⟶ y := ⟨0, hE, root_present ζ n, by rw [root_tail_eq_zero, hx], by rw [root_head_eq_one, hy]⟩
  exact le_ldp_of_length (Quiver.Path.nil.cons arr) (by simp)

/-! ### Measure-theoretic bookkeeping -/

theorem one_sub_measureReal_le_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Set Ω) : 1 - μ.real Z ≤ μ.real Zᶜ := by
  have h1 : μ.real Set.univ ≤ μ.real (Z ∪ Zᶜ) := by simp
  have h2 := measureReal_union_le (μ := μ) Z Zᶜ
  simp only [probReal_univ] at h1
  linarith

theorem tk_le_of_ladderTime_le {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {m n : ℕ}
    (h : ladderTime m (phiL ζ) ≤ (n : ℕ∞)) : Tk ζ m ≤ n := by
  have h1 := ladderT_eq hL m
  have h2 := (ladderT_iff_ladderTime ζ m (Tk ζ m)).1 h1
  rw [h2] at h
  exact_mod_cast h

/-! ### The lower bound -/

/-- **Lower bound of Corollary 1.12** ([BG25, Lemma 7.2]): with probability at least `1 - δ/2`, the cell
`M_{0,n}` contains a pair of vertices at LDP distance at least `⌈C⁻¹ n^{1/d_L}⌉`. -/
theorem cellLdpLower (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ / 2 ≤ W.lawZ.real {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.dist XDPKind.ldp x y} := by
  obtain ⟨X, hXm, hXB⟩ := (prop_1_5 W XDPKind.ldp).2
  obtain ⟨c₁, hc₁, htail⟩ := incrementTail_lower W X hXm hXB
  obtain ⟨CL, hCL, hladder⟩ := lawZ_ladder_tail W
  obtain ⟨hα0, hα1⟩ := alpha_L_mem W
  set d : ℝ := dL (gammaOf W) with hd
  set α : ℝ := d / 2 with hα
  have hd0 : 0 < d := by linarith
  set θ : ℝ := δ / (4 * CL) with hθ
  have hθ0 : 0 < θ := by positivity
  have hlog : 0 < Real.log (4 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  set K : ℝ := 2 * Real.log (4 / δ) / (θ * c₁) with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := max (K ^ (1 / α)) (max ((4 / θ ^ 2) ^ (1 / d)) 2) with hC
  have hC2 : 2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 < C := by linarith
  have hCα : K ≤ C ^ α := by
    have h1 : K ^ (1 / α) ≤ C := le_max_left _ _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) h1 hα0.le
    rwa [← Real.rpow_mul hK0.le, one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one] at h2
  have hCd : 4 / θ ^ 2 ≤ C ^ d := by
    have h1 : (4 / θ ^ 2) ^ (1 / d) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hd0.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hd0.ne', Real.rpow_one] at h2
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
        ∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.dist XDPKind.ldp x y} := by
      intro ξ
      obtain ⟨x, y, hxy⟩ := exists_root_edge_pair (shiftSeq ξ 0) n
      refine ⟨x, y, le_trans ?_ hxy⟩
      exact_mod_cast hceil
    have : {ξ : ℤ → Step | ∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.dist XDPKind.ldp x y} = Set.univ := Set.eq_univ_of_forall hall
    rw [this, probReal_univ]
    linarith
  · push Not at hsmall
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hsmall
    set s : ℝ := √(n : ℝ) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hn0
    have hss : s ^ 2 = n := Real.sq_sqrt hn0.le
    have hθs : 2 < θ * s := by
      have h1 : 4 / θ ^ 2 < n := lt_of_le_of_lt hCd hsmall
      have h2 : 4 < θ ^ 2 * n := by rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
      have h3 : 0 < θ * s := mul_pos hθ0 hs0
      nlinarith
    set m : ℕ := ⌊θ * s⌋₊ with hm
    have hm1 : (m : ℝ) ≤ θ * s := Nat.floor_le (by positivity)
    have hm2 : θ * s - 1 < m := by
      have := Nat.lt_floor_add_one (θ * s)
      linarith
    have hm3 : θ * s / 2 ≤ m := by linarith
    -- the ladder time
    have hLc : W.lawZ.real {ξ | (n : ℕ∞) < ladderTime m (phiL (shiftSeq ξ 0))} ≤ δ / 4 := by
      refine (hladder m n hn).trans ?_
      rw [div_le_iff₀ hs0]
      calc CL * m ≤ CL * (θ * s) := by gcongr
        _ = δ / 4 * s := by rw [hθ]; field_simp
    -- the large increment
    set a : ℝ := C⁻¹ * (n : ℝ) ^ (1 / d) with ha
    have hroot : C < (n : ℝ) ^ (1 / d) := by
      have := Real.rpow_lt_rpow (by positivity) hsmall (show 0 < 1 / d by positivity)
      rwa [← Real.rpow_mul hC0.le, mul_one_div_cancel hd0.ne', Real.rpow_one] at this
    have ha1 : 1 ≤ a := by
      rw [ha]
      refine (le_inv_mul_iff₀ hC0).2 ?_
      linarith
    have hapow : a ^ (-α) = C ^ α * s⁻¹ := by
      rw [ha, Real.mul_rpow (inv_nonneg.2 hC0.le) (Real.rpow_nonneg hn0.le _),
        Real.inv_rpow hC0.le, Real.rpow_neg hC0.le, inv_inv, ← Real.rpow_mul hn0.le, hs,
        Real.sqrt_eq_rpow]
      congr 1
      rw [← Real.rpow_neg hn0.le]
      congr 1
      rw [hα]
      field_simp
    set p : ℝ := c₁ * a ^ (-α) with hp
    have hpa : p ≤ W.lawZ.real {ξ | a < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} := htail a ha1
    have hBd := prob_exists_big_increment W X hXm hXB a m hpa
    have hmp : Real.log (4 / δ) ≤ m * p := by
      have h1 : m * p = m * (c₁ * (C ^ α * s⁻¹)) := by rw [hp, hapow]
      rw [h1]
      have h2 : θ * s / 2 * (c₁ * (C ^ α * s⁻¹)) = θ * c₁ * C ^ α / 2 := by field_simp
      have h3 : θ * s / 2 * (c₁ * (C ^ α * s⁻¹)) ≤ m * (c₁ * (C ^ α * s⁻¹)) := by
        gcongr
      have h4 : θ * c₁ * K / 2 ≤ θ * c₁ * C ^ α / 2 := by gcongr
      have h5 : θ * c₁ * K / 2 = Real.log (4 / δ) := by rw [hK]; field_simp
      linarith
    have hexp : Real.exp (-(m : ℝ) * p) ≤ δ / 4 := by
      have : -(m : ℝ) * p ≤ -Real.log (4 / δ) := by linarith
      refine (Real.exp_le_exp.2 this).trans ?_
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      rw [inv_div]
    have hTb := hBd.trans hexp
    -- assemble
    set Lset : Set (ℤ → Step) := {ξ | ladderTime m (phiL (shiftSeq ξ 0)) ≤ (n : ℕ∞)} with hLset
    set Tset : Set (ℤ → Step) := {ξ | ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ((X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ)) : ℤ) : ℝ) ≤ a} with hTset
    have hcompl : Lsetᶜ = {ξ | (n : ℕ∞) < ladderTime m (phiL (shiftSeq ξ 0))} := by
      ext ξ; simp [hLset, not_le]
    have hsub : (Lsetᶜ ∪ Tset)ᶜ ≤ᵐ[W.lawZ] {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.dist XDPKind.ldp x y} := by
      filter_upwards [ae_oscZ W, hXB, ae_east_admissible W] with ξ hO hBξ hadm hξ
      simp only [Set.mem_compl_iff, Set.mem_union, not_or, hTset, hLset, Set.mem_ofPred_eq,
        not_forall, not_le] at hξ
      obtain ⟨hξL, k, hk1, hkm, hk⟩ := hξ
      have hTk : Tk (shiftSeq ξ 0) m ≤ n := tk_le_of_ladderTime_le (hL_of_oscZ hO) (not_lt.1 hξL)
      exact exists_pair_of_increment X hO hBξ hadm hTk hk1 hkm hk
    have h1 := one_sub_measureReal_le_compl W.lawZ (Lsetᶜ ∪ Tset)
    have h2 := measureReal_union_le (μ := W.lawZ) Lsetᶜ Tset
    have h3 : W.lawZ.real (Lsetᶜ ∪ Tset)ᶜ ≤ W.lawZ.real {ξ : ℤ → Step |
        ∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.dist XDPKind.ldp x y} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    have hLc' : W.lawZ.real Lsetᶜ ≤ δ / 4 := by rw [hcompl]; exact hLc
    linarith

end BipolarUniversality.Section7
