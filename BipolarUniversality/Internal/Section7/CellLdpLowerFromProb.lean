module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpLowerFrom

/-!
# The future event of the restart argument for Lemma 7.6

`LongFromEv n L0 N0`: the sequence `ω` has a ladder index `l ≤ L0`, with ladder time `T_l ≤ n`, and a vertex `y`
of the cell `M_{0,n}` with `LDP(x_{-l}, y) ≥ N0`, where `x_{-l} = endId ω (T_l) false`.

`cellLdpLowerFrom` is the lower half of Corollary 1.12 in this sharper form ([BG25, Lemma 7.2] with the
start vertex kept): `P(LongFromEv n ⌊θ √n⌋ ⌈C⁻¹ n^{1/d_L}⌉) ≥ 1 - δ/2` for all `n > C^{d_L}`, with `θ` depending only
on `W` and `δ`.  Its proof is that of `cellLdpLower`, with `exists_pair_from_increment` in place of
`exists_pair_of_increment`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter BipolarUniversality.Thm16
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
open BipolarUniversality.Walk7 BipolarUniversality.Sec7Base
open BipolarBusemann.Internal.LocalLimit.Exhaust Quiver

/-- The future event: a ladder index `l ≤ L0` with `T_l ≤ n` and a path of length `≥ N0` in `M_{0,n}` from
`x_{-l}`. -/
def LongFromEv (n L0 N0 : ℕ) : Set (ℕ → Step) :=
  {ω | ∃ l : ℕ, l ≤ L0 ∧ ladderTime l (phiL ω) ≤ (n : ℕ∞) ∧
    ∃ x y : StageVtx (stageN ω n), x.1 = endId ω (Tk ω l) false ∧
      ((N0 : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y}

/-- **Lower half of Corollary 1.12 with the start vertex** ([BG25, Lemma 7.2]). -/
theorem cellLdpLowerFrom (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, C ^ dL (gammaOf W) < (n : ℝ) →
      1 - δ / 2 ≤ W.lawZ.real ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹'
        LongFromEv n ⌊θ * √(n : ℝ)⌋₊ ⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊) := by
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
  refine ⟨θ, hθ0, C, by linarith, fun n hsmall => ?_⟩
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hsmall
    exact_mod_cast this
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
  have hsub : (Lsetᶜ ∪ Tset)ᶜ ≤ᵐ[W.lawZ] ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹'
      LongFromEv n ⌊θ * s⌋₊ ⌈C⁻¹ * (n : ℝ) ^ (1 / d)⌉₊) := by
    filter_upwards [ae_oscZ W, hXB, ae_east_admissible W] with ξ hO hBξ hadm hξ
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, hTset, hLset, Set.mem_ofPred_eq,
      not_forall, not_le] at hξ
    obtain ⟨hξL, k, hk1, hkm, hk⟩ := hξ
    have hTk : Tk (shiftSeq ξ 0) m ≤ n := tk_le_of_ladderTime_le (hL_of_oscZ hO) (not_lt.1 hξL)
    obtain ⟨x, y, hx, hxy⟩ := exists_pair_from_increment X hO hBξ hadm hTk hk1 hkm hk
    exact ⟨k - 1, by omega, le_trans (ladderTime_mono (phiL (shiftSeq ξ 0)) (show k - 1 ≤ m by omega))
      (not_lt.1 hξL), x, y, hx, hxy⟩
  have h1 := one_sub_measureReal_le_compl W.lawZ (Lsetᶜ ∪ Tset)
  have h2 := measureReal_union_le (μ := W.lawZ) Lsetᶜ Tset
  have h3 : W.lawZ.real (Lsetᶜ ∪ Tset)ᶜ ≤ W.lawZ.real ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹'
      LongFromEv n ⌊θ * s⌋₊ ⌈C⁻¹ * (n : ℝ) ^ (1 / d)⌉₊) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hLc' : W.lawZ.real Lsetᶜ ≤ δ / 4 := by rw [hcompl]; exact hLc
  linarith

end BipolarUniversality.Section7

end
