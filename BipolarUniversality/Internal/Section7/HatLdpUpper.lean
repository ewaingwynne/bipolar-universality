module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatTransfer
public import BipolarUniversality.Frozen.Anchors.cor_1_12
public import BipolarUniversality.Internal.Thm16.Tails

/-!
# Section 7: Lemma 7.5, the LDP upper bound for the hat cell

`paper.txt:L4905-4915` ([BG25, Lemma 7.10]).  `lemma_7_5`: for `μ` with `IsQuadrantLaw W 0 μ`,
`∀ ε ∃ A > 1 ∀ r ≥ 1`, with `μ`-probability at least `1 - ε` there is `k` with `τ̂_r^R = k + 1` such that every
longest directed path of `M̂^(r) = stageN ζ k` has at most `⌊A r^{2/d_L}⌋` edges.

Route.  `μ` is the image of `W.lawZ` under `ξ ↦ Zhat (shiftSeq ξ 0)`.  On the event that `τ_r ≤ n₀ = ⌊A₀ r²⌋`
(`lawN_tauS_tight_upper`) and that every directed path of the plain cell `M_{0,n₀}` has at most
`⌊C n₀^{1/d_L}⌋` edges (the sealed `cor_1_12`), the hat cell is a sub-cell of the plain cell
(`hat_cell_ldp_det`: `τ_r = Ŝ_{τ̂_r^R}`, (7.37), and the dictionary `DictB`), and `C n₀^{1/d_L} ≤ A r^{2/d_L}` with
`A = C A₀^{1/d_L}`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open BipolarBusemann BipolarUniversality BipolarBusemann.Internal.Section4
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218
  BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Exhaust

/-- **Lemma 7.5 (LDP upper bound for the hat cell), (7.13).** -/
theorem lemma_7_5 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.ldp.dist x y ≤
            (((⌊A * (r : ℝ) ^ (2 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  obtain ⟨hd0, -⟩ := BipolarUniversality.Thm16.alpha_L_mem W
  set d : ℝ := dL (gammaOf W) with hd
  have hd0' : 0 < d := by linarith
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C, hC1, hC⟩ := cor_1_12 W δ hδ0 hδ1
  obtain ⟨A₀, hA₀, hA₀t⟩ := lawN_tauS_tight_upper W (ε := ε / 2) (by positivity)
  refine ⟨C * A₀ ^ (1 / d), ?_, fun r hr => ?_⟩
  · have : (1 : ℝ) ≤ A₀ ^ (1 / d) := Real.one_le_rpow hA₀ (by positivity)
    nlinarith
  set n₀ : ℕ := ⌊A₀ * (r : ℝ) ^ 2⌋₊ with hn₀
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn1 : 1 ≤ n₀ := by
    rw [hn₀]; apply Nat.le_floor
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr'
    push_cast; nlinarith
  set B : ℝ := C * (n₀ : ℝ) ^ (1 / d) with hB
  set E1 : Set (ℤ → Step) := {ξ | ∀ x y : StageVtx (stage ξ 0 n₀), XDPKind.ldp.dist x y ≤
    (((⌊B⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} with hE1
  have hE1m : MeasurableSet E1 := measurableSet_stage_event
    (fun s => ∀ x y : StageVtx s, XDPKind.ldp.dist x y ≤ (((⌊B⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) n₀
  have hE1p : 1 - ε / 2 ≤ W.lawZ.real E1 := by
    refine le_trans ?_ ((hC n₀ hn1).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)))
    · have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    · intro ξ hξ; exact hξ.2
  set E2 : Set (ℤ → Step) := {ξ | tauS r (shiftSeq ξ 0) ≤ (n₀ : ℕ∞)} with hE2
  have hE2m : MeasurableSet E2 := by
    have : E2 = {ξ : ℤ → Step | (n₀ : ℕ∞) < tauS r (shiftSeq ξ 0)}ᶜ := by
      ext ξ; simp [hE2, not_lt]
    rw [this]; exact (measurableSet_lawZ_tauS_gt r n₀).compl
  have hE2p : 1 - ε / 2 ≤ W.lawZ.real E2 := by
    have h1 : W.lawZ.real E2ᶜ ≤ ε / 2 := by
      have : E2ᶜ = {ξ : ℤ → Step | (n₀ : ℕ∞) < tauS r (shiftSeq ξ 0)} := by
        ext ξ; simp [hE2, not_le]
      rw [this, lawZ_tauS_gt_le]; exact hA₀t r hr
    rw [probReal_compl_eq_one_sub hE2m] at h1
    linarith
  have hG := real_inter_ge W.lawZ hE1m hE2m (C := {ξ | ZlGoodSeq (shiftSeq ξ 0)}) (lawZ_ae_goodSeq W)
    hE1p hE2p
  have hsub : E1 ∩ E2 ∩ {ξ | ZlGoodSeq (shiftSeq ξ 0)} ⊆ (fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹'
      {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.ldp.dist x y ≤
            (((⌊C * A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d)⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    rintro ξ ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨hL, hR⟩ := h3
    have hη : eta (shiftSeq ξ 0) r ≤ n₀ := by
      refine eta_le_of_hatTauR_le hR hr ?_
      rw [hatTauR_eq_tauS r hr]; exact h2
    obtain ⟨k, hk, hbd⟩ := hat_cell_ldp_det hL hR hr hη
      (B := (((⌊B⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) h1
    refine ⟨k, hk, fun x y _ _ => (hbd x y).trans ?_⟩
    have hle : ⌊B⌋₊ ≤ ⌊C * A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d)⌋₊ := by
      apply Nat.floor_le_floor
      have hn : (n₀ : ℝ) ≤ A₀ * (r : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have h4 : (n₀ : ℝ) ^ (1 / d) ≤ (A₀ * (r : ℝ) ^ 2) ^ (1 / d) :=
        Real.rpow_le_rpow (by positivity) hn (by positivity)
      have h5 : (A₀ * (r : ℝ) ^ 2) ^ (1 / d) = A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [hB, mul_assoc, ← h5]
      exact mul_le_mul_of_nonneg_left h4 (by linarith)
    exact_mod_cast hle
  exact le_trans (by linarith) (hat_lawZ_le W μ hμ _ _ hsub)

end BipolarUniversality.Section7

end
