module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatTransfer
public import BipolarUniversality.Internal.Section7.HatSdpUpperStep1Det
public import BipolarUniversality.Internal.Section7.HatSdpUpperStep1Cor
public import BipolarUniversality.Internal.Thm16.Tails

/-!
# Section 7: Lemma 7.8, Step 1 (packet S7-L8a)

`paper.txt:L4946-4960` ([BG25, Lemma 7.13, Step 1]).  `hat_sdp_step1`: for `μ` with `IsQuadrantLaw W 0 μ` and every
`ε > 0` there is `A > 1` such that for every `r ≥ 1`, with `μ`-probability at least `1 - ε` there is `k` with
`τ̂_r^R = k + 1` and a vertex of the upper-left boundary of `M̂(r) = stageN ζ k` with index `b ≥ zHatIdx`, i.e. in `J_r`
(between `ẑ(r)` and `x_r`), at SDP distance at most `⌊A r^{2/d_S}⌋` from the source `x̂_0` in `M̂(r)`.

Route.  `μ` is the image of `W.lawZ` under `ξ ↦ Zhat (shiftSeq ξ 0)` (`hat_lawZ_le`).  On the event that
`τ_r ≤ n₀ = ⌊A₀ r²⌋` (`lawN_tauS_tight_upper`) and the plain root has an SDP witness in `M_{0,n₀}` that is the tail of a
future arrow (`cellSdpUpper1_tail`, the proof of Corollary 1.13 with the exit vertex remembered), the deterministic
core `hat_step1_det` produces the vertex in `J_r`; `C n₀^{1/d_S} ≤ A r^{2/d_S}` with `A = C A₀^{1/d_S}`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open BipolarBusemann BipolarUniversality BipolarBusemann.Internal.Section4
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218
  BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Exhaust

/-- **Lemma 7.8, Step 1.** -/
theorem hat_sdp_step1 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ b : ℕ, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧
          ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
            XDPKind.sdp.dist x y ≤
              (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  obtain ⟨hα0, hα1⟩ := BipolarUniversality.Thm16.alpha_S_mem W
  set d : ℝ := dS (gammaOf W) with hd
  have hd0' : 0 < d := by linarith
  obtain ⟨C, hC1, hC⟩ := cellSdpUpper1_tail W ε hε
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
  obtain ⟨G, hGm, hGp, hGae⟩ := hC n₀ hn1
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
  have hGp' : 1 - ε / 2 ≤ W.lawZ.real G := by linarith
  set Cset : Set (ℤ → Step) := {ξ | ZlGoodSeq (shiftSeq ξ 0) ∧ CmpCtx ξ 0 ∧
    QbGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) ∧ (ξ ∈ G →
      ∀ x : StageVtx (stage ξ 0 n₀), IsLowerBdyVtx (stage ξ 0 n₀) x.1 →
        HasOutEdge (stage ξ 0 n₀) x.1 →
        ∃ y : StageVtx (stage ξ 0 n₀), IsUpperBdyVtx (stage ξ 0 n₀) y.1 ∧
          SdpFutureTail (shiftSeq ξ 0) n₀ y.1 ∧
          XDPKind.sdp.dist x y ≤
            (((⌊C * (n₀ : ℝ) ^ (1 / d)⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} with hCset
  have hCae : ∀ᵐ ξ ∂W.lawZ, ξ ∈ Cset := by
    filter_upwards [lawZ_ae_goodSeq W, cmpCtx_zero_ae W, ae_qbGood_hat W, hGae] with
      ξ h1 h2 h3 h4
    exact ⟨h1, h2, h3 _, h4⟩
  have hG := real_inter_ge W.lawZ hGm hE2m hCae hGp' hE2p
  have hsub : G ∩ E2 ∩ Cset ⊆ (fun ξ => Zhat (shiftSeq ξ 0)) ⁻¹'
      {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ b : ℕ, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧
          ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
            XDPKind.sdp.dist x y ≤
              (((⌊C * A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d)⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    rintro ξ ⟨⟨hξG, hξ2⟩, hgood, hcmp, hqb, hcor⟩
    obtain ⟨hL, hR⟩ := hgood
    have hη : eta (shiftSeq ξ 0) r ≤ n₀ := by
      refine eta_le_of_hatTauR_le hR hr ?_
      rw [hatTauR_eq_tauS r hr]; exact hξ2
    have hdet := hat_step1_det (B := ⌊C * (n₀ : ℝ) ^ (1 / d)⌋₊) hcmp hqb hr
      (by simpa only [Nat.cast_zero] using hη) (fun x hx1 hx2 => hcor hξG x hx1 hx2)
    simp only [Nat.cast_zero] at hdet
    obtain ⟨k, hk, b, hb1, hb2, hb3⟩ := hdet
    refine ⟨k, hk, b, hb1, hb2, fun x y hx hy => (hb3 x y hx hy).trans ?_⟩
    have hle : ⌊C * (n₀ : ℝ) ^ (1 / d)⌋₊ ≤ ⌊C * A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d)⌋₊ := by
      apply Nat.floor_le_floor
      have hn : (n₀ : ℝ) ≤ A₀ * (r : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have h4 : (n₀ : ℝ) ^ (1 / d) ≤ (A₀ * (r : ℝ) ^ 2) ^ (1 / d) :=
        Real.rpow_le_rpow (by positivity) hn (by positivity)
      have h5 : (A₀ * (r : ℝ) ^ 2) ^ (1 / d) = A₀ ^ (1 / d) * (r : ℝ) ^ (2 / d) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [mul_assoc, ← h5]
      exact mul_le_mul_of_nonneg_left h4 (by linarith)
    exact_mod_cast hle
  exact le_trans (by linarith) (hat_lawZ_le W μ hμ _ _ hsub)

end BipolarUniversality.Section7
