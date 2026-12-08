module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatLdpLowerQuad
public import BipolarUniversality.Internal.Section7.HatLdpLowerProb

/-!
# Section 7: Lemma 7.6, the LDP lower bound for the hat cell

`paper.txt:L4918-4935` ([BG25, Lemma 7.11] with the Radon–Nikodym modification).  `lemma_7_6`: for `μ` with
`IsQuadrantLaw W 0 μ`, `∀ ε ∃ A > 1 ∀ r ≥ 1`, with `μ`-probability at least `1 - ε` there is `k` with
`τ̂_r^R = k + 1` such that the hat cell `M̂^(r) = stageN ζ k` has a directed path from the root to the sink with
at least `⌈A⁻¹ r^{2/d_L}⌉` edges.

Route (see `HatLdpLowerProb.lean` for the probabilistic argument and `HatLdpLowerQuad.lean` for the
deterministic core).  For `r ≥ r₀`: with `j₀ = ⌊(a/2) r²⌋` and `N = ⌊r²/C⌋`, outside three events of
probability `≤ ε/4` each (`τ̂_r ≤ ⌊a r²⌋`; `L̂(j₀) ≤ c r`; `L̂(j₀) > c r` and the restarted walk `shiftN j₀ ζ` is
not in `LongFromEv N ⌊θ√N⌋ ⌈C_ℓ⁻¹ N^{1/d_L}⌉`) the deterministic core `hat_ldp_lower_quad` gives
`LDP(root, sink) ≥ ⌈C_ℓ⁻¹ N^{1/d_L}⌉ ≥ ⌈A⁻¹ r^{2/d_L}⌉`.  For `r < r₀` the constant `A ≥ r₀^{2/d_L}` makes the
bound `≤ 1`, and the root and the sink are distinct and joined (`hat_root_sink_ldp_pos`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Quiver BipolarBusemann BipolarUniversality BipolarBusemann.Internal.Section4
open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Exhaust
  BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.Cond BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk

/-- On a good quadrant walk: `L̂ ≥ 0`, `R̂` is unbounded below and `τ̂_r^R = k + 1` is finite. -/
theorem hat_good_data {ζ : ℕ → Step} (hg : QbGood ζ) (r : ℕ) (hr : 1 ≤ r) :
    (∀ j, 0 ≤ (ZwalkN ζ j).1) ∧ (∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) ∧
      ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) := by
  refine ⟨hg.1, fun c => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_hit_of_good hg ((-c).toNat + 1) (by omega)
    refine ⟨n, ?_⟩
    change (ZwalkN ζ n).2 ≤ c
    rw [hn]; push_cast; omega
  · obtain ⟨n, hn⟩ := exists_hit_of_good hg r hr
    have hle : hatTauR r ζ ≤ n :=
      iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | (ZwalkN ζ n).2 = -(r : ℤ)}) => (n : ℕ∞)) n hn
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
    have hj1 := hatTauR_pos r hr ζ hj.symm
    exact ⟨j - 1, by rw [← hj]; congr 1; omega⟩

/-- In the hat cell the root and the sink are distinct and joined: `LDP(root, sink) ≥ 1`. -/
theorem hat_root_sink_ldp_pos {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r k : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) (x y : StageVtx (stageN ζ k))
    (hx : x.1 = endId ζ 0 false) (hy : y.1 = endId ζ k true) :
    (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  have hg := KState.good_stageN ζ k
  have hxedge : HasOutEdge (stageN ζ k) x.1 ∨ HasInEdge (stageN ζ k) x.1 := by
    rw [hx]; exact hasEdge_endId ζ (Nat.zero_le k) false
  obtain ⟨p⟩ := hat_reach_sink hR hr hk x y hy hxedge
  have hlen := le_dist_ldp_of_path p
  refine le_trans ?_ hlen
  have h1 : 1 ≤ p.length := by
    by_contra hc
    have h0 : p.length = 0 := by omega
    have hxy : x = y := Quiver.Path.eq_of_length_zero p h0
    have hin : HasInEdge (stageN ζ k) y.1 := by
      rw [hy, endId_eq_edge_ends ζ (le_refl k) true]
      exact ⟨lamId ζ k, KState.lamId_lt ζ k, KState.lamId_present ζ k, by simp⟩
    rw [← hxy, hx, endId_zero_false] at hin
    exact not_hasInEdge_of_mem_ssV hg hg.inv.zero_ss hin
  exact_mod_cast h1

/-- Arithmetic of the scales of Lemma 7.6: `j₀ = ⌊t r²⌋` (`t = a/2`), `N = ⌊r²/C⌋`. -/
theorem hat_ldp_lower_arith {a c σ Cl d C : ℝ} (ha0 : 0 < a) (hc0 : 0 < c) (hCl0 : 0 < Cl)
    (hC0 : 0 < C) (hC1 : 2 / a ≤ C) (hC2 : σ ^ 2 / c ^ 2 ≤ C) {t : ℝ≥0} (htc : (t : ℝ) = a / 2)
    {r : ℕ} (hrbig : 2 * C * (Cl ^ d + 1) + 1 ≤ (r : ℝ)) :
    Cl ^ d < ((⌊(r : ℝ) ^ 2 / C⌋₊ : ℕ) : ℝ) ∧
      ((⌊(r : ℝ) ^ 2 / C⌋₊ : ℕ) : ℝ) * σ ^ 2 ≤ (c * r) ^ 2 ∧
      ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊ + ⌊(r : ℝ) ^ 2 / C⌋₊ ≤ ⌊a * (r : ℝ) ^ 2⌋₊ ∧
      (r : ℝ) ^ 2 / (2 * C) ≤ ((⌊(r : ℝ) ^ 2 / C⌋₊ : ℕ) : ℝ) := by
  have hClp : 0 < Cl ^ d := Real.rpow_pos_of_pos hCl0 d
  have hr1 : (1 : ℝ) ≤ r := by nlinarith [mul_pos hC0 hClp]
  have hrsq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hquot : Cl ^ d + 1 ≤ (r : ℝ) ^ 2 / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊(r : ℝ) ^ 2 / C⌋₊ := ⟨_, rfl⟩
  obtain ⟨j₀, hjdef⟩ : ∃ j₀ : ℕ, j₀ = ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊ := ⟨_, rfl⟩
  rw [← hNdef, ← hjdef]
  have hN_hi : (N : ℝ) ≤ (r : ℝ) ^ 2 / C := by
    rw [hNdef]; exact Nat.floor_le (by positivity)
  have hN_lo : (r : ℝ) ^ 2 / (2 * C) ≤ N := by
    have h1 : (r : ℝ) ^ 2 / C < N + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one _
    have h2 : (r : ℝ) ^ 2 / C = 2 * ((r : ℝ) ^ 2 / (2 * C)) := by field_simp
    linarith
  have hNC : (N : ℝ) * C ≤ (r : ℝ) ^ 2 := by rwa [le_div_iff₀ hC0] at hN_hi
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨by linarith, ?_, ?_, hN_lo⟩
  · have h2 : σ ^ 2 ≤ C * c ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hC2
    have h4 : (N : ℝ) * σ ^ 2 ≤ (N : ℝ) * (C * c ^ 2) := mul_le_mul_of_nonneg_left h2 hN0
    have h5 : (N : ℝ) * C * c ^ 2 ≤ (r : ℝ) ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_right hNC (sq_nonneg c)
    have e : (c * (r : ℝ)) ^ 2 = (r : ℝ) ^ 2 * c ^ 2 := by ring
    rw [e]
    linarith
  · apply Nat.le_floor
    have h1' : ((j₀ : ℕ) : ℝ≥0) ≤ ((r ^ 2 : ℕ) : ℝ≥0) * t := by
      rw [hjdef]; exact Nat.floor_le bot_le
    have h1 : ((j₀ : ℕ) : ℝ) ≤ ((((r ^ 2 : ℕ) : ℝ≥0) * t : ℝ≥0) : ℝ) := by exact_mod_cast h1'
    have e1 : ((((r ^ 2 : ℕ) : ℝ≥0) * t : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 * (a / 2) := by
      rw [NNReal.coe_mul, htc]; push_cast; ring
    rw [e1] at h1
    have h3 : 2 ≤ C * a := by rwa [div_le_iff₀ ha0] at hC1
    have h6 : (N : ℝ) * 2 ≤ (N : ℝ) * (C * a) := mul_le_mul_of_nonneg_left h3 hN0
    have h7 : (N : ℝ) * C * a ≤ (r : ℝ) ^ 2 * a := mul_le_mul_of_nonneg_right hNC ha0.le
    push_cast
    linarith

/-- Comparison of the two ceilings in Lemma 7.6. -/
theorem hat_ldp_lower_ceil {A Cl C d : ℝ} (hCl0 : 0 < Cl) (hC0 : 0 < C) (hd : 0 < d)
    (hA : Cl * (2 * C) ^ (1 / d) ≤ A) {r N : ℕ} (hN : (r : ℝ) ^ 2 / (2 * C) ≤ (N : ℝ)) :
    ⌈A⁻¹ * (r : ℝ) ^ (2 / d)⌉₊ ≤ ⌈Cl⁻¹ * (N : ℝ) ^ (1 / d)⌉₊ := by
  apply Nat.ceil_mono
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpow : ((r : ℝ) ^ 2) ^ (1 / d) = (r : ℝ) ^ (2 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    congr 1
    push_cast; ring
  have h4 : ((r : ℝ) ^ 2 / (2 * C)) ^ (1 / d) ≤ (N : ℝ) ^ (1 / d) :=
    Real.rpow_le_rpow (by positivity) hN (by positivity)
  rw [Real.div_rpow (sq_nonneg _) (by positivity), hpow] at h4
  have hD : 0 < (2 * C) ^ (1 / d) := Real.rpow_pos_of_pos (by positivity) _
  have hR0 : 0 ≤ (r : ℝ) ^ (2 / d) := Real.rpow_nonneg hr0 _
  have hA₁0 : 0 < Cl * (2 * C) ^ (1 / d) := by positivity
  have h5 : A⁻¹ ≤ (Cl * (2 * C) ^ (1 / d))⁻¹ := inv_anti₀ hA₁0 hA
  calc A⁻¹ * (r : ℝ) ^ (2 / d) ≤ (Cl * (2 * C) ^ (1 / d))⁻¹ * (r : ℝ) ^ (2 / d) :=
        mul_le_mul_of_nonneg_right h5 hR0
    _ = Cl⁻¹ * ((r : ℝ) ^ (2 / d) / (2 * C) ^ (1 / d)) := by field_simp
    _ ≤ Cl⁻¹ * (N : ℝ) ^ (1 / d) := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hCl0.le)

/-- The probability bound of Lemma 7.6 at given scales: outside three events of probability `≤ ε/4` the hat
cell contains a root-to-sink path with `m₀` edges. -/
theorem hat_ldp_lower_scales (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : 1 ≤ r) {j₀ N n₁ L0 m₀ : ℕ} {b δ s : ℝ} (hb0 : 0 < b) (hs0 : 0 < s)
    (hjN : j₀ + N ≤ n₁) (hNσ : (N : ℝ) * W.sigmaL ^ 2 ≤ b ^ 2)
    (hP1 : μ.real {ζ | hatTauR r ζ ≤ ((n₁ : ℕ) : ℕ∞)} ≤ ε / 4)
    (hP2 : μ.real {ζ | ((ZwalkN ζ j₀).1 : ℝ) ≤ b} ≤ ε / 4)
    (hfut : 1 - δ / 2 ≤ W.lawN.real (LongFromEv N L0 m₀))
    (hδs : δ ≤ s * ε / 2) (hsU : s / renewalConst (W.nu.map Lstep) ^ 2 = ε / 8) :
    1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
      ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
        ((m₀ : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.ldp.dist x y} := by
  have hprob := quadLaw_isProb W hμ
  have hμeq := quadLaw_eq_Phat W hμ
  have hgood := BipolarBusemann.Internal.Section4.ae_qbGood W hμ
  have hBm : MeasurableSet (LongFromEv N L0 m₀) := measurableSet_longFromEv N L0 m₀
  have hP3 : μ.real ({ζ : ℕ → Step | b < ((ZwalkN ζ j₀).1 : ℝ)} ∩
      shiftN j₀ ⁻¹' (LongFromEv N L0 m₀)ᶜ) ≤ ε / 4 := by
    rw [hμeq]
    refine (hat_restart_bad_le W j₀ N hb0 hNσ (depsBelow_longFromEv N L0 m₀) hs0).trans ?_
    have hBc : W.lawN.real (LongFromEv N L0 m₀)ᶜ ≤ δ / 2 := by
      have h2 : W.lawN.real (LongFromEv N L0 m₀)ᶜ = 1 - W.lawN.real (LongFromEv N L0 m₀) :=
        probReal_compl_eq_one_sub hBm
      linarith
    have e2 : W.lawN.real (LongFromEv N L0 m₀)ᶜ / (2 * s) ≤ ε / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have : ε / 8 * (2 * s) = s * ε / 2 / 2 := by ring
      linarith
    linarith
  have hsub : ({ζ | hatTauR r ζ ≤ ((n₁ : ℕ) : ℕ∞)} ∪ {ζ | ((ZwalkN ζ j₀).1 : ℝ) ≤ b} ∪
      ({ζ : ℕ → Step | b < ((ZwalkN ζ j₀).1 : ℝ)} ∩ shiftN j₀ ⁻¹' (LongFromEv N L0 m₀)ᶜ))ᶜ ≤ᵐ[μ]
      {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          ((m₀ : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.ldp.dist x y} := by
    filter_upwards [hgood] with ζ hg hζ
    simp only [mem_compl_iff, mem_union, not_or] at hζ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hζ
    obtain ⟨hL, hRz, k, hk⟩ := hat_good_data hg r hr
    have h1' : ((n₁ : ℕ) : ℕ∞) < hatTauR r ζ := not_le.1 h1
    rw [hk] at h1'
    have hfl : n₁ < k + 1 := by exact_mod_cast h1'
    have h2' : b < ((ZwalkN ζ j₀).1 : ℝ) := not_le.1 h2
    have hfutζ : shiftN j₀ ζ ∈ LongFromEv N L0 m₀ := by
      by_contra hc
      exact h3 ⟨h2', hc⟩
    exact ⟨k, hk, fun x y hx hy => hat_ldp_lower_quad hL hRz hr hfutζ (by omega) hk x y hx hy⟩
  have h1 := one_sub_measureReal_le_compl μ ({ζ | hatTauR r ζ ≤ ((n₁ : ℕ) : ℕ∞)} ∪
      {ζ | ((ZwalkN ζ j₀).1 : ℝ) ≤ b} ∪
      ({ζ : ℕ → Step | b < ((ZwalkN ζ j₀).1 : ℝ)} ∩ shiftN j₀ ⁻¹' (LongFromEv N L0 m₀)ᶜ))
  have h2 := measureReal_union_le (μ := μ) ({ζ | hatTauR r ζ ≤ ((n₁ : ℕ) : ℕ∞)} ∪
      {ζ | ((ZwalkN ζ j₀).1 : ℝ) ≤ b})
      ({ζ : ℕ → Step | b < ((ZwalkN ζ j₀).1 : ℝ)} ∩ shiftN j₀ ⁻¹' (LongFromEv N L0 m₀)ᶜ)
  have h3 := measureReal_union_le (μ := μ) {ζ | hatTauR r ζ ≤ ((n₁ : ℕ) : ℕ∞)}
      {ζ | ((ZwalkN ζ j₀).1 : ℝ) ≤ b}
  have h4 : μ.real _ ≤ μ.real _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  linarith

/-- **Lemma 7.6 (LDP lower bound for the hat cell), (7.14).** -/
theorem lemma_7_6 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          (((⌈A⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y} := by
  have hprob := quadLaw_isProb W hμ
  obtain ⟨hd0, -⟩ := BipolarUniversality.Thm16.alpha_L_mem W
  have hd0' : 0 < dL (gammaOf W) := by linarith
  have hcU := renewalConst_pos (p := W.nu.map Lstep)
  obtain ⟨a, ha0, -, r₁, hr₁⟩ := hat_lower_tail W μ hμ (ε := ε / 4) (by positivity)
  have htc : (((a / 2).toNNReal : ℝ≥0) : ℝ) = a / 2 := Real.coe_toNNReal _ (by positivity)
  have ht0 : (a / 2).toNNReal ≠ 0 := by
    intro h
    rw [h] at htc
    simp only [NNReal.coe_zero] at htc
    linarith
  obtain ⟨c, hc0, r₂, hr₂⟩ := hat_level_tail W μ hμ ht0 (ε := ε / 4) (by positivity)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = renewalConst (W.nu.map Lstep) ^ 2 * ε / 8 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hsU : s / renewalConst (W.nu.map Lstep) ^ 2 = ε / 8 := by rw [hsdef]; field_simp
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (s * ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := by rw [hδdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδs : δ ≤ s * ε / 2 := by rw [hδdef]; exact min_le_left _ _
  obtain ⟨θ, -, Cl, hCl1, hfut⟩ := cellLdpLowerFrom_lawN W δ hδ0 hδ1
  have hCl0 : 0 < Cl := by linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (2 / a) (W.sigmaL ^ 2 / c ^ 2) := ⟨_, rfl⟩
  have hC1 : 2 / a ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hC2 : W.sigmaL ^ 2 / c ^ 2 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℕ,
      r₀ = max r₁ (max r₂ (⌈2 * C * (Cl ^ dL (gammaOf W) + 1)⌉₊ + 1)) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max 2 (max (Cl * (2 * C) ^ (1 / dL (gammaOf W)))
      ((r₀ : ℝ) ^ (2 / dL (gammaOf W)))) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hAdef]; exact le_max_left _ _
  have hA1 : Cl * (2 * C) ^ (1 / dL (gammaOf W)) ≤ A := by
    rw [hAdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hA3 : (r₀ : ℝ) ^ (2 / dL (gammaOf W)) ≤ A := by
    rw [hAdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hA0 : 0 < A := by linarith
  refine ⟨A, by linarith, fun r hr => ?_⟩
  by_cases hbig : r₀ ≤ r
  · have hr1 : r₁ ≤ r := le_trans (by rw [hr₀def]; exact le_max_left _ _) hbig
    have hr2 : r₂ ≤ r :=
      le_trans (by rw [hr₀def]; exact le_trans (le_max_left _ _) (le_max_right _ _)) hbig
    have hr3 : ⌈2 * C * (Cl ^ dL (gammaOf W) + 1)⌉₊ + 1 ≤ r :=
      le_trans (by rw [hr₀def]; exact le_trans (le_max_right _ _) (le_max_right _ _)) hbig
    have hrbig : 2 * C * (Cl ^ dL (gammaOf W) + 1) + 1 ≤ (r : ℝ) := by
      have h1 : ((⌈2 * C * (Cl ^ dL (gammaOf W) + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr3
      have h2 : 2 * C * (Cl ^ dL (gammaOf W) + 1) ≤ (⌈2 * C * (Cl ^ dL (gammaOf W) + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      push_cast at h1
      linarith
    obtain ⟨hNbig, hNσ, hjN, hNlo⟩ := hat_ldp_lower_arith (σ := W.sigmaL) ha0 hc0 hCl0 hC0 hC1 hC2
      htc hrbig
    have hmain := hat_ldp_lower_scales W μ hμ hε hr (mul_pos hc0 (by exact_mod_cast hr)) hs0
      hjN hNσ (hr₁ r hr1 hr) (hr₂ r hr2 hr) (hfut _ hNbig) hδs hsU
    refine le_trans hmain (measureReal_mono ?_ (measure_ne_top _ _))
    rintro ζ ⟨k, hk, h⟩
    refine ⟨k, hk, fun x y hx hy => le_trans ?_ (h x y hx hy)⟩
    have hceil := hat_ldp_lower_ceil hCl0 hC0 hd0' hA1 hNlo
    exact_mod_cast hceil
  · push Not at hbig
    have hceil : ⌈A⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W))⌉₊ ≤ 1 := by
      refine Nat.ceil_le.2 ?_
      rw [Nat.cast_one, inv_mul_le_iff₀ hA0]
      have h1 : (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ (r₀ : ℝ) ^ (2 / dL (gammaOf W)) := by
        have : (r : ℝ) ≤ r₀ := by exact_mod_cast hbig.le
        exact Real.rpow_le_rpow (by positivity) this (by positivity)
      linarith
    have hgood := BipolarBusemann.Internal.Section4.ae_qbGood W hμ
    have hsub : (Set.univ : Set (ℕ → Step)) ≤ᵐ[μ] {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          (((⌈A⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y} := by
      filter_upwards [hgood] with ζ hg _
      obtain ⟨-, hRz, k, hk⟩ := hat_good_data hg r hr
      refine ⟨k, hk, fun x y hx hy => le_trans ?_ (hat_root_sink_ldp_pos hRz hr hk x y hx hy)⟩
      exact_mod_cast hceil
    have h4 : μ.real _ ≤ μ.real _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [probReal_univ] at h4
    linarith

end BipolarUniversality.Section7

end
