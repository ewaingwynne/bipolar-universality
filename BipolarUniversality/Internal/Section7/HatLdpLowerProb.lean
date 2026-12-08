module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatEdges
public import BipolarUniversality.Internal.Section7.HatLdpLowerRestart
public import BipolarBusemann.Internal.Walk.CondTightCS
public import BipolarBusemann.Infrastructure.Walk.Cond.TightMarkov

/-!
# Section 7: the probability layer of Lemma 7.6

**Chosen argument** (design question of packet S7-L6f; option (c), in a form that needs no stopping time and no
plain/hat dictionary).  Work directly under the quadrant law `μ = P̂_0` of the hat walk `ζ = (L̂, R̂)` and restart
it at the *deterministic* hat time `j₀ = ⌊t r²⌋`, `t = a/2`:

1. `τ̂_r > ⌊a r²⌋` with probability `≥ 1 - ε/4` (`hat_lower_tail`, from the sealed `lemma_3_11`);
2. `L̂(j₀) > c r` with probability `≥ 1 - ε/4` (`hat_level_tail`, this file): portmanteau for the closed event
   `{f | f₁(t) ≤ c'}` (`hatFstLE`) and `P(A_t ≤ c') → P(A_t = 0) = 0` as `c' → 0` for the Bessel limit
   `A_t ≥ |W₁(t)|` (`hat_w4_fst_small`);
3. by the Markov property of `P̂_0` at the time `j₀` (`Phat_inter_shift_le`) and the Cauchy–Schwarz comparison
   of `P̂_y` with the free law on the first `N` steps (`Phat_toReal_le`; this is the Radon–Nikodym step (7.44)–
   (7.49) of the paper, with the sandwich of `U`), for levels `y + 1 ≥ c r ≥ σ_L √N` the future event
   `shiftN j₀ ζ ∈ B` fails with probability at most `P(Bᶜ)/(2s) + s/c_U²` (`hat_restart_bad_le`), where `B` is an
   event of the first `N` steps of the free walk, here `B = LongFromEv N L0 N0` (`cellLdpLowerFrom_lawN`).

With `N = ⌊r²/C⌋`, `C ≥ max (2/a) (σ_L²/c²)`, one has `j₀ + N ≤ ⌊a r²⌋ < τ̂_r`, and the deterministic core
`hat_ldp_lower_quad` (`HatLdpLowerQuad.lean`) applies: because `L̂ ≥ 0`, every record vertex of the restarted
walk is on the upper-left chain of the hat cell at time `j₀`, so no control of the drop of `L̂` is needed.
The assembly is `lemma_7_6` in `HatLdpLower.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Brownian
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.CondWalk
  BipolarBusemann.Infrastructure.Walk.Cond BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk

/-! ### The level of the hat walk at a macroscopic time -/

/-- Paths whose first coordinate at time `t` is at most `c`. -/
def hatFstLE (t : ℝ≥0) (c : ℝ) : Set HatPathSp := {f | (UniformOnFun.toFun _ f t).1 ≤ c}

theorem isClosed_hatFstLE (t : ℝ≥0) (c : ℝ) : IsClosed (hatFstLE t c) := by
  have h := (UniformOnFun.uniformContinuous_eval_of_mem (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}
    (Set.mem_singleton t) (isCompact_singleton (x := t))).continuous
  exact isClosed_le (continuous_fst.comp h) continuous_const

/-- The Bessel coordinate of the limit at a positive time is not small: `P(A_t ≤ c) ≤ ε` for some `c > 0`. -/
theorem hat_w4_fst_small (ρ : ℝ) {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ w4Measure.real {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath ρ w4B ω) : HatPathSp) ∈ hatFstLE t c} ≤ ε := by
  set S : ℕ → Set Wiener4 := fun k =>
    {ω | Real.sqrt (w4B 0 t ω ^ 2 + w4B 1 t ω ^ 2 + w4B 2 t ω ^ 2) ≤ 1 / ((k : ℝ) + 1)} with hS
  have hmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have h0 := measurable_w4B 0 t
    have h1 := measurable_w4B 1 t
    have h2 := measurable_w4B 2 t
    exact measurableSet_le (by fun_prop) measurable_const
  have hanti : Antitone S := by
    intro j k hjk ω hω
    simp only [hS, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans ?_
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    gcongr
  have hT := tendsto_measure_iInter_atTop (μ := w4Measure)
    (fun k => (hmeas k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hnull : w4Measure (⋂ k, S k) = 0 := by
    refine measure_mono_null (t := (w4B 0 t) ⁻¹' {0}) ?_ ?_
    · intro ω hω
      simp only [mem_iInter] at hω
      set x : ℝ := w4B 0 t ω ^ 2 + w4B 1 t ω ^ 2 + w4B 2 t ω ^ 2 with hx
      have hs0 : Real.sqrt x ≤ 0 := by
        by_contra hc
        push Not at hc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
        have := hω k
        have h' : Real.sqrt x ≤ 1 / ((k : ℝ) + 1) := this
        linarith
      have hx0 : x ≤ 0 := Real.sqrt_eq_zero'.1 (le_antisymm hs0 (Real.sqrt_nonneg _))
      have h0 : w4B 0 t ω ^ 2 ≤ 0 := by nlinarith [sq_nonneg (w4B 1 t ω), sq_nonneg (w4B 2 t ω)]
      have : w4B 0 t ω = 0 := by nlinarith [sq_nonneg (w4B 0 t ω)]
      exact this
    · have hlaw := (isBrownianReal_w4B 0).hasLaw_eval t
      rw [← Measure.map_apply (measurable_w4B 0 t) (measurableSet_singleton 0), hlaw.map_eq]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := t) ht
      exact measure_singleton 0
  rw [hnull] at hT
  obtain ⟨k, hk⟩ := (hT.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal ε by
    simpa using hε))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  have hset : {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
        (conditionedLimitPath ρ w4B ω) : HatPathSp) ∈ hatFstLE t (1 / ((k : ℝ) + 1))} = S k := rfl
  rw [hset, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hk.le

theorem diffusiveWalk_fst (W : Weights) (n : ℕ) (ζ : ℕ → Step) (t : ℝ≥0) :
    (diffusiveWalk W.sigmaL W.sigmaR n ζ t).1 =
      ((ZwalkN ζ ⌊(n : ℝ≥0) * t⌋₊).1 : ℝ) / (W.sigmaL * Real.sqrt n) := rfl

/-- **The hat level at the time `⌊t r²⌋` is of order `r`**: `μ(L̂(⌊t r²⌋) ≤ c r) ≤ ε` for some `c > 0` and all
large `r`. -/
theorem hat_level_tail (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → 1 ≤ r →
      μ.real {ζ | ((ZwalkN ζ ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊).1 : ℝ) ≤ c * r} ≤ ε := by
  have := quadLaw_isProb W hμ
  have hpos := BipolarBusemann.Internal.Walk.sigmaL_pos W
  obtain ⟨c', hc', hlim⟩ := hat_w4_fst_small W.rho ht (ε := ε / 2) (by positivity)
  refine ⟨c' * W.sigmaL, by positivity, ?_⟩
  have hev := hat_limsup_closed W μ hμ (isClosed_hatFstLE t c') (δ := ε / 2) (by positivity)
  have hev2 := (tendsto_pow_atTop (α := ℕ) (n := 2) two_ne_zero).eventually hev
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev2
  refine ⟨r₀, fun r hr hr1 => ?_⟩
  have h1 := hr₀ r hr
  have hsub : {ζ : ℕ → Step | ((ZwalkN ζ ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊).1 : ℝ) ≤ c' * W.sigmaL * r} ⊆
      {ζ | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
          (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ) : HatPathSp) ∈ hatFstLE t c'} := by
    intro ζ hζ
    change (diffusiveWalk W.sigmaL W.sigmaR (r ^ 2) ζ t).1 ≤ c'
    rw [diffusiveWalk_fst]
    have hs : Real.sqrt ((r ^ 2 : ℕ) : ℝ) = r := by
      push_cast; exact Real.sqrt_sq (by positivity)
    rw [hs]
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr1
    rw [div_le_iff₀ (by positivity)]
    have hζ' : ((ZwalkN ζ ⌊((r ^ 2 : ℕ) : ℝ≥0) * t⌋₊).1 : ℝ) ≤ c' * W.sigmaL * r := hζ
    linarith
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  linarith

/-! ### The restart at a deterministic time -/

/-- The event "`L(m) > b`" depends only on the first `m` steps. -/
theorem depsBelow_level_gt (m : ℕ) (b : ℝ) :
    DepsBelow m {ζ : ℕ → Step | b < ((ZwalkN ζ m).1 : ℝ)} := by
  intro ω ω' h
  have : (ZwalkN ω m).1 = (ZwalkN ω' m).1 := by
    rw [← Lsum_Lstep, ← Lsum_Lstep]; exact Lsum_congr le_rfl h
  simp only [Set.mem_ofPred_eq, this]

/-- **Restart of the conditioned walk at a deterministic time** (the Radon–Nikodym step of Lemma 7.6): if `B`
depends only on the first `N` steps, `N σ_L² ≤ b²` and `0 < b`, then for every `s > 0`
`P̂_0(L̂(m) > b, shiftN m ζ ∉ B) ≤ P(Bᶜ)/(2s) + s/c_U²`, `c_U` the renewal constant. -/
theorem hat_restart_bad_le (W : Weights) (m N : ℕ) {b : ℝ} (hb : 0 < b)
    (hN : (N : ℝ) * W.sigmaL ^ 2 ≤ b ^ 2) {B : Set (ℕ → Step)} (hB : DepsBelow N B)
    {s : ℝ} (hs : 0 < s) :
    (Phat W.nu Lstep 0).real ({ζ : ℕ → Step | b < ((ZwalkN ζ m).1 : ℝ)} ∩ shiftN m ⁻¹' Bᶜ) ≤
      W.lawN.real Bᶜ / (2 * s) + s / renewalConst (W.nu.map Lstep) ^ 2 := by
  have hcU := renewalConst_pos (p := W.nu.map Lstep)
  set q : ℝ := W.lawN.real Bᶜ / (2 * s) + s / renewalConst (W.nu.map Lstep) ^ 2 with hq
  have hq0 : 0 ≤ q := by
    have : 0 ≤ W.lawN.real Bᶜ := measureReal_nonneg
    positivity
  have hBc : DepsBelow N Bᶜ := fun ω ω' h => not_congr (hB ω ω' h)
  have hE := depsBelow_level_gt m b
  have hbound : ∀ y : ℕ, ⌊b⌋₊ ≤ y → Phat W.nu Lstep y Bᶜ ≤ ENNReal.ofReal q := by
    intro y hy
    have h1 := Phat_toReal_le W y N hBc hs
    have hy1 : b < (y : ℝ) + 1 := by
      have := Nat.lt_floor_add_one b
      have : ((⌊b⌋₊ : ℕ) : ℝ) ≤ y := by exact_mod_cast hy
      linarith
    have hy0 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hNy : (N : ℝ) * W.sigmaL ^ 2 ≤ ((y : ℝ) + 1) ^ 2 := by nlinarith
    have hfrac : (((y : ℝ) + 1) ^ 2 + N * W.sigmaL ^ 2) /
        (renewalConst (W.nu.map Lstep) ^ 2 * ((y : ℝ) + 1) ^ 2) ≤
        2 / renewalConst (W.nu.map Lstep) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (renewalConst (W.nu.map Lstep)), sq_nonneg ((y : ℝ) + 1),
        mul_nonneg (sq_nonneg (renewalConst (W.nu.map Lstep)))
          (sub_nonneg.2 hNy)]
    have h2 : (Phat W.nu Lstep y Bᶜ).toReal ≤ q := by
      refine h1.trans ?_
      rw [hq]
      have : s * ((((y : ℝ) + 1) ^ 2 + N * W.sigmaL ^ 2) /
          (renewalConst (W.nu.map Lstep) ^ 2 * ((y : ℝ) + 1) ^ 2)) / 2 ≤
          s / renewalConst (W.nu.map Lstep) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hfrac hs.le
        have e : s * (2 / renewalConst (W.nu.map Lstep) ^ 2) / 2 =
            s / renewalConst (W.nu.map Lstep) ^ 2 := by ring
        linarith
      have e3 : (W.lawN Bᶜ).toReal = W.lawN.real Bᶜ := rfl
      rw [e3]
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h2
  have hlev : ∀ ω ∈ {ζ : ℕ → Step | b < ((ZwalkN ζ m).1 : ℝ)}, ⌊b⌋₊ ≤ lev Lstep 0 m ω := by
    intro ω hω
    have hω' : b < ((ZwalkN ω m).1 : ℝ) := hω
    unfold lev
    rw [Lsum_Lstep]
    have hpos : (0 : ℤ) ≤ (ZwalkN ω m).1 := by
      have : (0 : ℝ) < ((ZwalkN ω m).1 : ℝ) := hb.trans hω'
      exact_mod_cast this.le
    apply Nat.floor_le_of_le
    have hcast : (((((0 : ℕ) : ℤ) + (ZwalkN ω m).1).toNat : ℕ) : ℝ) = ((ZwalkN ω m).1 : ℝ) := by
      have : ((((0 : ℕ) : ℤ) + (ZwalkN ω m).1).toNat : ℤ) = (ZwalkN ω m).1 := by
        rw [Int.toNat_of_nonneg (by simpa using hpos)]; simp
      exact_mod_cast this
    rw [hcast]
    exact hω'.le
  have hmain := Phat_inter_shift_le (q := W.nu) (lstep := Lstep) 0 m ⌊b⌋₊
    (measurableSet_of_depsBelow hE) hE hlev (measurableSet_of_depsBelow hBc) hbound
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hq0 hmain

end BipolarUniversality.Section7

end
