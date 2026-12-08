module

public import BipolarUniversality.Infrastructure.WalkTail.Moments
import Mathlib.Probability.Moments.Variance

/-!
# `E |S_n| ≥ c √n` for a centered square-integrable i.i.d. integer walk

For a probability law `p` on `ℤ` with `∫ a dp = 0` and `0 < ∫ a² dp < ∞`, the first absolute moment of the
walk `S_n = ω 0 + ⋯ + ω (n-1)` under `iidLaw p` is at least `c √n` for all large `n`
(`exists_abs_moment_lower`).  The proof truncates the steps at a level `M` with small tail second moment,
applies the Paley–Zygmund type bound `integral_abs_pSum_ge` of `WalkTail.Moments` to the bounded part, and
controls the rest in `L²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace BipolarUniversality.WalkTail

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- `(∫ h)² ≤ ∫ h²` on a probability space. -/
theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ} (hm : AEStronglyMeasurable h μ) (hint : Integrable (fun a => h a ^ 2) μ) :
    (∫ a, h a ∂μ) ^ 2 ≤ ∫ a, h a ^ 2 ∂μ := by
  have hL : MemLp h 2 μ := (memLp_two_iff_integrable_sq hm).2 hint
  have := variance_nonneg h μ
  rw [variance_eq_sub hL] at this
  simpa using this

/-- The truncation `a ↦ a 1{|a| ≤ M}`. -/
def trunc (M : ℕ) (a : ℤ) : ℝ := if a.natAbs ≤ M then (a : ℝ) else 0

theorem abs_trunc_le (M : ℕ) (a : ℤ) : |trunc M a| ≤ M := by
  unfold trunc
  split_ifs with h
  · have : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact_mod_cast h
  · simp

theorem abs_trunc_le' (M : ℕ) (a : ℤ) : |trunc M a| ≤ |(a : ℝ)| := by
  unfold trunc; split_ifs <;> simp

theorem trunc_sq_add (M : ℕ) (a : ℤ) :
    trunc M a ^ 2 + ((a : ℝ) - trunc M a) ^ 2 = (a : ℝ) ^ 2 := by
  unfold trunc; split_ifs <;> simp

theorem tail_eq (M : ℕ) (a : ℤ) :
    ((a : ℝ) - trunc M a) ^ 2 = if a.natAbs ≤ M then 0 else (a : ℝ) ^ 2 := by
  unfold trunc; split_ifs <;> simp

variable {p : Measure ℤ} [IsProbabilityMeasure p]

omit [IsProbabilityMeasure p] in
theorem integrable_of_abs_le {f g : ℤ → ℝ} (hg : Integrable g p) (h : ∀ a, |f a| ≤ g a) :
    Integrable f p :=
  hg.mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact h a)

omit [IsProbabilityMeasure p] in
/-- The tail second moment `∫ (a - trunc M a)² dp` tends to `0`. -/
theorem tendsto_tail (hx2 : Integrable (fun a : ℤ => (a : ℝ) ^ 2) p) :
    Tendsto (fun M : ℕ => ∫ a, ((a : ℝ) - trunc M a) ^ 2 ∂p) atTop (nhds 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := p) (F := fun (M : ℕ) a => ((a : ℝ) - trunc M a) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun a : ℤ => (a : ℝ) ^ 2)
    (fun M => (((measurable_of_countable (fun a : ℤ => (a : ℝ))).sub
      (measurable_of_countable (trunc M))).pow_const 2).aestronglyMeasurable)
    hx2
    (fun M => Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := trunc_sq_add M a
      nlinarith [sq_nonneg (trunc M a)])
    (Filter.Eventually.of_forall fun a => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a.natAbs] with M hM
      rw [tail_eq]; simp [hM])
  simpa using this

/-- `∫ (h + c)² = ∫ h² + 2 c ∫ h + c²`. -/
theorem integral_add_const_sq {h : ℤ → ℝ} (hh : Integrable h p) (hh2 : Integrable (fun a => h a ^ 2) p)
    (c : ℝ) :
    ∫ a, (h a + c) ^ 2 ∂p = ∫ a, h a ^ 2 ∂p + 2 * c * ∫ a, h a ∂p + c ^ 2 := by
  have e : ∀ a, (h a + c) ^ 2 = h a ^ 2 + 2 * c * h a + c ^ 2 := fun a => by ring
  simp_rw [e]
  have a1 := integral_add (μ := p) (hh2.add (hh.const_mul (2 * c))) (integrable_const (c ^ 2))
  have a2 := integral_add (μ := p) hh2 (hh.const_mul (2 * c))
  simp only [Pi.add_apply] at a1 a2
  rw [a1, a2, integral_const_mul, integral_const]
  simp

theorem exists_abs_moment_lower (hx : Integrable (fun a : ℤ => (a : ℝ)) p)
    (hx2 : Integrable (fun a : ℤ => (a : ℝ) ^ 2) p) (h0 : ∫ a : ℤ, (a : ℝ) ∂p = 0)
    (hσ : 0 < ∫ a : ℤ, (a : ℝ) ^ 2 ∂p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * √n ≤ ∫ ω, |((walkSum n ω : ℤ) : ℝ)| ∂(iidLaw p) := by
  set σ2 := ∫ a : ℤ, (a : ℝ) ^ 2 ∂p with hσ2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∫ a, ((a : ℝ) - trunc M a) ^ 2 ∂p ≤ σ2 / 256 :=
    ((tendsto_tail hx2).eventually (Iic_mem_nhds (show (0 : ℝ) < σ2 / 256 by positivity))).exists
  set δ := ∫ a, ((a : ℝ) - trunc M a) ^ 2 ∂p with hδ
  have hg1 : Integrable (trunc M) p := integrable_of_abs_le hx.abs (abs_trunc_le' M)
  have hg2 : Integrable (fun a => trunc M a ^ 2) p :=
    integrable_of_abs_le hx2 fun a => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [trunc_sq_add M a, sq_nonneg ((a : ℝ) - trunc M a)]
  have hw1 : Integrable (fun a : ℤ => (a : ℝ) - trunc M a) p := hx.sub hg1
  have hw2 : Integrable (fun a : ℤ => ((a : ℝ) - trunc M a) ^ 2) p :=
    integrable_of_abs_le hx2 fun a => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [trunc_sq_add M a, sq_nonneg (trunc M a)]
  set m := ∫ a, trunc M a ∂p with hm
  have hwm : ∫ a : ℤ, ((a : ℝ) - trunc M a) ∂p = -m := by
    rw [integral_sub hx hg1, h0]; ring
  have hmsq : m ^ 2 ≤ δ := by
    have := sq_integral_le (μ := p) hw1.aestronglyMeasurable hw2
    rw [hwm] at this; simpa using this
  have hsplit : σ2 = ∫ a, trunc M a ^ 2 ∂p + δ := by
    rw [hσ2, hδ, ← integral_add hg2 hw2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (trunc_sq_add M a).symm)
  -- the bounded part
  set Y : ℤ → ℝ := fun a => trunc M a - m with hY
  set Z : ℤ → ℝ := fun a => ((a : ℝ) - trunc M a) + m with hZ
  have hY1 : Integrable Y p := hg1.sub (integrable_const m)
  have hmb : |m| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := p) (f := trunc M) (C := (M : ℝ))
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact abs_trunc_le M a)
    simpa [hm] using this
  have hYb : ∀ a, |Y a| ≤ 2 * M := fun a => by
    simp only [hY]
    calc |trunc M a - m| ≤ |trunc M a| + |m| := abs_sub _ _
      _ ≤ M + M := add_le_add (abs_trunc_le M a) hmb
      _ = 2 * M := by ring
  have hY2 : Integrable (fun a => Y a ^ 2) p :=
    integrable_of_abs_le (integrable_const ((2 * (M : ℝ)) ^ 2)) fun a => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hYb a
      have h0' := abs_nonneg (Y a)
      nlinarith [sq_abs (Y a)]
  have hZ1 : Integrable Z p := hw1.add (integrable_const m)
  have hZ2 : Integrable (fun a => Z a ^ 2) p :=
    integrable_of_abs_le ((hw2.const_mul 2).add (integrable_const (2 * m ^ 2))) fun a => by
      rw [abs_of_nonneg (sq_nonneg _)]
      simp only [hZ, Pi.add_apply]
      nlinarith [sq_nonneg (((a : ℝ) - trunc M a) - m)]
  have hY0 : ∫ a, Y a ∂p = 0 := by
    simp only [hY]; rw [integral_sub hg1 (integrable_const m)]; simp [hm]
  have hZ0 : ∫ a, Z a ∂p = 0 := by
    simp only [hZ]; rw [integral_add hw1 (integrable_const m), hwm]; simp
  have hYv : ∫ a, Y a ^ 2 ∂p = ∫ a, trunc M a ^ 2 ∂p - m ^ 2 := by
    have e : ∫ a, Y a ^ 2 ∂p = ∫ a, (trunc M a + (-m)) ^ 2 ∂p :=
      integral_congr_ae (Filter.Eventually.of_forall fun a => by simp only [hY]; ring)
    rw [e, integral_add_const_sq hg1 hg2 (-m), ← hm]; ring
  have hZv : ∫ a, Z a ^ 2 ∂p = δ - m ^ 2 := by
    have : ∫ a, Z a ^ 2 ∂p = ∫ a, (((a : ℝ) - trunc M a) + m) ^ 2 ∂p := rfl
    rw [this, integral_add_const_sq hw1 hw2 m, hwm]; ring
  have hv : σ2 / 2 ≤ ∫ a, Y a ^ 2 ∂p := by
    rw [hYv]; nlinarith [hsplit, hmsq, hM, hσ]
  have hZδ : ∫ a, Z a ^ 2 ∂p ≤ σ2 / 256 := by rw [hZv]; nlinarith [hM, sq_nonneg m]
  set s := √σ2 with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hσ
  have hs2 : s ^ 2 = σ2 := Real.sq_sqrt hσ.le
  refine ⟨s / 10, by positivity, ⌈8 * (M : ℝ) ^ 2 / σ2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnM : 8 * (M : ℝ) ^ 2 / σ2 ≤ n := by
    have := Nat.le_ceil (8 * (M : ℝ) ^ 2 / σ2)
    have h2 : ((⌈8 * (M : ℝ) ^ 2 / σ2⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hBv : (2 * (M : ℝ)) ^ 2 ≤ n * ∫ a, Y a ^ 2 ∂p := by
    have h1 : 8 * (M : ℝ) ^ 2 ≤ n * σ2 := by
      rwa [div_le_iff₀ hσ] at hnM
    nlinarith [mul_le_mul_of_nonneg_left hv hn0.le]
  have hvpos : 0 < ∫ a, Y a ^ 2 ∂p := by linarith
  -- lower bound for the bounded part
  have hA := integral_abs_pSum_ge (p := p) (f := Y) hYb hY0 n hn1 hvpos hBv
  -- the remainder
  have hZ_sq : ∫ ω, pSum Z n ω ^ 2 ∂(iidLaw p) = n * ∫ a, Z a ^ 2 ∂p :=
    integral_pSum_sq hZ1 hZ2 hZ0 n
  have hZ_abs : ∫ ω, |pSum Z n ω| ∂(iidLaw p) ≤ √n * (s / 16) := by
    have i2 := integrable_pSum_sq hZ2 n
    have hmz : AEStronglyMeasurable (fun ω => |pSum Z n ω|) (iidLaw p) :=
      (continuous_abs.measurable.comp (measurable_pSum Z n)).aestronglyMeasurable
    have := sq_integral_le (μ := iidLaw p) hmz (by simpa [sq_abs] using i2)
    simp only [sq_abs] at this
    rw [hZ_sq] at this
    have h3 : (∫ ω, |pSum Z n ω| ∂(iidLaw p)) ^ 2 ≤ (√n * (s / 16)) ^ 2 := by
      calc _ ≤ n * ∫ a, Z a ^ 2 ∂p := this
        _ ≤ n * (σ2 / 256) := mul_le_mul_of_nonneg_left hZδ hn0.le
        _ = (√n * (s / 16)) ^ 2 := by
          rw [mul_pow, div_pow, hs2, Real.sq_sqrt hn0.le]; ring
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  -- combine
  have hS : ∀ ω, ((walkSum n ω : ℤ) : ℝ) = pSum Y n ω + pSum Z n ω := fun ω => by
    simp only [walkSum, pSum, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hY, hZ]; ring
  have iS : Integrable (fun ω => |((walkSum n ω : ℤ) : ℝ)|) (iidLaw p) := by
    have : (fun ω => |((walkSum n ω : ℤ) : ℝ)|) = fun ω => |pSum (fun a : ℤ => (a : ℝ)) n ω| := by
      funext ω; simp [walkSum, pSum]
    rw [this]; exact (integrable_pSum hx n).abs
  have iZ : Integrable (fun ω => |pSum Z n ω|) (iidLaw p) := (integrable_pSum hZ1 n).abs
  have iY : Integrable (fun ω => |pSum Y n ω|) (iidLaw p) :=
    (integrable_pSum hY1 n).abs
  have hle : ∫ ω, |pSum Y n ω| ∂(iidLaw p) ≤
      (∫ ω, |((walkSum n ω : ℤ) : ℝ)| ∂(iidLaw p)) + ∫ ω, |pSum Z n ω| ∂(iidLaw p) := by
    rw [← integral_add iS iZ]
    refine integral_mono iY (iS.add iZ) fun ω => ?_
    have := hS ω
    calc |pSum Y n ω| = |((walkSum n ω : ℤ) : ℝ) - pSum Z n ω| := by rw [this]; ring_nf
      _ ≤ _ := abs_sub _ _
  -- numerics
  have hsq : (7 / 10 : ℝ) * (√n * s) ≤ √(n * ∫ a, Y a ^ 2 ∂p) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (7 / 10 * (√n * s)) ^ 2 = 49 / 100 * (n * σ2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn0.le, hs2]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hv hn0.le]
  have : s / 10 * √n ≤ ∫ ω, |((walkSum n ω : ℤ) : ℝ)| ∂(iidLaw p) := by
    have h1 : 0 ≤ √n * s := by positivity
    nlinarith
  exact this

end BipolarUniversality.WalkTail
