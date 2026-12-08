module

public import BipolarUniversality.Internal.Lemma53.WalkLaws
public import BipolarUniversality.Infrastructure.WalkTail.Persistence
public import BipolarUniversality.Infrastructure.WalkTail.Kolmogorov

/-!
# Lemma 5.3, Step 2b: the tail of `τ + UR` for the time-reversed walk

For `V : Weights` (the paper applies this to `V = W.dual`, the weights of the mirror map) and
`ζ : ℕ → Step` an i.i.d. `V.nu` walk with partial sums `Z(k) = (L(k), R(k))` (`ZwalkN ζ k`; this is the
time-reversed walk `Ẑ` of the paper):

* `tauUp ζ = inf {k : L(k) > 0}` (the paper's `τ'_- = inf {k ≥ 1 : L̂(k) > 0}`);
* `urMax ζ = sup_{k < τ} R(k)^+` (the paper's `UR_- = max_{0 ≤ k ≤ τ-1} R̂(k)`);
* `Nbound ζ = tauUp ζ + urMax ζ`.

`tail_Nbound`: `V.lawN {n ≤ Nbound} ≤ C n^{-1/2}`: the first strict ladder time of the skip-free centered
walk `L` has `P(τ ≥ t) ≤ C t^{-1/2}` (`WalkTail.negProb_le`), and Kolmogorov's maximal inequality for
`-R` (`WalkTail.kolmogorov_skipFree`) handles the second term.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.Fluct BipolarUniversality.WalkTail

/-- The first time `k` at which the first coordinate `L(k)` of the walk `Z` is positive. -/
def tauUp (ζ : ℕ → Step) : ℕ∞ := ⨅ n : {n : ℕ // 0 < (ZwalkN ζ n).1}, ((n : ℕ) : ℕ∞)

/-- `sup_{k < τ} R(k)^+`. -/
def urMax (ζ : ℕ → Step) : ℕ∞ :=
  ⨆ k : {k : ℕ // (k : ℕ∞) < tauUp ζ}, (((ZwalkN ζ k).2).toNat : ℕ∞)

/-- `τ + UR`. -/
def Nbound (ζ : ℕ → Step) : ℕ∞ := tauUp ζ + urMax ζ

theorem le_tauUp_iff (ζ : ℕ → Step) (t : ℕ) :
    (t : ℕ∞) ≤ tauUp ζ ↔ ∀ n < t, (ZwalkN ζ n).1 ≤ 0 := by
  unfold tauUp
  rw [le_iInf_iff]
  constructor
  · intro h n hn
    by_contra hc
    have := h ⟨n, not_le.1 hc⟩
    simp only [Nat.cast_le] at this
    omega
  · intro h ⟨n, hn⟩
    simp only [Nat.cast_le]
    by_contra hc
    exact absurd (h n (by omega)) (not_le.2 hn)

theorem tauUp_pos (ζ : ℕ → Step) : (1 : ℕ∞) ≤ tauUp ζ := by
  have := (le_tauUp_iff ζ 1).2 (fun n hn => by
    obtain rfl : n = 0 := by omega
    simp [ZwalkN])
  exact_mod_cast this

/-- `P(τ ≥ t) = negProb (t - 1)`. -/
theorem lawN_tauUp_ge (V : Weights) (t : ℕ) (ht : 1 ≤ t) :
    (V.lawN {ζ | (t : ℕ∞) ≤ tauUp ζ}).toReal = negProb (V.nu.map Lstep) (t - 1) := by
  have hset : {ζ : ℕ → Step | (t : ℕ∞) ≤ tauUp ζ} = phiL ⁻¹' negEvent (t - 1) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, le_tauUp_iff, negEvent]
    constructor
    · intro h i hi1 hi2
      rw [walkSum_phiL]; exact h i (by omega)
    · intro h n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [ZwalkN]
      · rw [← walkSum_phiL]; exact h n hpos (by omega)
  rw [hset, negProb, Measure.real, ← Measure.map_apply measurable_phiL (measurableSet_negEvent _),
    map_lawN]

theorem tail_tauUp (V : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → (V.lawN {ζ | (t : ℕ∞) ≤ tauUp ζ}).toReal ≤ C / √t := by
  obtain ⟨C₁, hC₁, h₁⟩ := negProb_le (p := V.nu.map Lstep)
  refine ⟨max 1 (√2 * C₁), by positivity, fun t ht => ?_⟩
  rw [lawN_tauUp_ge V t ht]
  have ht0 : (0 : ℝ) < √t := Real.sqrt_pos.2 (by exact_mod_cast ht)
  rw [le_div_iff₀ ht0]
  rcases Nat.lt_or_ge 1 t with h2 | h2
  · have hb := h₁ (t - 1) (by omega)
    have hpos : (0 : ℝ) < √((t - 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < t - 1))
    have h3 : √(t : ℝ) ≤ √2 * √((t - 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : (2 : ℝ) ≤ t := by exact_mod_cast h2
      nlinarith
    rw [le_div_iff₀ hpos] at hb
    have hb0 := negProb_nonneg (p := V.nu.map Lstep) (t - 1)
    calc negProb (V.nu.map Lstep) (t - 1) * √(t : ℝ)
        ≤ negProb (V.nu.map Lstep) (t - 1) * (√2 * √((t - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hb0
      _ = √2 * (negProb (V.nu.map Lstep) (t - 1) * √((t - 1 : ℕ) : ℝ)) := by ring
      _ ≤ √2 * C₁ := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ ≤ _ := le_max_right _ _
  · obtain rfl : t = 1 := by omega
    have := negProb_le_one (p := V.nu.map Lstep) 0
    simp only [Nat.sub_self, Nat.cast_one, Real.sqrt_one, mul_one]
    exact (negProb_le_one 0).trans (le_max_left _ _)

/-- Kolmogorov's inequality for the second coordinate: with `m = ⌊n/2⌋`,
`P(∃ k ≤ m, |R(k)| ≥ m + 1) ≤ C n^{-1/2}`. -/
theorem tail_negR_max (V : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (V.lawN {ζ | ∃ k, k ≤ n / 2 ∧ ((n / 2 : ℕ) : ℝ) + 1 ≤ |((ZwalkN ζ k).2 : ℝ)|}).toReal ≤
        C / √n := by
  set q := V.nu.map negR with hq
  have hσ : 0 ≤ stepVar q := integral_nonneg fun a => sq_nonneg _
  refine ⟨2 * stepVar q + 1, by positivity, fun n hn => ?_⟩
  set m := n / 2 with hm
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hset : {ζ : ℕ → Step | ∃ k, k ≤ m ∧ (m : ℝ) + 1 ≤ |((ZwalkN ζ k).2 : ℝ)|} =
      phiNR ⁻¹' {ω | ∃ k, k ≤ m ∧ bigAt ((m : ℝ) + 1) k ω} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, bigAt, walkSum_phiNR, Int.cast_neg, abs_neg]
  rw [hset, ← Measure.map_apply measurable_phiNR (measurableSet_exists_big _ _),
    map_lawN_phiNR]
  have hk := kolmogorov_skipFree (q := q) hx m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : √(n : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc √(n : ℝ) ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq hn0.le
  have hsn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  have hm1 : (n : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    have : n ≤ 2 * (m + 1) := by omega
    exact_mod_cast this
  have hmx : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  set P := (iidLaw q).real {ω | ∃ k, k ≤ m ∧ bigAt ((m : ℝ) + 1) k ω} with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have h1 : P ≤ stepVar q / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hx]
    have : ((m : ℝ) + 1) ^ 2 * P ≤ m * stepVar q := hk
    nlinarith [mul_le_mul_of_nonneg_right hmx hσ, mul_nonneg hx.le hP0]
  have h2 : stepVar q / ((m : ℝ) + 1) ≤ 2 * stepVar q / n := by
    rw [div_le_div_iff₀ hx hn0]
    nlinarith [mul_le_mul_of_nonneg_left hm1 hσ]
  have h3 : 2 * stepVar q / n ≤ 2 * stepVar q / √n :=
    div_le_div_of_nonneg_left (by positivity) hsn0 hsn
  have h4 : 2 * stepVar q / √n ≤ (2 * stepVar q + 1) / √n :=
    div_le_div_of_nonneg_right (by linarith) hsn0.le
  exact h1.trans (h2.trans (h3.trans h4))

/-- The combinatorial inclusion: `n ≤ τ + UR` forces `τ ≥ ⌈n/2⌉` or a large value of `|R|` before time
`⌊n/2⌋`. -/
theorem Nbound_cases (ζ : ℕ → Step) (n : ℕ) (hn : 1 ≤ n) (h : (n : ℕ∞) ≤ Nbound ζ) :
    (((n + 1) / 2 : ℕ) : ℕ∞) ≤ tauUp ζ ∨
      ∃ k, k ≤ n / 2 ∧ ((n / 2 : ℕ) : ℝ) + 1 ≤ |((ZwalkN ζ k).2 : ℝ)| := by
  by_cases hA : (((n + 1) / 2 : ℕ) : ℕ∞) ≤ tauUp ζ
  · exact Or.inl hA
  · right
    have hlt : tauUp ζ < (((n + 1) / 2 : ℕ) : ℕ∞) := not_le.1 hA
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← ht] at hlt
    have htlt : t < (n + 1) / 2 := by exact_mod_cast hlt
    have key : ∃ k, k < t ∧ n - t ≤ ((ZwalkN ζ k).2).toNat := by
      by_contra hc
      push Not at hc
      have hur : urMax ζ ≤ ((n - t - 1 : ℕ) : ℕ∞) := by
        unfold urMax
        refine iSup_le fun ⟨k, hk⟩ => ?_
        rw [← ht] at hk
        have hk' : k < t := by exact_mod_cast hk
        have := hc k hk'
        simp only
        exact_mod_cast (by omega : ((ZwalkN ζ k).2).toNat ≤ n - t - 1)
      have : Nbound ζ ≤ ((t + (n - t - 1) : ℕ) : ℕ∞) := by
        unfold Nbound
        rw [← ht]
        push_cast at hur ⊢
        exact add_le_add le_rfl hur
      have h2 := h.trans this
      have h3 : n ≤ t + (n - t - 1) := by exact_mod_cast h2
      omega
    obtain ⟨k, hk, hkv⟩ := key
    refine ⟨k, by omega, ?_⟩
    have hxn : n / 2 + 1 ≤ n - t := by omega
    have hpos : 0 < ((ZwalkN ζ k).2).toNat := by omega
    have hge : n / 2 + 1 ≤ ((ZwalkN ζ k).2).toNat := hxn.trans hkv
    have hRk : 0 < (ZwalkN ζ k).2 := by
      by_contra hc
      rw [Int.toNat_of_nonpos (not_lt.1 hc)] at hpos
      exact lt_irrefl _ hpos
    have : ((n / 2 : ℕ) : ℤ) + 1 ≤ (ZwalkN ζ k).2 := by
      have := Int.toNat_of_nonneg hRk.le
      omega
    have h5 : ((n / 2 : ℕ) : ℝ) + 1 ≤ ((ZwalkN ζ k).2 : ℝ) := by
      have := (Int.cast_le (R := ℝ)).2 this
      push_cast at this
      exact this
    exact h5.trans (le_abs_self _)

/-- **Step 2b**: `P(τ + UR ≥ n) ≤ C n^{-1/2}` for the walk with step law `V.nu`. -/
theorem tail_Nbound (V : Weights) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (V.lawN {ζ | (n : ℕ∞) ≤ Nbound ζ}).toReal ≤ C / √n := by
  obtain ⟨C₁, hC₁, h₁⟩ := tail_tauUp V
  obtain ⟨C₂, hC₂, h₂⟩ := tail_negR_max V
  refine ⟨√2 * C₁ + C₂, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 hn0
  have hsub : {ζ : ℕ → Step | (n : ℕ∞) ≤ Nbound ζ} ⊆
      {ζ | (((n + 1) / 2 : ℕ) : ℕ∞) ≤ tauUp ζ} ∪
        {ζ | ∃ k, k ≤ n / 2 ∧ ((n / 2 : ℕ) : ℝ) + 1 ≤ |((ZwalkN ζ k).2 : ℝ)|} :=
    fun ζ hζ => Nbound_cases ζ n hn hζ
  have : IsProbabilityMeasure V.lawN := inferInstanceAs (IsProbabilityMeasure (iidLaw V.nu))
  have hu := (measureReal_mono (μ := V.lawN) hsub).trans (measureReal_union_le _ _)
  have ht1 : 1 ≤ (n + 1) / 2 := by omega
  have hA := h₁ ((n + 1) / 2) ht1
  have hB := h₂ n hn
  have hsq : √(n : ℝ) ≤ √2 * √(((n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have : n ≤ 2 * ((n + 1) / 2) := by omega
    have : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    exact this
  have hpos : (0 : ℝ) < √(((n + 1) / 2 : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < (n + 1) / 2))
  have hA' : (V.lawN {ζ | (((n + 1) / 2 : ℕ) : ℕ∞) ≤ tauUp ζ}).toReal ≤ √2 * C₁ / √n := by
    refine hA.trans ?_
    rw [div_le_div_iff₀ hpos hsn0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hC₁.le]
  rw [Measure.real] at hu
  calc (V.lawN {ζ | (n : ℕ∞) ≤ Nbound ζ}).toReal
      ≤ (V.lawN {ζ | (((n + 1) / 2 : ℕ) : ℕ∞) ≤ tauUp ζ}).toReal +
        (V.lawN {ζ | ∃ k, k ≤ n / 2 ∧ ((n / 2 : ℕ) : ℝ) + 1 ≤ |((ZwalkN ζ k).2 : ℝ)|}).toReal := hu
    _ ≤ √2 * C₁ / √n + C₂ / √n := add_le_add hA' hB
    _ = (√2 * C₁ + C₂) / √n := by ring

end BipolarUniversality.Lemma53
