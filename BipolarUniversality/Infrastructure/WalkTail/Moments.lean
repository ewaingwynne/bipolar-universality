module

public import BipolarBusemann.Infrastructure.Walk.Fluct.Wald
import Mathlib.Algebra.Order.Chebyshev

/-!
# Second and fourth moments of i.i.d. sums, and a lower bound for the first absolute moment

For a probability law `p` on `ℤ`, `f : ℤ → ℝ` centered and `pSum f n ω = ∑_{i<n} f (ω i)` on the i.i.d.
sequence `iidLaw p`:

* `integral_pSum_sq`: `E (pSum f n)^2 = n E f^2` (for `f` square integrable);
* `integral_pSum_four_le`: `E (pSum f n)^4 ≤ n B² v + 3 n² v²` for `|f| ≤ B`, `v = E f²`;
* `integral_abs_pSum_ge`: `E |pSum f n| ≥ √(n v) / 4` when `B² ≤ n v` (Paley–Zygmund type).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.WalkTail

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- The partial sum `∑_{i<n} f (ω i)`. -/
def pSum (f : ℤ → ℝ) (n : ℕ) (ω : ℕ → ℤ) : ℝ := ∑ i ∈ Finset.range n, f (ω i)

theorem pSum_succ (f : ℤ → ℝ) (n : ℕ) (ω : ℕ → ℤ) : pSum f (n + 1) ω = pSum f n ω + f (ω n) := by
  simp [pSum, Finset.sum_range_succ]

theorem pSum_zero (f : ℤ → ℝ) (ω : ℕ → ℤ) : pSum f 0 ω = 0 := by simp [pSum]

theorem measurable_pSum (f : ℤ → ℝ) (n : ℕ) : Measurable (pSum f n) :=
  Finset.measurable_sum _ fun i _ => (measurable_of_countable f).comp (measurable_pi_apply i)

theorem pSum_congr (f : ℤ → ℝ) (n : ℕ) {ω ω' : ℕ → ℤ} (h : ∀ i < n, ω i = ω' i) :
    pSum f n ω = pSum f n ω' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable {p : Measure ℤ} [IsProbabilityMeasure p] {f : ℤ → ℝ}

theorem integral_coord_comp (g : ℤ → ℝ) (j : ℕ) :
    ∫ ω, g (ω j) ∂(iidLaw p) = ∫ a, g a ∂p := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    this]

theorem integrable_coord_comp (hg : Integrable f p) (j : ℕ) :
    Integrable (fun ω : ℕ → ℤ => f (ω j)) (iidLaw p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).integrable_comp_of_integrable (g := f) hg

theorem integrable_pSum (hf : Integrable f p) (n : ℕ) : Integrable (pSum f n) (iidLaw p) :=
  integrable_finsetSum _ fun i _ => integrable_coord_comp hf i

theorem integral_pSum (hf : Integrable f p) (h0 : ∫ a, f a ∂p = 0) (n : ℕ) :
    ∫ ω, pSum f n ω ∂(iidLaw p) = 0 := by
  unfold pSum
  rw [integral_finsetSum _ fun i _ => integrable_coord_comp hf i]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_coord_comp, h0]

theorem integrable_pSum_sq (hf2 : Integrable (fun a => f a ^ 2) p) (n : ℕ) :
    Integrable (fun ω => pSum f n ω ^ 2) (iidLaw p) := by
  have hI : Integrable (fun ω : ℕ → ℤ => (n : ℝ) * ∑ i ∈ Finset.range n, f (ω i) ^ 2) (iidLaw p) :=
    (integrable_finsetSum _ fun i _ => integrable_coord_comp hf2 i).const_mul _
  refine hI.mono' ((measurable_pSum f n).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pSum, norm_pow, Real.norm_eq_abs, sq_abs]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => f (ω i))

/-- `E (∑_{i<n} f (ω i))² = n E f²` for centered square-integrable `f`. -/
theorem integral_pSum_sq (hf : Integrable f p) (hf2 : Integrable (fun a => f a ^ 2) p)
    (h0 : ∫ a, f a ∂p = 0) (n : ℕ) :
    ∫ ω, pSum f n ω ^ 2 ∂(iidLaw p) = n * ∫ a, f a ^ 2 ∂p := by
  induction n with
  | zero => simp [pSum_zero]
  | succ n ih =>
    have hT2 := integrable_pSum_sq hf2 n
    have hX2 := integrable_coord_comp hf2 n
    have hTX : Integrable (fun ω => pSum f n ω * f (ω n)) (iidLaw p) := by
      refine ((hT2.add hX2).div_const 2).mono'
        ((measurable_pSum f n).mul ((measurable_of_countable f).comp (measurable_pi_apply n))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_mul]
      nlinarith [sq_nonneg (|pSum f n ω| - |f (ω n)|), sq_abs (pSum f n ω), sq_abs (f (ω n))]
    have hcross : ∫ ω, pSum f n ω * f (ω n) ∂(iidLaw p) = 0 := by
      rw [integral_depsBelow_mul n (fun ω ω' h => pSum_congr f n h) f, integral_pSum hf h0, zero_mul]
    have e : ∀ ω, pSum f (n + 1) ω ^ 2 =
        pSum f n ω ^ 2 + 2 * (pSum f n ω * f (ω n)) + f (ω n) ^ 2 := fun ω => by
      rw [pSum_succ]; ring
    simp_rw [e]
    have a1 := integral_add (μ := iidLaw p) (hT2.add (hTX.const_mul 2)) hX2
    have a2 := integral_add (μ := iidLaw p) hT2 (hTX.const_mul 2)
    simp only [Pi.add_apply] at a1 a2
    rw [a1, a2, integral_const_mul, hcross, ih, integral_coord_comp (fun a => f a ^ 2)]
    push_cast; ring

theorem integrable_of_bdd {g : (ℕ → ℤ) → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ ω, |g ω| ≤ K) :
    Integrable g (iidLaw p) :=
  Integrable.of_bound hg.aestronglyMeasurable K (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hK ω)

section Four

variable {B : ℝ} (hB : ∀ a, |f a| ≤ B)

include hB in
theorem abs_pSum_le (n : ℕ) (ω : ℕ → ℤ) : |pSum f n ω| ≤ n * B := by
  unfold pSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range n, |f (ω i)| ≤ ∑ i ∈ Finset.range n, B := Finset.sum_le_sum fun i _ => hB _
    _ = n * B := by simp

include hB in
theorem integrable_f_of_bdd : Integrable f p :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hB a)

include hB in
theorem integrable_f_pow_of_bdd (k : ℕ) : Integrable (fun a => f a ^ k) p :=
  Integrable.of_bound ((measurable_of_countable f).pow_const k).aestronglyMeasurable (B ^ k)
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB a) k)

include hB in
/-- `E (∑ f)^4 ≤ n B² v + 3 n² v²`. -/
theorem integral_pSum_four_le (h0 : ∫ a, f a ∂p = 0) (n : ℕ) :
    ∫ ω, pSum f n ω ^ 4 ∂(iidLaw p) ≤
      n * (B ^ 2 * ∫ a, f a ^ 2 ∂p) + 3 * (n : ℝ) ^ 2 * (∫ a, f a ^ 2 ∂p) ^ 2 := by
  have hf := integrable_f_of_bdd (p := p) hB
  have hf2 := integrable_f_pow_of_bdd (p := p) hB 2
  have hv0 : 0 ≤ ∫ a, f a ^ 2 ∂p := integral_nonneg fun a => sq_nonneg _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set v := ∫ a, f a ^ 2 ∂p with hv
  have key : ∀ n : ℕ, ∫ ω, pSum f n ω ^ 4 ∂(iidLaw p) ≤
      n * (B ^ 2 * v) + 3 * (n : ℝ) * (n - 1) * v ^ 2 := by
    intro n
    induction n with
    | zero => simp [pSum_zero]
    | succ n ih =>
      have mT : Measurable (pSum f n) := measurable_pSum f n
      have mX : Measurable (fun ω : ℕ → ℤ => f (ω n)) :=
        (measurable_of_countable f).comp (measurable_pi_apply n)
      have bT : ∀ ω, |pSum f n ω| ≤ n * B := abs_pSum_le hB n
      have bX : ∀ ω : ℕ → ℤ, |f (ω n)| ≤ B := fun ω => hB _
      have i1 : Integrable (fun ω => pSum f n ω ^ 4) (iidLaw p) :=
        integrable_of_bdd (mT.pow_const 4) (K := (n * B) ^ 4) fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bT ω) 4
      have i2 : Integrable (fun ω => pSum f n ω ^ 3 * f (ω n)) (iidLaw p) :=
        integrable_of_bdd ((mT.pow_const 3).mul mX) (K := (n * B) ^ 3 * B) fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (bT ω) 3) (bX ω) (abs_nonneg _) (by positivity)
      have i3 : Integrable (fun ω => pSum f n ω ^ 2 * f (ω n) ^ 2) (iidLaw p) :=
        integrable_of_bdd ((mT.pow_const 2).mul (mX.pow_const 2)) (K := (n * B) ^ 2 * B ^ 2) fun ω => by
          rw [abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (bT ω) 2)
            (pow_le_pow_left₀ (abs_nonneg _) (bX ω) 2) (by positivity) (by positivity)
      have i4 : Integrable (fun ω => pSum f n ω * f (ω n) ^ 3) (iidLaw p) :=
        integrable_of_bdd (mT.mul (mX.pow_const 3)) (K := (n * B) * B ^ 3) fun ω => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (bT ω) (pow_le_pow_left₀ (abs_nonneg _) (bX ω) 3) (by positivity) (by positivity)
      have i5 : Integrable (fun ω : ℕ → ℤ => f (ω n) ^ 4) (iidLaw p) :=
        integrable_coord_comp (integrable_f_pow_of_bdd (p := p) hB 4) n
      have c2 : ∫ ω, pSum f n ω ^ 3 * f (ω n) ∂(iidLaw p) = 0 := by
        rw [integral_depsBelow_mul n (f := fun ω => pSum f n ω ^ 3) (fun ω ω' h => by
          simp only [pSum_congr f n h]) f, h0, mul_zero]
      have c3 : ∫ ω, pSum f n ω ^ 2 * f (ω n) ^ 2 ∂(iidLaw p) = n * v * v := by
        rw [integral_depsBelow_mul n (f := fun ω => pSum f n ω ^ 2) (fun ω ω' h => by
          simp only [pSum_congr f n h]) (fun a => f a ^ 2), integral_pSum_sq hf hf2 h0]
      have c4 : ∫ ω, pSum f n ω * f (ω n) ^ 3 ∂(iidLaw p) = 0 := by
        rw [integral_depsBelow_mul n (f := pSum f n) (fun ω ω' h => pSum_congr f n h) (fun a => f a ^ 3),
          integral_pSum hf h0, zero_mul]
      have c5 : ∫ ω : ℕ → ℤ, f (ω n) ^ 4 ∂(iidLaw p) ≤ B ^ 2 * v := by
        rw [integral_coord_comp (fun a => f a ^ 4), hv, ← integral_const_mul]
        refine integral_mono (integrable_f_pow_of_bdd (p := p) hB 4) (hf2.const_mul _) fun a => ?_
        have : f a ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB a) 2
        calc f a ^ 4 = f a ^ 2 * f a ^ 2 := by ring
          _ ≤ B ^ 2 * f a ^ 2 := by nlinarith [sq_nonneg (f a)]
      have e : ∀ ω, pSum f (n + 1) ω ^ 4 = pSum f n ω ^ 4 + 4 * (pSum f n ω ^ 3 * f (ω n)) +
          6 * (pSum f n ω ^ 2 * f (ω n) ^ 2) + 4 * (pSum f n ω * f (ω n) ^ 3) + f (ω n) ^ 4 :=
        fun ω => by rw [pSum_succ]; ring
      simp_rw [e]
      have a1 := integral_add (μ := iidLaw p)
        ((((i1.add (i2.const_mul 4)).add (i3.const_mul 6))).add (i4.const_mul 4)) i5
      have a2 := integral_add (μ := iidLaw p)
        (((i1.add (i2.const_mul 4)).add (i3.const_mul 6))) (i4.const_mul 4)
      have a3 := integral_add (μ := iidLaw p) (i1.add (i2.const_mul 4)) (i3.const_mul 6)
      have a4 := integral_add (μ := iidLaw p) i1 (i2.const_mul 4)
      simp only [Pi.add_apply] at a1 a2 a3 a4
      rw [a1, a2, a3, a4, integral_const_mul, integral_const_mul, integral_const_mul, c2, c3, c4]
      push_cast
      nlinarith [ih, c5]
  refine (key n).trans ?_
  have : (3 : ℝ) * n * (n - 1) * v ^ 2 ≤ 3 * (n : ℝ) ^ 2 * v ^ 2 := by
    have : (0 : ℝ) ≤ v ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (n : ℝ)]
  linarith

end Four

/-- Pointwise: `t² ≤ 2K|t| + t⁴ / (8 K²)` for `K > 0`. -/
theorem sq_le_aux {K : ℝ} (hK : 0 < K) (t : ℝ) : t ^ 2 ≤ 2 * K * |t| + t ^ 4 / (8 * K ^ 2) := by
  set y := |t| / K with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : y ^ 2 ≤ 2 * y + y ^ 4 / 8 := by
    have : 0 ≤ y * (y ^ 3 - 8 * y + 16) := by
      refine mul_nonneg hy0 ?_
      nlinarith [sq_nonneg (y - 2), sq_nonneg (y + 2), sq_nonneg (y ^ 2 - 4), mul_nonneg hy0 (sq_nonneg (y - 2))]
    nlinarith
  have ht : |t| = K * y := by rw [hy]; field_simp
  have h2 : t ^ 2 = K ^ 2 * y ^ 2 := by rw [← sq_abs, ht]; ring
  have h3 : t ^ 4 = K ^ 4 * y ^ 4 := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this, h2]; ring
  rw [h2, h3, ht]
  have hK2 : 0 < K ^ 2 := by positivity
  have : K ^ 4 * y ^ 4 / (8 * K ^ 2) = K ^ 2 * (y ^ 4 / 8) := by field_simp
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left h1 hK2.le]

/-- The Paley–Zygmund type lower bound `E |∑ f| ≥ √(n v) / 4` when `B² ≤ n v`. -/
theorem integral_abs_pSum_ge {B : ℝ} (hB : ∀ a, |f a| ≤ B) (h0 : ∫ a, f a ∂p = 0) (n : ℕ)
    (hn1 : 1 ≤ n) (hv : 0 < ∫ a, f a ^ 2 ∂p) (hn : B ^ 2 ≤ n * ∫ a, f a ^ 2 ∂p) :
    √(n * ∫ a, f a ^ 2 ∂p) / 4 ≤ ∫ ω, |pSum f n ω| ∂(iidLaw p) := by
  have hf := integrable_f_of_bdd (p := p) hB
  have hf2 := integrable_f_pow_of_bdd (p := p) hB 2
  set v := ∫ a, f a ^ 2 ∂p with hvdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set K := √(n * v) with hKdef
  have hnv : 0 < (n : ℝ) * v := mul_pos hn0 hv
  have hK : 0 < K := Real.sqrt_pos.2 hnv
  have hK2 : K ^ 2 = n * v := Real.sq_sqrt hnv.le
  have mT : Measurable (pSum f n) := measurable_pSum f n
  have bT := abs_pSum_le hB n
  have i2 := integrable_pSum_sq hf2 n
  have i1 : Integrable (fun ω => |pSum f n ω|) (iidLaw p) :=
    integrable_of_bdd (continuous_abs.measurable.comp mT) (K := n * B) fun ω => by rw [abs_abs]; exact bT ω
  have i4 : Integrable (fun ω => pSum f n ω ^ 4 / (8 * K ^ 2)) (iidLaw p) :=
    (integrable_of_bdd (mT.pow_const 4) (K := (n * B) ^ 4) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bT ω) 4).div_const _
  have hint := integral_mono i2 ((i1.const_mul (2 * K)).add i4) fun ω => sq_le_aux hK (pSum f n ω)
  have a1 := integral_add (μ := iidLaw p) (i1.const_mul (2 * K)) i4
  simp only [Pi.add_apply] at hint
  rw [a1, integral_const_mul, integral_div, integral_pSum_sq hf hf2 h0] at hint
  have h4 := integral_pSum_four_le (p := p) hB h0 n
  have hnv' : (n : ℝ) * (B ^ 2 * v) ≤ (K ^ 2) ^ 2 := by
    rw [hK2]; nlinarith [mul_le_mul_of_nonneg_left hn hnv.le]
  have h4' : ∫ ω, pSum f n ω ^ 4 ∂(iidLaw p) ≤ 4 * K ^ 4 := by
    have : 3 * (n : ℝ) ^ 2 * v ^ 2 = 3 * (K ^ 2) ^ 2 := by rw [hK2]; ring
    nlinarith
  have hK8 : 0 < 8 * K ^ 2 := by positivity
  have h5 : (∫ ω, pSum f n ω ^ 4 ∂(iidLaw p)) / (8 * K ^ 2) ≤ K ^ 2 / 2 := by
    rw [div_le_iff₀ hK8]; nlinarith [pow_pos hK 4]
  rw [← hK2] at hint
  have : K ^ 2 / 2 ≤ 2 * K * ∫ ω, |pSum f n ω| ∂(iidLaw p) := by linarith
  have : K / 4 ≤ ∫ ω, |pSum f n ω| ∂(iidLaw p) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hK]
  exact this

end BipolarUniversality.WalkTail
