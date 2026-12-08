module

public import Mathlib
public import BipolarUniversality.Infrastructure.Walk7.HitIter
public import BipolarUniversality.Infrastructure.Walk7.Tight
public import BipolarUniversality.Infrastructure.WalkTail.Persistence
public import BipolarUniversality.Infrastructure.WalkTail.Kolmogorov

/-!
# Ladder-epoch and hitting-time estimates for an upward skip-free centred walk (I1, I2 of the §7 design)

Let `p` be a `SkipFreeStepLaw` (steps `≤ 1`, centred, finite variance, `p {1} > 0`) and
`S_n = walkSum n ω` the walk on `iidLaw p`.  Two families of times:

* `ladderTime m ω` = the `m`-th strict descending ladder epoch (`T_m` of (7.1) for `p = ν.map Lstep`);
* `hitEq r ω` = the first `n ≥ 1` with `S_n = r` (`τ_r` of the paper for `p = ν.map (-Rstep)`).

API (all for `[SkipFreeStepLaw p]`, real measure `(iidLaw p).real`).

* `exists_ladderTime_tail`, `exists_hitEq_tail`:
  `∃ C > 0, ∀ m ≥ 0 (resp. r ≥ 1), ∀ n ≥ 1, P(n < τ_m) ≤ C m / √n`   (I1: `P(τ_{-m} > n) ≤ C m n^{-1/2}`).
* `ladderTime_lower_le`, `hitEq_lower_le`: `P(τ_m ≤ n) ≤ n σ² / m²` (`m ≥ 1`).
* `kolmogorov_sqrt`: `P(∃ k ≤ n, a √n ≤ |S_k|) ≤ σ² / a²` (I2, Kolmogorov/Doob maximal bound).
* `ladderTime_tight_upper`, `hitEq_tight_upper`: `∀ ε ∃ A ≥ 1 ∀ r ≥ 1, P(⌊A r²⌋ < τ_r) ≤ ε`.
* `ladderTime_tight_lower`, `hitEq_tight_lower`: `∀ ε ∃ a ∈ (0,1] ∀ r ≥ 1, P(τ_r ≤ ⌊a r²⌋) ≤ ε`.
* `ladderTime_tight`, `hitEq_tight`: both jointly (`1 - ε ≤ P(⌊A⁻¹ r²⌋ < τ_r ∧ τ_r ≤ ⌊A r²⌋)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.Walk7

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarUniversality.WalkTail BipolarUniversality.Sec7Base

variable {p : Measure ℤ} [h : SkipFreeStepLaw p]

/-- `P(first ladder epoch > t) ≤ C0 / √t`, `t ≥ 1`. -/
theorem negTime_tail (t : ℕ) (ht : 1 ≤ t) :
    (iidLaw p).real {ω | (t : ℕ∞) < negTime ω} ≤ persistConst p / √t := by
  refine (real_measure_lt_negTime_le t).trans ?_
  have h0 : 0 < persistConst p := persistConst_pos
  apply div_le_div_of_nonneg_left h0.le (Real.sqrt_pos.2 (by exact_mod_cast ht))
  exact Real.sqrt_le_sqrt (by linarith)

theorem exists_ladderTime_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ n : ℕ, 1 ≤ n →
      (iidLaw p).real {ω | (n : ℕ∞) < ladderTime m ω} ≤ C * m / √n := by
  have h0 : 0 < persistConst p := persistConst_pos
  refine ⟨3 * persistConst p + 1, by positivity, fun m n hn => ?_⟩
  exact iterTime_tail_le p isCoordStoppingTime_negTime ae_negTime_ne_top h0.le
    (fun t ht => negTime_tail t ht) m hn

/-- a.s. finiteness from a `t^{-1/2}` tail bound. -/
theorem ae_ne_top_of_tail {T : (ℕ → ℤ) → ℕ∞} {C : ℝ}
    (htail : ∀ t : ℕ, 1 ≤ t → (iidLaw p).real {ω | (t : ℕ∞) < T ω} ≤ C / √t) :
    ∀ᵐ ω ∂(iidLaw p), T ω ≠ ⊤ := by
  have hle : ∀ t : ℕ, 1 ≤ t → (iidLaw p).real {ω | T ω = ⊤} ≤ C / √t := by
    intro t ht
    refine le_trans (measureReal_mono ?_) (htail t ht)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]; exact ENat.natCast_lt_top t
  have htl : Filter.Tendsto (fun t : ℕ => C / √(t : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : (iidLaw p).real {ω | T ω = ⊤} ≤ 0 :=
    ge_of_tendsto htl (Filter.eventually_atTop.2 ⟨1, fun t ht => hle t ht⟩)
  have h1 : iidLaw p {ω | T ω = ⊤} = 0 := by
    have := measureReal_eq_zero_iff (μ := iidLaw p) (s := {ω | T ω = ⊤})
    exact (this.1 (le_antisymm h0 measureReal_nonneg))
  rw [ae_iff]; simpa using h1

theorem ae_forall_le_one' : ∀ᵐ ω ∂(iidLaw p), ∀ i, ω i ≤ 1 := ae_forall_le_one

/-- Tail of the first hitting time of `1`: `P(hitEq 1 > t) ≤ negProb p t`. -/
theorem hitEq_one_tail (t : ℕ) :
    (iidLaw p).real {ω | (t : ℕ∞) < hitEq 1 ω} ≤ negProb p t := by
  unfold negProb
  have hsub : ∀ᵐ ω ∂(iidLaw p), ω ∈ {ω | (t : ℕ∞) < hitEq 1 ω} → ω ∈ negEvent t := by
    filter_upwards [ae_forall_le_one' (p := p)] with ω hω hmem i hi1 hit
    by_contra hc
    have hpos : (1 : ℤ) ≤ walkSum i ω := by omega
    obtain ⟨j, hj1, hji, hjr, -⟩ := first_ge hω (r := 1) le_rfl hpos
    have : hitEq 1 ω ≤ j := iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ walkSum n ω = ((1 : ℕ) : ℤ)}) =>
          (n : ℕ∞)) j ⟨hj1, by simpa using hjr⟩
    have h2 : (t : ℕ∞) < j := lt_of_lt_of_le hmem this
    have : t < j := by exact_mod_cast h2
    omega
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

theorem exists_hitEq_one_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → (iidLaw p).real {ω | (t : ℕ∞) < hitEq 1 ω} ≤ C / √t := by
  obtain ⟨C, hC, hb⟩ := negProb_le (p := p)
  exact ⟨C, hC, fun t ht => (hitEq_one_tail t).trans (hb t ht)⟩

theorem exists_hitEq_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 1 ≤ n →
      (iidLaw p).real {ω | (n : ℕ∞) < hitEq r ω} ≤ C * r / √n := by
  obtain ⟨C, hC, hb⟩ := exists_hitEq_one_tail (p := p)
  refine ⟨3 * C + 1, by positivity, fun r hr n hn => ?_⟩
  have hfin := ae_ne_top_of_tail (p := p) hb
  have := iterTime_tail_le p (isCoordStoppingTime_hitEq 1) hfin hC.le hb r hn
  refine le_trans (le_of_eq ?_) this
  refine measureReal_congr ?_
  filter_upwards [ae_forall_le_one' (p := p)] with ω hω
  apply propext
  show ((n : ℕ∞) < hitEq r ω) ↔ ((n : ℕ∞) < iterTime (hitEq 1) r ω)
  rw [iterTime_hitEq_one hω r hr]

/-! ### Lower tails by Kolmogorov -/

theorem measurableSet_le_of_stopping {T : (ℕ → ℤ) → ℕ∞} (hT : IsCoordStoppingTime T) (n : ℕ) :
    MeasurableSet {ω | T ω ≤ (n : ℕ∞)} := by
  have : {ω | T ω ≤ (n : ℕ∞)} = ⋃ k ∈ Finset.range (n + 1), {ω | T ω = (k : ℕ∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro hω
      have hne : T ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hω
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      refine ⟨k, ?_, hk.symm⟩
      rw [← hk] at hω
      have : k ≤ n := by exact_mod_cast hω
      omega
    · rintro ⟨k, hk, hω⟩
      rw [hω]; exact_mod_cast (by omega : k ≤ n)
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ => hT.measurableSet_eq k

theorem hitEq_lower_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (iidLaw p).real {ω | hitEq r ω ≤ (n : ℕ∞)} ≤ n * stepVar p / (r : ℝ) ^ 2 := by
  have hx : (0 : ℝ) < r := by exact_mod_cast hr
  have hk := kolmogorov_skipFree (q := p) hx n
  rw [le_div_iff₀ (by positivity)]
  have hsub : (iidLaw p).real {ω | hitEq r ω ≤ (n : ℕ∞)} ≤
      (iidLaw p).real {ω | ∃ k, k ≤ n ∧ bigAt (r : ℝ) k ω} := by
    refine measureReal_mono ?_
    intro ω hω
    have hω' : hitEq r ω ≤ (n : ℕ∞) := hω
    have hne : hitEq r ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hω'
    obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.1 hne
    have hk2 := (hitEq_eq_coe_iff r ω k).1 hk'.symm
    have hkn : k ≤ n := by rw [← hk'] at hω'; exact_mod_cast hω'
    refine ⟨k, hkn, ?_⟩
    show (r : ℝ) ≤ |((walkSum k ω : ℤ) : ℝ)|
    rw [hk2.2.1]; simp
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsub hr2.le]

theorem ladderTime_lower_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (iidLaw p).real {ω | ladderTime m ω ≤ (n : ℕ∞)} ≤ n * stepVar p / (m : ℝ) ^ 2 := by
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have hk := kolmogorov_skipFree (q := p) hx n
  rw [le_div_iff₀ (by positivity)]
  have hae : ∀ᵐ ω ∂(iidLaw p), ω ∈ {ω | ladderTime m ω ≤ (n : ℕ∞)} →
      ω ∈ {ω | ∃ k, k ≤ n ∧ bigAt (m : ℝ) k ω} := by
    filter_upwards [ae_ladderTime_ne_top (p := p) m, ae_ladderHeight_ge (p := p)] with ω hfin hge hω
    have hω' : ladderTime m ω ≤ (n : ℕ∞) := hω
    obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.1 hfin
    have hkn : k ≤ n := by rw [← hk'] at hω'; exact_mod_cast hω'
    refine ⟨k, hkn, ?_⟩
    show (m : ℝ) ≤ |((walkSum k ω : ℤ) : ℝ)|
    have h1 := hge m
    have h2 : ladderHeight m ω = -walkSum k ω := by
      unfold ladderHeight; rw [← hk']; simp
    have h3 : (m : ℤ) ≤ |walkSum k ω| := by
      rw [h2] at h1
      exact h1.trans (by rw [← abs_neg]; exact le_abs_self _)
    exact_mod_cast h3
  have hsub : (iidLaw p).real {ω | ladderTime m ω ≤ (n : ℕ∞)} ≤
      (iidLaw p).real {ω | ∃ k, k ≤ n ∧ bigAt (m : ℝ) k ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  have hr2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsub hr2.le]

/-- **Kolmogorov / Doob maximal bound** at scale `√n`: `P(max_{k ≤ n} |S_k| ≥ a √n) ≤ σ² / a²`. -/
theorem kolmogorov_sqrt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    (iidLaw p).real {ω | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} ≤ stepVar p / a ^ 2 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hx : 0 < a * √(n : ℝ) := mul_pos ha hs
  have hk := kolmogorov_skipFree (q := p) hx n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (a * √(n : ℝ)) ^ 2 = a ^ 2 * n := by
    rw [mul_pow, Real.sq_sqrt hn'.le]
  rw [hsq] at hk
  rw [le_div_iff₀ (by positivity)]
  have : (iidLaw p).real {ω | ∃ k, k ≤ n ∧ a * √n ≤ |((walkSum k ω : ℤ) : ℝ)|} * (a ^ 2 * n) ≤
      n * stepVar p := by
    simpa [bigAt, mul_comm] using hk
  nlinarith

/-! ### Tightness of `τ_r / r²` -/

theorem exists_ladderTime_tight_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      (iidLaw p).real {ω | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < ladderTime r ω} ≤ ε := by
  obtain ⟨C, hC, hb⟩ := exists_ladderTime_tail (p := p)
  exact tight_upper (P := iidLaw p) hC.le (fun r _ n hn => hb r n hn) hε

theorem exists_hitEq_tight_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      (iidLaw p).real {ω | ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hitEq r ω} ≤ ε := by
  obtain ⟨C, hC, hb⟩ := exists_hitEq_tail (p := p)
  exact tight_upper (P := iidLaw p) hC.le hb hε

theorem exists_ladderTime_tight_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      (iidLaw p).real {ω | ladderTime r ω ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε := by
  have hK : 0 ≤ stepVar p := integral_nonneg fun _ => sq_nonneg _
  exact tight_lower (P := iidLaw p) hK (fun r hr n => ladderTime_lower_le hr n) hε

theorem exists_hitEq_tight_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      (iidLaw p).real {ω | hitEq r ω ≤ ((⌊a * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} ≤ ε := by
  have hK : 0 ≤ stepVar p := integral_nonneg fun _ => sq_nonneg _
  exact tight_lower (P := iidLaw p) hK (fun r hr n => hitEq_lower_le hr n) hε

theorem exists_ladderTime_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ (iidLaw p).real {ω | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < ladderTime r ω ∧
        ladderTime r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨C, hC, hb⟩ := exists_ladderTime_tail (p := p)
  have hK : 0 ≤ stepVar p := integral_nonneg fun _ => sq_nonneg _
  exact tight_two_sided (P := iidLaw p) hC.le hK
    (fun r n => measurableSet_le_of_stopping (isCoordStoppingTime_ladderTime r) n)
    (fun r _ n hn => hb r n hn) (fun r hr n => ladderTime_lower_le hr n) hε

theorem exists_hitEq_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ (iidLaw p).real {ω | ((⌊A⁻¹ * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞) < hitEq r ω ∧
        hitEq r ω ≤ ((⌊A * (r : ℝ) ^ 2⌋₊ : ℕ) : ℕ∞)} := by
  obtain ⟨C, hC, hb⟩ := exists_hitEq_tail (p := p)
  have hK : 0 ≤ stepVar p := integral_nonneg fun _ => sq_nonneg _
  exact tight_two_sided (P := iidLaw p) hC.le hK
    (fun r n => measurableSet_le_of_stopping (isCoordStoppingTime_hitEq r) n)
    hb (fun r hr n => hitEq_lower_le hr n) hε

end BipolarUniversality.Walk7
