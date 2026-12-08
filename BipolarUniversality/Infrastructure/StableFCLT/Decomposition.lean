module

public import BipolarUniversality.Infrastructure.StableFCLT.Basic

import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import Mathlib.Tactic.Positivity

/-!
# Stable FCLT: origin decomposition of the whole-line path (packet P6)

Ported from directed-distance-ust (author's project),
`DirectedUST/Infrastructure/LimitTheory/HeavyTail/Decomposition.lean`; changes: the exponent
`3/2` (resp. `2/3`) is replaced by `α` (resp. `1/α`), `halfPath`/`halfPathZero`/`scalingPathR`
take the index `α` explicitly, and the J1-distance lemmas live in `StableFCLT.Basic`.

The scaling path of the two-sided walk `S = twoSidedWalk ξ` equals the glue of the two rescaled
half-line paths of `ξ(· + 1)` and `-ξ(-(· + 1))`, up to the constant `(k+1)^{-1/α} ξ 0` on `t < 0`
(`glue_apply_sub_scalingPathR`); hence the local J1 distance is at most `(k+1)^{-1/α} |ξ 0|`
(`dist_scalingPathR_glue_le`).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- For `m ≥ 0`, `partialSumZ` is the plain sum of the first `m` terms. -/
theorem partialSumZ_of_nonneg {Ω : Type*} (ζ : ℕ → Ω → ℝ) (ω : Ω) {m : ℤ} (hm : 0 ≤ m) :
    partialSumZ ζ ω m = ∑ i ∈ Finset.range m.toNat, ζ i ω := by
  unfold partialSumZ
  split_ifs with h
  · rfl
  · have : m.toNat = 0 := by omega
    simp [this]

/-- The positive-side sum reindexed over `Ioc 0 n`. -/
theorem sum_range_succ_eq_Ioc {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∑ i ∈ Finset.range n, ξ ((i : ℤ) + 1) ω = ∑ j ∈ Finset.Ioc (0 : ℤ) (n : ℤ), ξ j ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Ioc 0 (n : ℤ)) := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The negative-side sum: `∑_{(-(n+1), 0]} ξ = ξ 0 + ∑_{i < n} ξ(-(i+1))`. -/
theorem sum_Ioc_neg_eq {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∑ j ∈ Finset.Ioc (-((n : ℤ) + 1)) 0, ξ j ω =
      ξ 0 ω + ∑ i ∈ Finset.range n, ξ (-((i : ℤ) + 1)) ω := by
  induction n with
  | zero =>
    have : Finset.Ioc (-(((0 : ℕ) : ℤ) + 1)) 0 = {0} := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; push_cast; omega
    rw [this]; simp
  | succ n ih =>
    have hs : Finset.Ioc (-(((n + 1 : ℕ) : ℤ) + 1)) 0 =
        insert (-((n : ℤ) + 1)) (Finset.Ioc (-((n : ℤ) + 1)) 0) := by
      ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    ring

/-- The left limit of a rescaled half-line partial-sum path at a positive time. -/
theorem halfPath_leftLim (α : ℝ) {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) {s : ℝ} (hs : 0 < s) :
    Function.leftLim (halfPath α ζ k ω).1 ⟨s, hs.le⟩ =
      (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) *
        partialSumZ ζ ω (⌈((k + 1 : ℕ) : ℝ) * s⌉ - 1) := by
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hceil : 1 ≤ ⌈K * s⌉ := by
    rw [Int.one_le_ceil_iff]; exact mul_pos hKpos hs
  set n : ℤ := ⌈K * s⌉ - 1 with hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℤ) ≤ n := by omega
    exact_mod_cast this
  have hnlt : (n : ℝ) < K * s := by
    have := Int.ceil_lt_add_one (K * s)
    have h2 := Int.lt_ceil.mp (show (n : ℤ) < ⌈K * s⌉ by omega)
    exact h2
  have hceil_le : K * s ≤ (n : ℝ) + 1 := by
    have := Int.le_ceil (K * s)
    have h3 : (⌈K * s⌉ : ℝ) = (n : ℝ) + 1 := by rw [hn]; push_cast; ring
    linarith
  let x : Set.Ici (0 : ℝ) := ⟨s, hs.le⟩
  let y : Set.Ici (0 : ℝ) := ⟨(n : ℝ) / K, div_nonneg hn0 hKpos.le⟩
  have hyx : y < x := by
    change (n : ℝ) / K < s
    rw [div_lt_iff₀ hKpos]; linarith
  have hne : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨y, hyx⟩
  have hev : ∀ᶠ u in 𝓝[<] x, (halfPath α ζ k ω).1 u =
      K ^ (-(1 / α)) * partialSumZ ζ ω n := by
    filter_upwards [Ioo_mem_nhdsLT hyx] with u hu
    have h1 : (n : ℝ) / K < (u : ℝ) := hu.1
    have h2 : (u : ℝ) < s := hu.2
    have h1' : (n : ℝ) < K * u := by rw [div_lt_iff₀ hKpos] at h1; linarith
    have h2' : K * u < K * s := mul_lt_mul_of_pos_left h2 hKpos
    have hfl : ⌊K * (u : ℝ)⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor
      · exact h1'.le
      · linarith
    change K ^ (-(1 / α)) * partialSumZ ζ ω ⌊K * (u : ℝ)⌋ = _
    rw [hfl]
  have ht : Tendsto (halfPath α ζ k ω).1 (𝓝[<] x) (𝓝 (K ^ (-(1 / α)) * partialSumZ ζ ω n)) :=
    tendsto_const_nhds.congr' (hev.mono fun u hu => hu.symm)
  exact leftLim_eq_of_tendsto ht

/-- Pointwise form of the origin decomposition: on `t ≥ 0` the glued path and the scaling path
agree, and on `t < 0` the glued path exceeds the scaling path by exactly
`(k+1)^{-1/α} ξ 0` (the left-limit reversal of the negative half carries one extra term). -/
theorem glue_apply_sub_scalingPathR (α : ℝ) {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (k : ℕ) (t : ℝ) :
    (wholeLineGlueZero (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω)).1 t -
      (scalingPathR α (fun j => twoSidedWalk ξ j ω) k).1 t =
    if 0 ≤ t then 0 else (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * ξ 0 ω := by
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hdef : (wholeLineGlueZero (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω)).1 t =
      wholeLineGlue (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 t := rfl
  rw [hdef]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have := wholeLineGlue_nonnegative (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 ⟨t, ht⟩
    rw [show wholeLineGlue _ _ _ _ t = _ from this]
    have hfl : 0 ≤ ⌊K * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hKpos.le ht)
    change K ^ (-(1 / α)) * partialSumZ _ ω ⌊K * t⌋ - K ^ (-(1 / α)) * twoSidedWalk ξ ⌊K * t⌋ ω = 0
    rw [partialSumZ_of_nonneg _ _ hfl, sub_eq_zero]
    congr 1
    unfold twoSidedWalk
    simp only [hfl, ↓reduceIte]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hfl
    rw [hm]
    simpa using sum_range_succ_eq_Ioc ξ ω m
  · simp only [ht, ↓reduceIte]
    push Not at ht
    have := wholeLineGlue_negative (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).1
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1
        (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω).2
        (halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).2 ht
    rw [this]
    have hs : 0 < -t := neg_pos.mpr ht
    have hl := halfPath_leftLim α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω hs
    change Function.leftLim (halfPath α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω).1 ⟨-t, hs.le⟩ -
      K ^ (-(1 / α)) * twoSidedWalk ξ ⌊K * t⌋ ω = _
    rw [hl, show K * -t = -(K * t) by ring, Int.ceil_neg]
    have hlt : ⌊K * t⌋ < 0 := Int.floor_lt.mpr (by simpa using mul_neg_of_pos_of_neg hKpos ht)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊K * t⌋ = -((n : ℤ) + 1) := ⟨(-⌊K * t⌋ - 1).toNat, by omega⟩
    rw [hn]
    have h1 : (-(-((n : ℤ) + 1)) - 1) = (n : ℤ) := by ring
    rw [h1, partialSumZ_of_nonneg _ _ (Int.natCast_nonneg n)]
    unfold twoSidedWalk
    have hneg : ¬ (0 ≤ -((n : ℤ) + 1)) := by omega
    simp only [hneg, ↓reduceIte, Int.toNat_natCast]
    rw [sum_Ioc_neg_eq ξ ω n, Finset.sum_neg_distrib]
    ring

/-- The origin decomposition: the scaling path of the two-sided walk `S = twoSidedWalk ξ` is
within sup-distance `(k+1)^{-1/α} |ξ 0|` (hence within the local J1 distance) of the glue of the
two rescaled half-line paths of `ξ(· + 1)` and `-ξ(-(· + 1))`.  The negative half is read through
the left-limit reversal (AUTO-13), which introduces exactly one extra term `ξ 0` at the origin. -/
theorem dist_scalingPathR_glue_le (α : ℝ) {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    dist (wholeLineGlueZero (halfPathZero α (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero α (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω))
      (scalingPathR α (fun j => twoSidedWalk ξ j ω) k) ≤
      (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * |ξ 0 ω| := by
  refine dist_wholeLine_le_of_forall fun t => ?_
  rw [glue_apply_sub_scalingPathR α]
  have hK : 0 ≤ (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) := by positivity
  split_ifs
  · simp only [abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg hK]

end

end

end BipolarUniversality.StableFCLT
