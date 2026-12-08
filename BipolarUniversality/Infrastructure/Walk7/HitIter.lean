module

public import Mathlib
public import BipolarUniversality.Infrastructure.Walk7.IterTail
public import BipolarBusemann.Infrastructure.Walk.Fluct.Persistence
public import BipolarUniversality.Internal.Sec7Base.Stopping

/-!
# Hitting times of an upward skip-free path are iterates of the first hitting time of `1`

For a path `ω : ℕ → ℤ` with all steps `≤ 1` and `r ≥ 1`,
`hitEq r ω = iterTime (hitEq 1) r ω` (`iterTime_hitEq_one`), where `hitEq r` is the first `n ≥ 1` with
`walkSum n ω = r`.

API: `hitEq_eq_top_iff`, `first_ge`, `iterTime_hitEq_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BipolarUniversality.Walk7

open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarUniversality.Sec7Base

theorem hitEq_eq_top_iff (r : ℕ) (ω : ℕ → ℤ) :
    hitEq r ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → walkSum n ω ≠ (r : ℤ) := by
  constructor
  · intro h n hn hw
    have : hitEq r ω ≤ n := iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ walkSum n ω = (r : ℤ)}) =>
          (n : ℕ∞)) n ⟨hn, hw⟩
    rw [h] at this
    exact absurd this (not_le.2 (ENat.natCast_lt_top n))
  · intro h
    unfold hitEq
    exact iInf₂_eq_top.mpr fun n hn => absurd hn.2 (h n hn.1)

/-- The first time an upward skip-free path is `≥ r` it equals `r`. -/
theorem first_ge {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) {r : ℕ} (hr : 1 ≤ r) {k : ℕ}
    (hk : (r : ℤ) ≤ walkSum k ω) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ walkSum j ω = (r : ℤ) ∧ ∀ i < j, walkSum i ω < (r : ℤ) := by
  classical
  have hex : ∃ j : ℕ, (r : ℤ) ≤ walkSum j ω := ⟨k, hk⟩
  set j := Nat.find hex with hj
  have hjs : (r : ℤ) ≤ walkSum j ω := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hk
  have hmin : ∀ i < j, walkSum i ω < (r : ℤ) := fun i hi => not_le.1 (Nat.find_min hex hi)
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this] at hjs
    simp at hjs; omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := hmin i (by omega)
  have h2 : walkSum j ω = walkSum i ω + ω i := by rw [hi, walkSum_succ]
  have h3 := hω i
  refine ⟨j, hj1, hjk, by omega, hmin⟩

theorem lt_of_hit {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) {r : ℕ} (hr : 1 ≤ r) {n : ℕ}
    (h : hitEq r ω = (n : ℕ∞)) : ∀ i < n, walkSum i ω < (r : ℤ) := by
  rw [hitEq_eq_coe_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  intro i hi
  by_contra hc
  obtain ⟨j, hj1, hji, hjr, -⟩ := first_ge hω hr (not_lt.1 hc)
  exact h3 j hj1 (by omega) hjr

theorem iterTime_hitEq_one {ω : ℕ → ℤ} (hω : ∀ i, ω i ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    iterTime (hitEq 1) r ω = hitEq r ω := by
  induction r, hr using Nat.le_induction with
  | base => exact iterTime_one _ _
  | succ r hr ih =>
    rw [iterTime_succ, ih]
    by_cases htop : hitEq r ω = ⊤
    · rw [htop]
      simp only [top_add]
      symm
      rw [hitEq_eq_top_iff] at htop ⊢
      intro k hk hw
      obtain ⟨j, hj1, -, hjr, -⟩ := first_ge hω hr (k := k) (by push_cast at hw ⊢; omega)
      exact htop j hj1 hjr
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      have hn' : hitEq r ω = (n : ℕ∞) := hn.symm
      have hlt := lt_of_hit hω hr hn'
      have hn2 := (hitEq_eq_coe_iff r ω n).1 hn'
      rw [← hn]
      simp only [ENat.toNat_natCast]
      have hle : ∀ i ≤ n, walkSum i ω ≤ (r : ℤ) := fun i hi => by
        rcases hi.eq_or_lt with rfl | h
        · exact hn2.2.1.le
        · exact (hlt i h).le
      by_cases htop2 : hitEq 1 (shiftN n ω) = ⊤
      · rw [htop2]
        simp only [add_top]
        symm
        rw [hitEq_eq_top_iff] at htop2 ⊢
        intro k hk hw
        have hkn : n < k := by
          by_contra hc
          have := hle k (not_lt.1 hc)
          push_cast at hw; omega
        have hs := walkSum_add_shift n (k - n) ω
        rw [show n + (k - n) = k by omega, hn2.2.1] at hs
        exact htop2 (k - n) (by omega) (by push_cast at hw ⊢; omega)
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop2
        have hm2 := (hitEq_eq_coe_iff 1 (shiftN n ω) m).1 hm.symm
        rw [← hm, ← Nat.cast_add, eq_comm, hitEq_eq_coe_iff]
        refine ⟨by omega, ?_, ?_⟩
        · have hs := walkSum_add_shift n m ω
          rw [hn2.2.1, hm2.2.1] at hs
          push_cast; omega
        · intro j hj1 hj2 hj3
          by_cases hjn : j ≤ n
          · have := hle j hjn
            push_cast at hj3; omega
          · have hs := walkSum_add_shift n (j - n) ω
            rw [show n + (j - n) = j by omega, hn2.2.1] at hs
            exact hm2.2.2 (j - n) (by omega) (by omega) (by push_cast at hj3; omega)

end BipolarUniversality.Walk7
