module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cell
public import BipolarBusemann.Internal.Section4.Lemma43Final
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge

/-!
# The live-vertex index and the merge identities (7.14), (7.27) (packet S7-Z2, item 2)

The paper's `σ_0^{L,R}`, `σ_n^{L,R}` count boundary vertices; here the indexed vertices `x_k` skip the dead
vertices of the lower-left missing chain (P5 of the source audit), so every count is a *live* count and every
identity is stated through `xk`, `tauK`, [BGW26a, Lemma 4.3] (`Tk`, `eta` are the left/right ladder times).

Definitions (`ζ : ℕ → Step`, the cell is `M_{0,n} = stageN ζ n`, `ζ' = stepShift ζ n` is the walk seen
from time `n`, so `M_{n,∞}` is built from `ζ'`):

* `sigmaL0 ζ n = #{k ≥ 0 : τ_{-k} ≤ n}` (`lt_sigmaL0_iff`, `lt_sigmaL0_iff_xk`: `k < σ^L_0` iff `x_{-k}` is a
  vertex of the cell);
* `sigmaR0 ζ n = |LR|` (`sigmaR0_eq_ncard`: `= #{k ≥ 0 : τ_k ≤ n}`), `sigmaRn ζ n = 1 + |UR|`;
* `sigmaLn ζ n = #{j ≥ 0 : H'_j < |UL|}`, the number of live vertices of `M_{n,∞}` on the part of its left
  boundary shared with `UL` of the cell (`lt_sigmaLn_iff`).

Convention: `x_0 = λ_0^-`, `x_1 = λ_0^+`; `σ^L_0` counts `x_0, …, x_{-(σ-1)} = a_0` (so `σ^L_0 ≤ |LL| + 1`)
and `σ^L_n` counts `x^n_0, …, x^n_{-(σ-1)} = a_0` (so `σ^L_n ≤ |UL|`); the first index beyond the cell is
`-σ^L_0` resp. `-σ^L_n`, hence `k ≥ 0` in the identities below as in [BG25, (7.14)].  The right side
indexes `x_1, …, x_{|LR|}`; the first shared vertex is `x_{σ^R_0} = x^n_{σ^R_n}` (`k = 0`).

Main results.

* `left_merge_time`, `right_merge_time` (deterministic, `L`, resp. `R`, unbounded below): for all `k ≥ 0`
  `T_{σ^L_0 + k}(ζ) = n + T_{σ^L_n + k}(ζ')` and `τ_{σ^R_0 + k}(ζ) = n + τ_{σ^R_n + k}(ζ')`.
* `planeVtx_left_merge`, `planeVtx_right_merge` and their almost sure versions
  `ae_planeVtx_left_merge`, `ae_planeVtx_right_merge`: the vertices `x_{-(σ^L_0+k)}`, `x^n_{-(σ^L_n+k)}`
  (resp. `x_{σ^R_0+k}`, `x^n_{σ^R_n+k}`) exist and have the same image in the whole-plane map `M_{-∞,∞}`
  (`planeVtxOf`); this is (7.14) and its SDP twin (7.27).
* `sigma_le_of_bound`: `σ^L_0 ≤ K₁+1`, `σ^L_n ≤ 2K₁+1`, `σ^R_0 ≤ K₂+1`, `σ^R_n ≤ 2K₂+1` whenever
  `|L_j| ≤ K₁`, `|R_j| ≤ K₂` for `j ≤ n` (the bound `2 max |Z| + 1`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open MeasureTheory
open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The one-sided step sequence `ζ(n), ζ(n+1), …` (the walk observed from time `n`). -/
def stepShift (ζ : ℕ → Step) (n : ℕ) : ℕ → Step := fun i => ζ (n + i)

theorem ZwalkN_stepShift (ζ : ℕ → Step) (n t : ℕ) :
    ZwalkN (stepShift ζ n) t = ZwalkN ζ (n + t) - ZwalkN ζ n := by
  unfold ZwalkN stepShift
  rw [Finset.sum_range_add]
  abel

theorem Lw1_stepShift (ζ : ℕ → Step) (n t : ℕ) :
    Lw1 (stepShift ζ n) t = Lw1 ζ (n + t) - Lw1 ζ n := by
  simp only [Lw1, ZwalkN_stepShift, Prod.fst_sub]

theorem Rw2_stepShift (ζ : ℕ → Step) (n t : ℕ) :
    Rw2 (stepShift ζ n) t = Rw2 ζ (n + t) - Rw2 ζ n := by
  simp only [Rw2, ZwalkN_stepShift, Prod.snd_sub]

theorem stepShift_shiftSeq (ξ : ℤ → Step) (n : ℕ) :
    shiftSeq ξ (n : ℤ) = stepShift (shiftSeq ξ 0) n := by
  funext i
  simp only [shiftSeq, stepShift]
  congr 1
  push_cast
  ring

theorem hL_stepShift {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c) (n : ℕ) :
    ∀ c : ℤ, ∃ m, Lw1 (stepShift ζ n) m ≤ c := by
  intro c
  obtain ⟨m0, hm0⟩ := hL (min (c + Lw1 ζ n) (walkMin (Lw1 ζ) n - 1))
  have hn : n ≤ m0 := by
    by_contra h
    have h1 : walkMin (Lw1 ζ) n ≤ Lw1 ζ m0 := Finset.inf'_le _ (by simp; omega)
    have := min_le_right (c + Lw1 ζ n) (walkMin (Lw1 ζ) n - 1)
    omega
  refine ⟨m0 - n, ?_⟩
  rw [Lw1_stepShift, Nat.add_sub_cancel' hn]
  have := min_le_left (c + Lw1 ζ n) (walkMin (Lw1 ζ) n - 1)
  omega

theorem hR_stepShift {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n : ℕ) :
    ∀ c : ℤ, ∃ m, Rw2 (stepShift ζ n) m ≤ c := by
  intro c
  obtain ⟨m0, hm0⟩ := hR (min (c + Rw2 ζ n) (walkMin (Rw2 ζ) n - 1))
  have hn : n ≤ m0 := by
    by_contra h
    have h1 : walkMin (Rw2 ζ) n ≤ Rw2 ζ m0 := Finset.inf'_le _ (by simp; omega)
    have := min_le_right (c + Rw2 ζ n) (walkMin (Rw2 ζ) n - 1)
    omega
  refine ⟨m0 - n, ?_⟩
  rw [Rw2_stepShift, Nat.add_sub_cancel' hn]
  have := min_le_left (c + Rw2 ζ n) (walkMin (Rw2 ζ) n - 1)
  omega


/-! ### Ladder times are the strict records of `L` -/

/-- `t` is a strict (descending) record time of `L`. -/
def IsRec (L : ℕ → ℤ) (t : ℕ) : Prop := ∀ i < t, L t < L i

theorem isRec_Tk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) : IsRec (Lw1 ζ) (Tk ζ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro i hi; simp [Tk_zero] at hi
  · exact Tk_strict hL hk

theorem exists_Tk_of_isRec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {t : ℕ}
    (ht : IsRec (Lw1 ζ) t) : ∃ k, Tk ζ k = t := by
  classical
  have hex : ∃ k, t < Tk ζ k := ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (le_Tk ζ hL (t + 1))⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, Tk_zero] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h1 : t < Tk ζ (k + 1) := by rw [← hk]; exact Nat.find_spec hex
  have h2 : Tk ζ k ≤ t := by
    by_contra hc
    exact Nat.find_min hex (show k < Nat.find hex by omega) (by omega)
  refine ⟨k, ?_⟩
  by_contra hne
  have hlt : Tk ζ k < t := lt_of_le_of_ne h2 hne
  have h3 := (Tk_succ hL k).2.2 t hlt h1
  have h4 := ht (Tk ζ k) hlt
  omega

theorem isRec_iff_exists_Tk {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (t : ℕ) :
    IsRec (Lw1 ζ) t ↔ ∃ k, Tk ζ k = t :=
  ⟨exists_Tk_of_isRec hL, fun ⟨k, hk⟩ => hk ▸ isRec_Tk hL k⟩

/-- An initial segment `{j | h j < B}` of a strictly increasing `h : ℕ → ℕ` has `ncard` as its supremum. -/
theorem lt_ncard_iff_of_strictMono {h : ℕ → ℕ} (hh : StrictMono h) (B : ℕ) (j : ℕ) :
    j < Set.ncard {i : ℕ | h i < B} ↔ h j < B := by
  classical
  have hex : ∃ i, B ≤ h i := ⟨B, le_trans (le_of_eq rfl) (hh.id_le B)⟩
  have hS : {i : ℕ | h i < B} = Set.Iio (Nat.find hex) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hi
      by_contra hc
      have := hh.monotone (not_lt.1 hc)
      have := Nat.find_spec hex
      omega
    · intro hi
      exact not_le.1 (Nat.find_min hex hi)
  rw [hS]
  have : Set.ncard (Set.Iio (Nat.find hex)) = Nat.find hex := by
    rw [show Set.Iio (Nat.find hex) = ↑(Finset.range (Nat.find hex)) by ext; simp, Set.ncard_coe_finset,
      Finset.card_range]
  rw [this]
  constructor
  · intro hj; exact not_le.1 (Nat.find_min hex hj)
  · intro hj
    by_contra hc
    have := hh.monotone (not_lt.1 hc)
    have := Nat.find_spec hex
    omega


/-! ### The live-vertex indices -/

/-- `σ^L_0`: the number of live boundary vertices `x_{-k}` (`k ≥ 0`) of `M_{0,∞}` that are vertices of the
cell `M_{0,n}`, i.e. `#{k ≥ 0 : τ_{-k} ≤ n}` ([BGW26a, (4.2)]; repair P5 of the source audit). -/
def sigmaL0 (ζ : ℕ → Step) (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | ∃ T, tauK ζ (-(k : ℤ)) = some T ∧ T ≤ n}

/-- `σ^R_0 = |LR|`, the length of the lower-right boundary of `M_{0,n}`. -/
def sigmaR0 (ζ : ℕ → Step) (n : ℕ) : ℕ := (stageN ζ n).LR.length

/-- `σ^R_n = 1 + |UR|`, one plus the length of the upper-right boundary of `M_{0,n}`. -/
def sigmaRn (ζ : ℕ → Step) (n : ℕ) : ℕ := 1 + (stageN ζ n).UR.length

/-- `σ^L_n`: the number of live vertices `x^n_{-j}` (`j ≥ 0`) of `M_{n,∞}` whose lower-left height is below
`|UL|`, i.e. that lie on the part of the left boundary of `M_{n,∞}` shared with the upper-left boundary of the
cell `M_{0,n}` (the `|UL|` vertices `x^n_0, …, a_0`, of which only the live ones are indexed). -/
def sigmaLn (ζ : ℕ → Step) (n : ℕ) : ℕ :=
  Set.ncard {j : ℕ | ∃ T, tauK (stepShift ζ n) (-(j : ℤ)) = some T ∧
    LLn (stepShift ζ n) T < (stageN ζ n).UL.length}

section Index

variable {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ)

include hL

theorem lt_sigmaL0_iff (k : ℕ) : k < sigmaL0 ζ n ↔ Tk ζ k ≤ n := by
  have : {k : ℕ | ∃ T, tauK ζ (-(k : ℤ)) = some T ∧ T ≤ n} = {k : ℕ | Tk ζ k < n + 1} := by
    ext k
    simp only [Set.mem_ofPred_eq, tauK_neg hL, Option.some.injEq, exists_eq_left']
    omega
  unfold sigmaL0
  rw [this, lt_ncard_iff_of_strictMono (Tk_strictMono hL)]
  omega

theorem sigmaL0_pos : 0 < sigmaL0 ζ n := (lt_sigmaL0_iff hL n 0).2 (by simp [Tk_zero])

end Index

theorem UL_length_eq (ζ : ℕ → Step) (n : ℕ) :
    ((stageN ζ n).UL.length : ℤ) = Lw1 ζ n - walkMin (Lw1 ζ) n + 1 :=
  (stageN_boundary_lengths ζ n).2.2.1

theorem UR_length_eq (ζ : ℕ → Step) (n : ℕ) :
    ((stageN ζ n).UR.length : ℤ) = Rw2 ζ n - walkMin (Rw2 ζ) n :=
  (stageN_boundary_lengths ζ n).2.2.2

theorem LR_length_eq (ζ : ℕ → Step) (n : ℕ) :
    ((stageN ζ n).LR.length : ℤ) = - walkMin (Rw2 ζ) n + 1 :=
  LRn_eq ζ n

theorem walkMin_le (f : ℕ → ℤ) {n i : ℕ} (hi : i ≤ n) : walkMin f n ≤ f i :=
  Finset.inf'_le _ (by simp; omega)

theorem isRec_shift_iff (ζ : ℕ → Step) (n : ℕ) {t : ℕ} (ht : 0 < t) :
    IsRec (Lw1 ζ) (n + t) ↔
      IsRec (Lw1 (stepShift ζ n)) t ∧
        ((stageN ζ n).UL.length : ℤ) ≤ - Lw1 (stepShift ζ n) t := by
  have hUL := UL_length_eq ζ n
  obtain ⟨j0, hj0, hmin⟩ := walkMin_attained (Lw1 ζ) n
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Lw1_stepShift, Lw1_stepShift]
      have := h (n + i) (by omega)
      omega
    · rw [Lw1_stepShift]
      have := h j0 (by omega)
      omega
  · rintro ⟨h1, h2⟩ i hi
    rw [Lw1_stepShift] at h2
    by_cases hin : i ≤ n
    · have := walkMin_le (Lw1 ζ) hin
      omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = n + i' := ⟨i - n, by omega⟩
      have := h1 i' (by omega)
      rw [Lw1_stepShift, Lw1_stepShift] at this
      omega

theorem UL_length_pos (ζ : ℕ → Step) (n : ℕ) : 0 < (stageN ζ n).UL.length := by
  have h1 := UL_length_eq ζ n
  have h2 := walkMin_le (Lw1 ζ) (le_refl n)
  omega

section Merge

variable {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (n : ℕ)

include hL

theorem lt_sigmaLn_iff (j : ℕ) :
    j < sigmaLn ζ n ↔ LLn (stepShift ζ n) (Tk (stepShift ζ n) j) < (stageN ζ n).UL.length := by
  have hL' := hL_stepShift hL n
  have : {j : ℕ | ∃ T, tauK (stepShift ζ n) (-(j : ℤ)) = some T ∧
      LLn (stepShift ζ n) T < (stageN ζ n).UL.length} =
      {j : ℕ | LLn (stepShift ζ n) (Tk (stepShift ζ n) j) < (stageN ζ n).UL.length} := by
    ext j
    simp only [Set.mem_ofPred_eq, tauK_neg hL', Option.some.injEq, exists_eq_left']
  unfold sigmaLn
  rw [this, lt_ncard_iff_of_strictMono (LLn_Tk_strictMono hL')]

theorem sigmaLn_pos : 0 < sigmaLn ζ n :=
  (lt_sigmaLn_iff hL n 0).2 (by simpa [Tk_zero, LLn_zero] using UL_length_pos ζ n)

/-- (7.14), left half, as an identity of times: the ladder times `τ_{-(σ^L_0 + k)}` of the walk from `0`
and `n + τ'_{-(σ^L_n + k)}` of the walk observed from time `n` coincide. -/
theorem left_merge_time (k : ℕ) :
    Tk ζ (sigmaL0 ζ n + k) = n + Tk (stepShift ζ n) (sigmaLn ζ n + k) := by
  have hL' := hL_stepShift hL n
  have hf : StrictMono (fun k => Tk ζ (sigmaL0 ζ n + k)) :=
    (Tk_strictMono hL).comp (strictMono_id.const_add _)
  have hg : StrictMono (fun k => n + Tk (stepShift ζ n) (sigmaLn ζ n + k)) :=
    (strictMono_id.const_add n).comp ((Tk_strictMono hL').comp (strictMono_id.const_add _))
  have hcast : ∀ j, ((LLn (stepShift ζ n) (Tk (stepShift ζ n) j) : ℕ) : ℤ) = - Lw1 (stepShift ζ n) (Tk (stepShift ζ n) j) := fun j => LLn_Tk hL' j
  have hrange : Set.range (fun k => Tk ζ (sigmaL0 ζ n + k)) =
      Set.range (fun k => n + Tk (stepShift ζ n) (sigmaLn ζ n + k)) := by
    ext t
    constructor
    · rintro ⟨k, rfl⟩
      have hnt : n < Tk ζ (sigmaL0 ζ n + k) := by
        by_contra hc
        have := (lt_sigmaL0_iff hL n _).2 (not_lt.1 hc)
        omega
      obtain ⟨t', ht'⟩ : ∃ t', Tk ζ (sigmaL0 ζ n + k) = n + t' := ⟨Tk ζ (sigmaL0 ζ n + k) - n, by omega⟩
      have hpos : 0 < t' := by omega
      have hrec := isRec_Tk hL (sigmaL0 ζ n + k)
      rw [ht'] at hrec
      obtain ⟨h1, h2⟩ := (isRec_shift_iff ζ n hpos).1 hrec
      obtain ⟨j, hj⟩ := exists_Tk_of_isRec hL' h1
      have hjσ : sigmaLn ζ n ≤ j := by
        by_contra hc
        have h3 := (lt_sigmaLn_iff hL n j).1 (not_le.1 hc)
        have h4 := hcast j
        rw [hj] at h3 h4
        omega
      obtain ⟨k', rfl⟩ : ∃ k', j = sigmaLn ζ n + k' := ⟨j - sigmaLn ζ n, by omega⟩
      exact ⟨k', by simp only [hj, ← ht']⟩
    · rintro ⟨k, rfl⟩
      have hjσ := Nat.le_add_right (sigmaLn ζ n) k
      have hnlt : ¬ LLn (stepShift ζ n) (Tk (stepShift ζ n) (sigmaLn ζ n + k)) < (stageN ζ n).UL.length :=
        fun h => absurd ((lt_sigmaLn_iff hL n _).2 h) (not_lt.2 hjσ)
      have hcast' := hcast (sigmaLn ζ n + k)
      have hTpos : 0 < Tk (stepShift ζ n) (sigmaLn ζ n + k) := by
        have h1 := (Tk_strictMono hL').lt_iff_lt.2
          (show 0 < sigmaLn ζ n + k from lt_of_lt_of_le (sigmaLn_pos hL n) hjσ)
        simpa [Tk_zero] using h1
      have hrec := (isRec_shift_iff ζ n hTpos).2 ⟨isRec_Tk hL' _, by omega⟩
      obtain ⟨m, hm⟩ := exists_Tk_of_isRec hL hrec
      have hmσ : sigmaL0 ζ n ≤ m := by
        by_contra hc
        have := (lt_sigmaL0_iff hL n m).1 (not_le.1 hc)
        omega
      obtain ⟨k', rfl⟩ : ∃ k', m = sigmaL0 ζ n + k' := ⟨m - sigmaL0 ζ n, by omega⟩
      exact ⟨k', hm⟩
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hf hg).1 hrange) k

end Merge


section MergeR

variable {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (n : ℕ)

include hR

/-- (7.14), right half, as an identity of times: `τ_{σ^R_0 + k}` of the walk from `0` equals
`n + τ'_{σ^R_n + k}` of the walk observed from time `n`. -/
theorem right_merge_time (k : ℕ) :
    eta ζ (sigmaR0 ζ n + k) = n + eta (stepShift ζ n) (sigmaRn ζ n + k) := by
  have hR' := hR_stepShift hR n
  have hLR := LR_length_eq ζ n
  have hUR := UR_length_eq ζ n
  unfold sigmaR0 sigmaRn
  set j := (stageN ζ n).LR.length + k with hj
  set j' := 1 + (stageN ζ n).UR.length + k with hj'
  have hjj : (j' : ℤ) = j + Rw2 ζ n := by
    rw [hj, hj']; push_cast; omega
  have hjm : -(j : ℤ) < walkMin (Rw2 ζ) n := by rw [hj]; push_cast; omega
  obtain ⟨h1, h2⟩ := eta_spec hR j
  obtain ⟨h1', h2'⟩ := eta_spec hR' j'
  have hn : n < eta ζ j := by
    by_contra hc
    have := walkMin_le (Rw2 ζ) (not_lt.1 hc)
    omega
  obtain ⟨t0, ht0⟩ : ∃ t0, eta ζ j = n + t0 := ⟨eta ζ j - n, by omega⟩
  have hle1 : eta ζ j ≤ n + eta (stepShift ζ n) j' := by
    by_contra hc
    have := h2 (n + eta (stepShift ζ n) j') (by omega)
    rw [Rw2_stepShift] at h1'
    omega
  have hle2 : eta (stepShift ζ n) j' ≤ t0 := by
    by_contra hc
    have := h2' t0 (by omega)
    rw [Rw2_stepShift] at this
    rw [ht0] at h1
    omega
  omega

end MergeR


theorem sigmaR0_pos (ζ : ℕ → Step) (n : ℕ) : 0 < sigmaR0 ζ n := by
  have := (KState.good_stageN ζ n).inv.lrne
  exact List.length_pos_iff.2 this

theorem sigmaRn_pos (ζ : ℕ → Step) (n : ℕ) : 0 < sigmaRn ζ n := by
  unfold sigmaRn; omega

/-! ### The merge identities (7.14), (7.27) in the plane -/

section Plane

variable (ξ : ℤ → Step) (n : ℕ)

/-- (7.14)/(7.27), left half: for every `k ≥ 0` the live boundary vertex `x_{-(σ^L_0 + k)}` of `M_{0,∞}` and
`x^n_{-(σ^L_n + k)}` of `M_{n,∞}` exist and are the same vertex of the whole-plane map. -/
theorem planeVtx_left_merge (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c) (k : ℕ) :
    ∃ v0 vn : ℕ,
      xk (shiftSeq ξ 0) (-((sigmaL0 (shiftSeq ξ 0) n + k : ℕ) : ℤ)) = some v0 ∧
      xk (shiftSeq ξ (n : ℤ)) (-((sigmaLn (shiftSeq ξ 0) n + k : ℕ) : ℤ)) = some vn ∧
      (planeVtxOf ξ 0 (v0 : HalfPlane (shiftSeq ξ 0)) : Vtx ξ) =
        (planeVtxOf ξ (n : ℤ) (vn : HalfPlane (shiftSeq ξ (n : ℤ))) : Vtx ξ) := by
  have e := stepShift_shiftSeq ξ n
  have hL' : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ (n : ℤ)) m ≤ c := by
    rw [e]; exact hL_stepShift hL n
  refine ⟨endId (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) (sigmaL0 (shiftSeq ξ 0) n + k)) false,
    endId (shiftSeq ξ (n : ℤ)) (Tk (shiftSeq ξ (n : ℤ)) (sigmaLn (shiftSeq ξ 0) n + k)) false,
    xk_neg hL _, xk_neg hL' _, ?_⟩
  rw [planeVtxOf_endId, planeVtxOf_endId]
  have h := left_merge_time hL n k
  have hT : Tk (shiftSeq ξ (n : ℤ)) (sigmaLn (shiftSeq ξ 0) n + k) =
      Tk (stepShift (shiftSeq ξ 0) n) (sigmaLn (shiftSeq ξ 0) n + k) := by rw [e]
  rw [hT, h]
  push_cast
  simp only [zero_add]
  rfl

/-- (7.14)/(7.27), right half: `x_{σ^R_0 + k}` of `M_{0,∞}` and `x^n_{σ^R_n + k}` of `M_{n,∞}` are the
same vertex of the whole-plane map, for every `k ≥ 0`. -/
theorem planeVtx_right_merge (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (k : ℕ) :
    ∃ v0 vn : ℕ,
      xk (shiftSeq ξ 0) ((sigmaR0 (shiftSeq ξ 0) n + k : ℕ) : ℤ) = some v0 ∧
      xk (shiftSeq ξ (n : ℤ)) ((sigmaRn (shiftSeq ξ 0) n + k : ℕ) : ℤ) = some vn ∧
      (planeVtxOf ξ 0 (v0 : HalfPlane (shiftSeq ξ 0)) : Vtx ξ) =
        (planeVtxOf ξ (n : ℤ) (vn : HalfPlane (shiftSeq ξ (n : ℤ))) : Vtx ξ) := by
  have e := stepShift_shiftSeq ξ n
  have hR' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ (n : ℤ)) m ≤ c := by
    rw [e]; exact hR_stepShift hR n
  have hk0 : 0 < sigmaR0 (shiftSeq ξ 0) n + k := lt_of_lt_of_le (sigmaR0_pos _ n) (Nat.le_add_right _ _)
  have hk1 : 0 < sigmaRn (shiftSeq ξ 0) n + k := lt_of_lt_of_le (sigmaRn_pos _ n) (Nat.le_add_right _ _)
  refine ⟨endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (sigmaR0 (shiftSeq ξ 0) n + k)) false,
    endId (shiftSeq ξ (n : ℤ)) (eta (shiftSeq ξ (n : ℤ)) (sigmaRn (shiftSeq ξ 0) n + k)) false,
    xk_pos hR hk0, xk_pos hR' hk1, ?_⟩
  rw [planeVtxOf_endId, planeVtxOf_endId]
  have h := right_merge_time hR n k
  have hT : eta (shiftSeq ξ (n : ℤ)) (sigmaRn (shiftSeq ξ 0) n + k) =
      eta (stepShift (shiftSeq ξ 0) n) (sigmaRn (shiftSeq ξ 0) n + k) := by rw [e]
  rw [hT, h]
  push_cast
  simp only [zero_add]
  rfl

/-- Almost surely, the left merge identity holds for all `n` and `k`. -/
theorem ae_planeVtx_left_merge (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n k : ℕ, ∃ v0 vn : ℕ,
      xk (shiftSeq ξ 0) (-((sigmaL0 (shiftSeq ξ 0) n + k : ℕ) : ℤ)) = some v0 ∧
      xk (shiftSeq ξ (n : ℤ)) (-((sigmaLn (shiftSeq ξ 0) n + k : ℕ) : ℤ)) = some vn ∧
      (planeVtxOf ξ 0 (v0 : HalfPlane (shiftSeq ξ 0)) : Vtx ξ) =
        (planeVtxOf ξ (n : ℤ) (vn : HalfPlane (shiftSeq ξ (n : ℤ))) : Vtx ξ) := by
  filter_upwards [ae_oscZ W] with ξ hO n k
  exact planeVtx_left_merge ξ n (hL_of_oscZ hO) k

/-- Almost surely, the right merge identity holds for all `n` and `k`. -/
theorem ae_planeVtx_right_merge (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ n k : ℕ, ∃ v0 vn : ℕ,
      xk (shiftSeq ξ 0) ((sigmaR0 (shiftSeq ξ 0) n + k : ℕ) : ℤ) = some v0 ∧
      xk (shiftSeq ξ (n : ℤ)) ((sigmaRn (shiftSeq ξ 0) n + k : ℕ) : ℤ) = some vn ∧
      (planeVtxOf ξ 0 (v0 : HalfPlane (shiftSeq ξ 0)) : Vtx ξ) =
        (planeVtxOf ξ (n : ℤ) (vn : HalfPlane (shiftSeq ξ (n : ℤ))) : Vtx ξ) := by
  filter_upwards [ae_oscZ W] with ξ hO n k
  exact planeVtx_right_merge ξ n (hR_of_oscZ hO) k

end Plane


/-! ### The indices as live-vertex counts, and the bound `σ ≤ 2 max |Z| + 1` -/

section Counts

variable {ζ : ℕ → Step} (n : ℕ)

/-- `σ^L_0` counts the vertices `x_{-k}` of `M_{0,∞}` that are vertices of the cell `M_{0,n}`. -/
theorem lt_sigmaL0_iff_xk (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c) (k : ℕ) :
    k < sigmaL0 ζ n ↔ ∃ v, xk ζ (-(k : ℤ)) = some v ∧ v < (stageN ζ n).nv := by
  rw [lt_sigmaL0_iff hL, ← xk_neg_first hL k n]
  constructor
  · intro h; exact ⟨_, xk_neg hL k, h⟩
  · rintro ⟨v, hv, h⟩
    rw [xk_neg hL k] at hv
    exact (Option.some.inj hv) ▸ h

/-- `σ^R_0 = |LR|` is the number `#{k ≥ 0 : τ_k ≤ n}` of right boundary times up to `n`. -/
theorem sigmaR0_eq_ncard (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) :
    sigmaR0 ζ n = Set.ncard {k : ℕ | ∃ T, tauK ζ (k : ℤ) = some T ∧ T ≤ n} := by
  have hS : {k : ℕ | ∃ T, tauK ζ (k : ℤ) = some T ∧ T ≤ n} = Set.Iio (sigmaR0 ζ n) := by
    ext k
    simp only [Set.mem_ofPred_eq, tauK_pos hR, Option.some.injEq, exists_eq_left', Set.mem_Iio]
    unfold sigmaR0
    constructor
    · intro h
      have h1 := LRn_eta hR k
      have h2 := LRn_mono ζ h
      simp only [LRn] at h1 h2
      omega
    · intro h
      by_contra hc
      obtain ⟨h1, h2⟩ := eta_spec hR k
      have hLR := LR_length_eq ζ n
      obtain ⟨j0, hj0, hmin⟩ := walkMin_attained (Rw2 ζ) n
      have := h2 j0 (by omega)
      omega
  rw [hS, show Set.Iio (sigmaR0 ζ n) = ↑(Finset.range (sigmaR0 ζ n)) by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

theorem sigma_le_of_bound (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c) {K₁ K₂ : ℕ}
    (hbL : ∀ j ≤ n, |(ZwalkN ζ j).1| ≤ K₁) (hbR : ∀ j ≤ n, |(ZwalkN ζ j).2| ≤ K₂) :
    sigmaL0 ζ n ≤ K₁ + 1 ∧ sigmaLn ζ n ≤ 2 * K₁ + 1 ∧ sigmaR0 ζ n ≤ K₂ + 1 ∧
      sigmaRn ζ n ≤ 2 * K₂ + 1 := by
  obtain ⟨hLL, hLR, hUL, hUR⟩ := stageN_boundary_length_le ζ n hbL hbR
  have hL' := hL_stepShift hL n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `σ^L_0 - 1 < σ^L_0`, so `T_{σ-1} ≤ n`, whence `σ - 1 ≤ |LL|`
    have hpos := sigmaL0_pos hL n
    have h1 := (lt_sigmaL0_iff hL n (sigmaL0 ζ n - 1)).1 (by omega)
    have h2 : sigmaL0 ζ n - 1 ≤ LLn ζ (Tk ζ (sigmaL0 ζ n - 1)) :=
      (LLn_Tk_strictMono hL).id_le _
    have h3 := LLn_mono ζ h1
    simp only [LLn] at h2 h3
    omega
  · have hpos := sigmaLn_pos hL n
    have h1 := (lt_sigmaLn_iff hL n (sigmaLn ζ n - 1)).1 (by omega)
    have h2 : sigmaLn ζ n - 1 ≤ LLn (stepShift ζ n) (Tk (stepShift ζ n) (sigmaLn ζ n - 1)) :=
      (LLn_Tk_strictMono hL').id_le _
    omega
  · unfold sigmaR0; omega
  · unfold sigmaRn; omega

end Counts

end BipolarUniversality.Section7
