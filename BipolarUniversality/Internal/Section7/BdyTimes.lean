module

public import Mathlib
public import BipolarUniversality.Internal.Section7.LiveIndex

/-!
# Section 7: boundary-time characterisations (P4 (i), (ii))

Time characterisations of the lower-left and lower-right boundary edges of the skip-up KMSW
procedure in terms of first-passage times of the walks `L` and `R`.
-/
@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4

/-- `m` is the first time at which `L ≤ c`. -/
def IsFirstLe (L : ℕ → ℤ) (c : ℤ) (m : ℕ) : Prop := L m ≤ c ∧ ∀ j < m, c < L j

theorem exists_isFirstLe {L : ℕ → ℤ} {c : ℤ} (h : ∃ m, L m ≤ c) : ∃ m, IsFirstLe L c m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => not_le.1 (Nat.find_min h hj)⟩

theorem IsFirstLe.unique {L : ℕ → ℤ} {c : ℤ} {m m' : ℕ} (h : IsFirstLe L c m) (h' : IsFirstLe L c m') :
    m = m' := by
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · exact absurd h.1 (not_le.2 (h'.2 m hlt))
  · rfl
  · exact absurd h'.1 (not_le.2 (h.2 m' hgt))


/-- P4 (ii), time characterisation of the lower-right boundary: the `k`-th edge (0-based) of
`LR` exists at time `N` iff `η_k ≤ N`. -/
theorem lt_LRn_iff_eta_le {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k N : ℕ) :
    k < LRn ζ N ↔ eta ζ k ≤ N := by
  constructor
  · intro h
    by_contra hc
    have := LRn_lt_eta hR (k := k) (n := N) (by omega)
    omega
  · intro h
    have := LRn_mono ζ h
    rw [LRn_eta hR] at this
    omega

/-- P4 (ii): the `k`-th lower-right edge is `λ_{η_k}`, and its head is `x_{k+1}`. -/
theorem LR_entry_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (k : ℕ) :
    lrEntry ζ k = some (lamId ζ (eta ζ k)) ∧ eastVtx ζ k = some (endId ζ (eta ζ k) false) ∧
      Rw2 ζ (eta ζ k) = -(k : ℤ) :=
  ⟨lrEntry_eta hR k, eastVtx_eta hR k, eta_eq hR k⟩

/-- P4 (i), lower-left boundary: the west vertex of the `t`-th lower-left edge is created at
the first time `m` with `L_m ≤ -t`, as a vertex of the chunk of the face step `m-1`. -/
theorem ll_edge_time {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {t : ℕ} (ht : 1 ≤ t) :
    ∃ m, IsFirstLe (Lw1 ζ) (-(t : ℤ)) m ∧ ∃ n0 x y, n0 + 1 = m ∧ ζ n0 = Step.face x y ∧
      westVtx ζ t = some ((stageN ζ n0).nv + (LLn ζ m - t)) := by
  obtain ⟨m, hm⟩ := exists_isFirstLe (hL (-(t : ℤ)))
  have h1 : t ≤ LLn ζ m := by
    have := LLn_eq ζ m
    have := walkMin_le (Lw1 ζ) (le_refl m)
    have := hm.1
    omega
  obtain ⟨n0, x, y, -, h2, h3, h4, h5⟩ := westVtx_chunk ζ ht h1
  have e1 : n0 + 1 = m := by
    refine IsFirstLe.unique ?_ hm
    obtain ⟨j, hj, hjw⟩ := walkMin_attained (Lw1 ζ) (n0 + 1)
    have a1 := LLn_eq ζ (n0 + 1)
    have a2 := LLn_eq ζ n0
    have hjn : j = n0 + 1 := by
      by_contra hne
      have := walkMin_le (Lw1 ζ) (show j ≤ n0 by omega)
      omega
    subst hjn
    refine ⟨by omega, fun i hi => ?_⟩
    have := walkMin_le (Lw1 ζ) (show i ≤ n0 by omega)
    omega
  subst e1
  exact ⟨_, hm, n0, x, y, rfl, h2, h5⟩

/-- P4 (i), liveness: the west vertex of the `t`-th lower-left edge has an outgoing edge iff
the first time `L ≤ -t` has `L = -t` exactly. -/
theorem westOut_iff_firstLe {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) {t : ℕ} :
    WestOut ζ t ↔ ∃ m, IsFirstLe (Lw1 ζ) (-(t : ℤ)) m ∧ Lw1 ζ m = -(t : ℤ) := by
  rw [WestOut_iff_range hL]
  constructor
  · rintro ⟨n, hn⟩
    have e := LLn_eq ζ n
    obtain ⟨j, hj, hjw⟩ := walkMin_attained (Lw1 ζ) n
    obtain ⟨m, hm⟩ := exists_isFirstLe (show ∃ m, Lw1 ζ m ≤ -(t : ℤ) from ⟨j, by omega⟩)
    have hmj : m ≤ j := by
      by_contra hc
      have := hm.2 j (by omega)
      omega
    have := walkMin_le (Lw1 ζ) (show m ≤ n by omega)
    exact ⟨m, hm, by have := hm.1; omega⟩
  · rintro ⟨m, hm, hmv⟩
    refine ⟨m, ?_⟩
    have e := LLn_eq ζ m
    have : walkMin (Lw1 ζ) m = Lw1 ζ m := by
      refine walkMin_eq_of le_rfl (fun i hi => ?_)
      rcases Nat.lt_or_ge i m with h | h
      · have := hm.2 i h; omega
      · have : i = m := by omega
        subst this; exact le_rfl
    omega

end BipolarUniversality.Section7
