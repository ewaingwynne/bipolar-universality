module

public import Mathlib
public import BipolarUniversality.Internal.Section7.LongPathReach
public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.Admissible
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt
public import BipolarBusemann.Internal.Section4.Lemma43WestMain

/-!
# The deterministic long-path lemma (packet S7-D, [BG25, Lemma 7.1])

`long_path_det`: let `u : ℤ → HalfPlane ζ` enumerate the boundary vertices `x_k` of `M_{0,∞}` (`xk ζ k = u k`)
and let `U` be a Busemann function for LDP along `u` with an admissible sequence `w` (so that the Busemann
differences are realised along `w`).  If `R` is unbounded below and `L` too, then for `l < k` the cell
`M_{0,τ_{-k}}` contains a directed path of length at least `max {U(-l) - U(-k), 0}`.

Proof (the geodesic coalescence of [BG25] is not needed): along `w_j` realising the Busemann differences,
`LDP(x_{-l}, w_j) - LDP(x_{-k}, w_j) = U(-l) - U(-k)`.  A longest path `P` from `x_{-l}` to `w_j` either stays in
the cell (and is long enough), or leaves it for the first time at a vertex `z` of the upper boundary `UL ∪ UR`;
the source `a_0 = x_{-k}` of the upper boundary reaches `z` in `M_{0,∞}` (`reachable_of_isUpperBdyVtx`), so the
part of `P` after `z` has length at most `LDP(x_{-k}, w_j)`, and the part before `z` has length at least
`LDP(x_{-l}, w_j) - LDP(x_{-k}, w_j)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4 Quiver

section Fin

variable {V : Type*} [Quiver V]

/-- Unpacking `ldp.fin? a b = some m`: a path of length `m` exists and all paths have length at most `m`. -/
theorem ldp_fin_spec {a b : V} {m : ℕ} (h : XDPKind.fin? XDPKind.ldp a b = some m) :
    (∃ p : Path a b, p.length = m) ∧ ∀ p : Path a b, p.length ≤ m := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  have hm : hex.choose = m := Option.some.inj h
  have hd := hex.choose_spec
  rw [hm] at hd
  have hd' : DirectedDistances.ldp a b = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := hd
  have hle : ∀ p : Path a b, p.length ≤ m := by
    intro p
    have := DirectedDistances.length_le_ldp p
    rw [hd'] at this
    exact_mod_cast this
  refine ⟨?_, hle⟩
  by_contra hne
  simp only [not_exists] at hne
  rcases isEmpty_or_nonempty (Path a b) with he | ⟨⟨p0⟩⟩
  · have : DirectedDistances.ldp a b = ⊥ := by
      unfold DirectedDistances.ldp
      exact iSup_of_empty _
    rw [hd'] at this
    exact absurd this (by simp)
  · have hm1 : 1 ≤ m := by
      have := hle p0
      have := hne p0
      omega
    have : DirectedDistances.ldp a b ≤ ((((m - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
      unfold DirectedDistances.ldp
      refine iSup_le fun p => ?_
      have h1 := hle p
      have h2 := hne p
      exact_mod_cast (show p.length ≤ m - 1 by omega)
    rw [hd'] at this
    have : m ≤ m - 1 := by exact_mod_cast this
    omega

end Fin

theorem le_ldp_of_length {V : Type*} [Quiver V] {a b : V} (p : Path a b) {N : ℕ} (h : N ≤ p.length) :
    (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp a b := by
  refine le_trans ?_ (DirectedDistances.length_le_ldp p)
  exact_mod_cast h

/-- **Long-path lemma** ([BG25, Lemma 7.1]). -/
theorem long_path_det {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (u : ℤ → HalfPlane ζ) (hu : ∀ k : ℤ, xk ζ k = some (hpNat (u k)))
    (U : (↥(Set.univ : Set ℤ)) → ℤ)
    (hU : IsBusemann XDPKind.ldp Set.univ (Set.mem_univ 0) u U)
    (w : ℕ+ → HalfPlane ζ) (hw : Admissible Set.univ u w) {l k : ℕ} (hlk : l < k) :
    ∃ a b : StageVtx (stageN ζ (Tk ζ k)),
      (((((max (U ⟨-(l : ℤ), Set.mem_univ _⟩ - U ⟨-(k : ℤ), Set.mem_univ _⟩) 0).toNat : ℕ) : ℕ∞) :
          WithBot ℕ∞)) ≤ XDPKind.dist XDPKind.ldp a b := by
  set n := Tk ζ k with hn
  set D : ℤ := U ⟨-(l : ℤ), Set.mem_univ _⟩ - U ⟨-(k : ℤ), Set.mem_univ _⟩ with hD
  have hnv : 0 < (stageN ζ n).nv := by
    have := (KState.good_stageN ζ n).inv.nv2
    omega
  by_cases hD0 : D ≤ 0
  · obtain ⟨a0, -⟩ : ∃ a0 : StageVtx (stageN ζ n), True := ⟨⟨0, hnv⟩, trivial⟩
    refine ⟨a0, a0, ?_⟩
    have : (max D 0).toNat = 0 := by omega
    rw [this]
    exact le_ldp_of_length (Quiver.Path.nil : Quiver.Path a0 a0) le_rfl
  push Not at hD0
  -- the Busemann differences along `w`
  obtain ⟨j, m, n', hm, hn', hmn⟩ :=
    (hU.2 w hw ⟨-(k : ℤ), Set.mem_univ _⟩ ⟨-(l : ℤ), Set.mem_univ _⟩).exists
  have hm' : XDPKind.fin? XDPKind.ldp (u (-(l : ℤ))) (w j) = some m := hm
  have hn'' : XDPKind.fin? XDPKind.ldp (u (-(k : ℤ))) (w j) = some n' := hn'
  obtain ⟨⟨P, hP⟩, -⟩ := ldp_fin_spec hm'
  obtain ⟨-, hbound⟩ := ldp_fin_spec hn''
  have hsrc : hpNat (u (-(k : ℤ))) = srcVtx (stageN ζ n) := by
    have h1 := hu (-(k : ℤ))
    rw [xk_neg hL k] at h1
    rw [srcVtx_stageN_Tk hL k]
    exact (Option.some.inj h1).symm
  have hlt : hpNat (u (-(l : ℤ))) < (stageN ζ n).nv := by
    have h1 := hu (-(l : ℤ))
    rw [xk_neg hL l] at h1
    have := (xk_neg_first hL l n).2 ((Tk_strictMono hL).monotone hlk.le)
    rw [← Option.some.inj h1]
    exact this
  have hmn' : D = (m : ℤ) - n' := hmn
  rcases halfPlane_path_split hlt P with ⟨a', b', q, h1, h2, h3⟩ | ⟨a', z, q, p2, h1, h2, h3⟩
  · refine ⟨a', b', le_ldp_of_length q ?_⟩
    omega
  · obtain ⟨R⟩ := reachable_of_isUpperBdyVtx (ζ := ζ) hR n h2
    have hsrc' : hpOf ζ (srcVtx (stageN ζ n)) = u (-(k : ℤ)) := hsrc.symm
    have R' : Quiver.Path (u (-(k : ℤ))) (hpOf ζ z.1) := hsrc' ▸ R
    have := hbound (R'.comp p2)
    rw [Quiver.Path.length_comp] at this
    refine ⟨a', z, le_ldp_of_length q ?_⟩
    omega

end BipolarUniversality.Section7
