module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpUpperLower
public import BipolarUniversality.Internal.FuncEq.Locality
public import BipolarBusemann.Internal.Section4.Thm16East
public import BipolarBusemann.Frozen.Busemann.BusemannAlong

/-!
# Plane-level tools for the upper bound of Corollary 1.12
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter

/-- Longest paths: a path from `a` through `x`, `y`, `b` to `e` has length at most `ldp a e`. -/
theorem cellUp_len_add_le {Q : Type*} [Quiver Q] {a x y b e : Q} (p : Path x y)
    (ha : Reachable a x) (hb : Reachable y b) (q : Path b e) {M : ℕ}
    (hM : DirectedDistances.ldp a e = (((M : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    p.length + q.length ≤ M := by
  obtain ⟨pa⟩ := ha
  obtain ⟨pb⟩ := hb
  have h := DirectedDistances.length_le_ldp (((pa.comp p).comp pb).comp q)
  rw [hM] at h
  have h2 : (((pa.comp p).comp pb).comp q).length ≤ M := by exact_mod_cast h
  simp only [Quiver.Path.length_comp] at h2
  omega

/-- A finite longest distance is realised by a path. -/
theorem cellUp_exists_path_of_ldp {Q : Type*} [Quiver Q] {a b : Q} {N : ℕ}
    (h : DirectedDistances.ldp a b = (((N : ℕ) : ℕ∞) : WithBot ℕ∞)) : ∃ q : Path a b, q.length = N := by
  have hr : Reachable a b := by
    by_contra hn
    have := DirectedDistances.ldp_eq_bot_iff_not_reachable.2 hn
    rw [h] at this
    exact absurd this (WithBot.coe_ne_bot)
  have hb : ∃ M : ℕ, ∀ p : Path a b, p.length ≤ M := by
    refine ⟨N, fun p => ?_⟩
    have := DirectedDistances.length_le_ldp p
    rw [h] at this
    exact_mod_cast this
  obtain ⟨p, hp, -⟩ := DirectedDistances.exists_ldp_max_of_bounded hr hb
  refine ⟨p, ?_⟩
  rw [h] at hp
  exact_mod_cast hp.symm

/-- Inclusion of plane quivers of nested time sets. -/
@[expose] def cellUpPlaneMono (ξ : ℤ → Step) {E E' : Set ℤ} (h : E ⊆ E') : PlaneSubV ξ E ⥤q PlaneSubV ξ E' where
  obj v := v
  map j := ⟨j.1, h j.2.1, j.2.2⟩

/-- The shift of a positive-integer sequence by a natural number. -/
@[expose] def addPNat (s : ℕ) (j : ℕ+) : ℕ+ := ⟨s + j, Nat.add_pos_right _ j.pos⟩

theorem addPNat_coe (s : ℕ) (j : ℕ+) : ((addPNat s j : ℕ+) : ℕ) = s + j := rfl

theorem addPNat_injective (s : ℕ) : Function.Injective (addPNat s) := by
  intro a b h
  have : s + (a : ℕ) = s + (b : ℕ) := congrArg PNat.val h
  exact PNat.eq (by omega)

theorem tendsto_addPNat (s : ℕ) : Tendsto (addPNat s) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun a ha => ?_⟩
  have : (b : ℕ) ≤ a := ha
  show b ≤ addPNat s a
  show (b : ℕ) ≤ s + a
  omega

theorem admissible_addPNat {V : Type*} [Quiver V] {K : Set ℤ} {u : ℤ → V} {w : ℕ+ → V}
    (h : Admissible K u w) (s : ℕ) : Admissible K u (fun j => w (addPNat s j)) :=
  ⟨h.1.comp (addPNat_injective s), fun k hk => (tendsto_addPNat s).eventually (h.2 k hk)⟩

end BipolarUniversality.Section7
