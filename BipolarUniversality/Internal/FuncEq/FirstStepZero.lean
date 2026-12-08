/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.FirstStepStage
public import BipolarUniversality.Internal.FuncEq.Prop45

/-!
# First-step analysis, part 3: the cases with `X(1) - Y(1) = 0` (packet P7)

* `S_zero_face`: first step `face x y` with `x ≥ 1` (Case 3 of the paper): `x_1 = y_1`.
* `S_zero_east`: first step `east` and the walk after the first step does not exit through `E^1_{ij}`
  (the event `Ẽ^{<0}` of Case 1): `x_1 = y_1`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
  MeasureTheory BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

/-- If `y_1 = λ_0^+ = x_1` then `X(1) - Y(1) = 0` (an identity of the defining functionals). -/
theorem sub_eq_zero_of_yVtx {X : XDPKind} {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c)
    (hy : yVtx ζ 1 = some (endId ζ 0 true)) : busLim X ζ 1 - busLimY X ζ 1 = 0 := by
  unfold busLim busLimY
  rw [xk_one_eq hR, hy, xk_zero, yVtx_zero']
  simp

/-- **Case 3.** First step `face x y` with `x ≥ 1`: `X(1) - Y(1) = 0`. -/
theorem S_zero_face {X : XDPKind} {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) {x y : ℕ} (hx : 1 ≤ x) (hz : ζ 0 = Step.face x y) :
    busLim X ζ 1 - busLimY X ζ 1 = 0 := by
  refine sub_eq_zero_of_yVtx hR ?_
  refine yVtx_one_eq_zero_head (k := x) (i := x) (j := y) (n := 0) hL hR hx ?_ ?_ hz ?_
  · intro m hm
    have : m = 0 := by omega
    subst this; simp [ZwalkN]
  · simp [ZwalkN]
  · intro m h1 h2; omega

theorem ZwalkN_one_east {ζ : ℕ → Step} (hz : ζ 0 = Step.east) : (ZwalkN ζ 1).1 = 1 := by
  simp [ZwalkN, hz, Step.vec]

theorem L_east_shift {ζ : ℕ → Step} (hz : ζ 0 = Step.east) (m : ℕ) :
    (ZwalkN ζ (1 + m)).1 = 1 + (ZwalkN (shiftN 1 ζ) m).1 := by
  rw [L_shiftN, ZwalkN_one_east hz]

theorem hL_shiftN_east {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hz : ζ 0 = Step.east) : ∀ c : ℤ, ∃ m, (ZwalkN (shiftN 1 ζ) m).1 ≤ c := by
  intro c
  obtain ⟨m, hm⟩ := hL (min (c + 1) (-1))
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [ZwalkN] at hm
    · exact h
  refine ⟨m - 1, ?_⟩
  have := L_east_shift hz (m - 1)
  rw [show 1 + (m - 1) = m by omega] at this
  have := min_le_left (c + 1) (-1)
  omega

/-- Membership in `EsetN k i j`, unfolded to `ZwalkN`. -/
theorem mem_EsetN_iff {ζ : ℕ → Step} {k i j : ℕ} :
    ζ ∈ EsetN k i j ↔ ∃ n, ((∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) ∧
      (ZwalkN ζ n).1 = ((i - k : ℕ) : ℤ)) ∧ ζ n = Step.face i j := by
  have e : ∀ m, BipolarBusemann.Infrastructure.Walk.Fluct.walkSum m (Lseq ζ) =
      (ZwalkN ζ m).1 := fun m => walkSum_Lincr _ m
  unfold EsetN
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Bset, Set.mem_ofPred_eq, e]

/-- **Case 1, negative part.** First step `east`, and the walk after it first exits through a
face `(x, y)` from level `x - k''` with `k'' ≥ 2`: `X(1) - Y(1) = 0`. -/
theorem S_zero_east {X : XDPKind} {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (hz : ζ 0 = Step.east) {n x y k : ℕ} (hk : 2 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN (shiftN 1 ζ) m).1)
    (hLn : (ZwalkN (shiftN 1 ζ) n).1 = (x : ℤ) - k) (hf : ζ (1 + n) = Step.face x y) :
    busLim X ζ 1 - busLimY X ζ 1 = 0 := by
  refine sub_eq_zero_of_yVtx hR ?_
  refine yVtx_one_eq_zero_head (k := k - 1) (i := x) (j := y) (n := 1 + n) hL hR (by omega) ?_ ?_
    hf ?_
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [ZwalkN]
    · obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
      rw [L_east_shift hz]
      have := hpos m' (by omega)
      omega
  · rw [L_east_shift hz, hLn]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
  · intro m h1 h2
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
    rw [L_east_shift hz]
    have := hpos m' (by omega)
    omega

end BipolarUniversality.FuncEq

end
