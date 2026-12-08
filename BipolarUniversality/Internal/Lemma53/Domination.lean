module

public import BipolarUniversality.Internal.Lemma53.Reduction
public import BipolarUniversality.Internal.Lemma53.WalkBound
public import BipolarBusemann.Frozen.Walk.Weights_dual

/-!
# Lemma 5.3 from the planar domination hypothesis

`lemma_5_3_bound_of_domination` is a conditional helper (distinct name from the final
`lemma_5_3_bound`): it proves the conclusion of Lemma 5.3 from the single planar input of the paper
(Steps 1 and 2a of the proof), namely the stochastic domination
`P_W(X(1) ≤ -n) ≤ P_{W*}(τ + UR ≥ n)`, where the right-hand side is the tail of `Nbound` for the walk with
the dual step law `ν* = ν'` of the mirror map.  Steps 0 and 2b are proved in `Reduction.lean` and
`WalkBound.lean`.  `domination_prop` records the hypothesis as a `Prop`.
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open BipolarBusemann MeasureTheory

/-- The planar domination (Steps 1 and 2a of the paper's proof of Lemma 5.3):
`P(X(1) ≤ -n) ≤ P_{W*}(τ'_- + UR_- ≥ n)` for every `n ≥ 1`. -/
def DominationProp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → W.lawZ.real {ξ | X ξ 1 ≤ -(n : ℤ)} ≤
    W.dual.lawN.real {ζ | (n : ℕ∞) ≤ Nbound ζ}

/-- Lemma 5.3 conditional on the planar domination. -/
theorem lemma_5_3_bound_of_domination (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hdom : DominationProp W X) :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t| := by
  obtain ⟨C, hC, hn⟩ := tail_Nbound W.dual
  refine lemma_5_3_bound_of_tail W X hX hBX C hC fun n hn1 => ?_
  refine (hdom n hn1).trans ?_
  have hn0 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  refine (hn n hn1).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

end BipolarUniversality.Lemma53
