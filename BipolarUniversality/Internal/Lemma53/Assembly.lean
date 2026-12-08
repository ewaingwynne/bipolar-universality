module

public import BipolarUniversality.Internal.Lemma53.Step1
public import BipolarUniversality.Internal.Lemma53.Reverse

/-!
# Lemma 5.3 from the single planar input `APathBound ≤ Nbound ∘ revPsi`

Conditional helpers (distinct names from the final `lemma_5_3_bound`).  The hypothesis `hpl` is the whole
planar content of the paper's proof of Lemma 5.3 (Steps 1 and 2a, i.e. the region `E_{0,1}` and the
mirror coupling), in the form

`∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ))`:

every directed path of `M_{0,∞}` from `x₀` to a descendant of `x₁` that avoids the descendants of `x₁`
before its last vertex has at most `τ' + UR` edges, where `τ' + UR` is computed on the time-reversed walk
of the mirror coupling `Ψ ξ`.  Everything else (Busemann bookkeeping, measure transfer under `Ψ` and time
reversal, the `n^{-1/2}` tail of `τ' + UR`, and Lemma A.2) is proved.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Lemma53

open BipolarBusemann

theorem domination_of_aPathBound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hpl : ∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ))) :
    DominationProp W X :=
  domination_of_revPsi W X (by
    filter_upwards [neg_X_le_of_aPathBound W X hBX, hpl] with ξ h1 h2 n _ hn
    exact h1 _ h2 n hn)

theorem lemma_5_3_bound_of_aPathBound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hpl : ∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ))) :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t| :=
  lemma_5_3_bound_of_domination W X hX hBX (domination_of_aPathBound W X hBX hpl)

end BipolarUniversality.Lemma53
