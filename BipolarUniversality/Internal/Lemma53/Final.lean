module

public import BipolarUniversality.Internal.Lemma53.HalfPath
public import BipolarUniversality.Internal.Lemma53.Assembly
public import BipolarBusemann.Internal.Section4.GeoAe

/-!
# Lemma 5.3: `|ε(t)| ≤ C √|t|`

* `ae_aPathBound`: almost surely, every directed path of `M_{0,∞}` from `x_0` to a descendant of `x_1`
  avoiding the descendants of `x_1` before its last vertex has at most `τ' ≤ τ' + UR` edges, where `τ'`
  and `UR` are computed on the time-reversed walk of the mirror coupling `Ψ ξ` (`window_length`).
* `lemma_5_3_bound`: Lemma 5.3 of the paper (the hypothesis `h53` of
  `BipolarUniversality.Sec5.prop_2_1_of_funceq_lemma53`), by `lemma_5_3_bound_of_aPathBound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4

/-- **The planar window bound, almost surely.** -/
theorem ae_aPathBound (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ)) := by
  filter_upwards [ae_planeReg W, ae_planeReg_psi W, ae_tauK_isSome W, ae_mirrorFaceMap W]
    with ξ hR hR' hτ hI
  obtain ⟨I, ⟨F⟩⟩ := hI
  obtain ⟨n₁, hn⟩ := hτ 1
  intro a a' b ha ha' q _ hq
  rcases eq_or_ne (tauUp (revPsi ξ)) ⊤ with htop | hne
  · unfold Nbound; rw [htop]; simp
  · obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1 hne
    have ha0 : a = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 false) :=
      Option.some.inj (ha.symm.trans (xk_zero _))
    obtain ⟨v, hv, hnv, -⟩ := tauK_spec hn
    have ha1 : a' = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n₁ false) := by
      rw [hnv]; exact Option.some.inj (ha'.symm.trans hv)
    subst ha1
    have hlen := window_length I F hR hR' (T := T) hT.symm hn ha0 q hq
    calc (q.length : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hlen
      _ = tauUp (revPsi ξ) := hT
      _ ≤ Nbound (revPsi ξ) := le_self_add

/-- **Lemma 5.3.** -/
theorem lemma_5_3_bound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t| :=
  lemma_5_3_bound_of_aPathBound W X hX hBX (ae_aPathBound W)

end BipolarUniversality.Lemma53
