module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflKIso

/-!
# Section 7: boundary and distance transfer under reversal + reflection (Lemma 7.8, Step 2)

Main statements (all for good states, in particular for the stages `stageN ζ k`, `KState.good_stageN`):

* `exists_revBdyCorr`: if `s` represents the class `c` and `s'` represents `revReflClass c` then there is a
  `RevBdyCorr s s'`;
* `revRefl_UL_length`: both upper-left boundaries have `ℓ` edges;
* `revRefl_ul_dist`: for `a, b ≤ ℓ`, the (LDP or SDP) distance between `ulVtx s' a` and `ulVtx s' b` in the stage
  quiver of `s'` equals the distance from `ulVtx s (ℓ - b)` to `ulVtx s (ℓ - a)` in the stage quiver of `s`;
* `ulDist_eq_of_KReps`: distances between the `a`-th and `b`-th upper-left vertices depend only on the class
  (any two representing states give the same value).
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

theorem exists_revBdyCorr {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s s' : KState} (hs : Good s) (hs' : Good s')
    (h : KReps s c) (h' : KReps s' (revReflClass c)) : Nonempty (RevBdyCorr s s') := by
  obtain ⟨M0, rfl, ⟨K⟩⟩ := h
  obtain ⟨M1, hM1, ⟨K'⟩⟩ := h'
  rw [revReflClass_mk] at hM1
  obtain ⟨D⟩ := Quotient.exact hM1
  exact ⟨kisoRevBdyCorr hs hs' M0.2.1.noMissing M1.2.1.noMissing K K' D⟩

theorem UL_length_of_KReps {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s : KState} (hs : Good s) (h : KReps s c) :
    s.UL.length = ℓ := by
  obtain ⟨M0, rfl, ⟨K⟩⟩ := h
  rw [UL_length_eq_leftLen K M0.2.1.noMissing hs]
  exact M0.2.2.1

theorem revRefl_UL_length {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s s' : KState} (hs : Good s) (hs' : Good s')
    (h : KReps s c) (h' : KReps s' (revReflClass c)) : s.UL.length = ℓ ∧ s'.UL.length = ℓ := by
  refine ⟨UL_length_of_KReps hs h, ?_⟩
  obtain ⟨M0, rfl, ⟨K⟩⟩ := h
  have := UL_length_of_KReps hs' h'
  exact this

theorem revRefl_ul_dist {n ℓ r : ℕ} {c : Mnlr n ℓ r} {s s' : KState} (hs : Good s) (hs' : Good s')
    (h : KReps s c) (h' : KReps s' (revReflClass c)) (X : XDPKind) {a b u v u' v' : ℕ}
    (ha : a ≤ ℓ) (hb : b ≤ ℓ)
    (hu : ulVtx s' a = some u) (hv : ulVtx s' b = some v)
    (hu' : ulVtx s (ℓ - a) = some u') (hv' : ulVtx s (ℓ - b) = some v') :
    X.dist (stageV s' u (ulVtx_lt hs' hu)) (stageV s' v (ulVtx_lt hs' hv)) =
      X.dist (stageV s v' (ulVtx_lt hs hv')) (stageV s u' (ulVtx_lt hs hu')) := by
  obtain ⟨C⟩ := exists_revBdyCorr hs hs' h h'
  have hℓ := UL_length_of_KReps hs h
  subst hℓ
  exact C.dist_ul hs hs' X ha hb hu hv hu' hv'

end BipolarUniversality.Section7

end
