module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairDef
public import BipolarUniversality.Internal.Section7.HatRevReflInvariance
public import BipolarUniversality.Internal.Section7.PlanarSeparation
public import BipolarUniversality.Internal.Section7.HatRevReflMass
public import BipolarUniversality.Internal.Section7.HatLdpLowerQuad
public import BipolarBusemann.Internal.KMSW.Thm25Main

/-!
# Section 7: geometric ingredients of Lemma 7.8, Step 2 (class-level distance predicates)

For a class `c ∈ M_{n,ℓ,r}` and `N : ℕ` put
* `SrcOK N c b`: for every good state `s` representing `c`, `SDP(ulVtx s 0, ulVtx s b) ≤ N`;
* `SnkOK N c a`: for every good state `s` representing `c`, `SDP(ulVtx s a, ulVtx s ℓ) ≤ N`.

These are class invariants (`ulDist_eq_of_KReps`).  Reversal + reflection exchanges them
(`srcOK_revReflClass_iff`), and on a hat stage they bound the source-to-sink distance by `2N`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

/-- The source-side predicate on classes. -/
def SrcOK (N : ℕ) {n ℓ r : ℕ} (c : Mnlr n ℓ r) (b : ℕ) : Prop :=
  ∀ s : KState, Good s → KReps s c → ∀ u v : StageVtx s, ulVtx s 0 = some u.1 → ulVtx s b = some v.1 →
    XDPKind.sdp.dist u v ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞)

/-- The sink-side predicate on classes. -/
def SnkOK (N : ℕ) {n ℓ r : ℕ} (c : Mnlr n ℓ r) (a : ℕ) : Prop :=
  ∀ s : KState, Good s → KReps s c → ∀ u v : StageVtx s, ulVtx s a = some u.1 → ulVtx s ℓ = some v.1 →
    XDPKind.sdp.dist u v ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞)

theorem dist_le_of_eq {s : KState} {u v : StageVtx s} (N : ℕ) (h : u.1 = v.1) :
    XDPKind.sdp.dist u v ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : u = v := Subtype.ext h
  subst this
  simp [XDPKind.dist]

theorem srcOK_zero (N : ℕ) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : SrcOK N c 0 := by
  intro s _ _ u v hu hv
  exact dist_le_of_eq N (Option.some.inj (hu.symm.trans hv))

theorem snkOK_last (N : ℕ) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : SnkOK N c ℓ := by
  intro s _ _ u v hu hv
  exact dist_le_of_eq N (Option.some.inj (hu.symm.trans hv))

/-- Reversal + reflection exchanges the source-side and sink-side predicates. -/
theorem srcOK_revReflClass_iff (N : ℕ) {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (c : Mnlr n ℓ r)
    {b : ℕ} (hb : b ≤ ℓ) : SrcOK N (revReflClass c) b ↔ SnkOK N c (ℓ - b) := by
  -- the identity of distances for a pair of representing states
  have key : ∀ {s s' : KState}, Good s → Good s' → KReps s c → KReps s' (revReflClass c) →
      ∀ (u' v' : StageVtx s') (u v : StageVtx s), ulVtx s' 0 = some u'.1 → ulVtx s' b = some v'.1 →
        ulVtx s (ℓ - b) = some u.1 → ulVtx s ℓ = some v.1 →
        XDPKind.sdp.dist u' v' = XDPKind.sdp.dist u v := by
    intro s s' hs hs' h h' u' v' u v hu' hv' hu hv
    have := revRefl_ul_dist hs hs' h h' XDPKind.sdp (a := 0) (b := b) (u := u'.1) (v := v'.1)
      (u' := v.1) (v' := u.1) (Nat.zero_le _) hb hu' hv' (by simpa using hv) hu
    exact this
  constructor
  · intro hS s hs h u v hu hv
    obtain ⟨w, hw⟩ := Thm25.exists_cone_of_class hℓ hr (revReflClass c)
    have hs' := good_runSteps w.1
    have hl' := UL_length_of_KReps hs' hw
    have hl := UL_length_of_KReps hs h
    obtain ⟨u', hu'⟩ := ulVtx_eq_some hs' (i := 0) (by omega)
    obtain ⟨v', hv'⟩ := ulVtx_eq_some hs' (i := b) (by omega)
    have := hS _ hs' hw ⟨u', ulVtx_lt hs' hu'⟩ ⟨v', ulVtx_lt hs' hv'⟩ hu' hv'
    rw [key hs hs' h hw ⟨u', ulVtx_lt hs' hu'⟩ ⟨v', ulVtx_lt hs' hv'⟩ u v hu' hv' hu hv] at this
    exact this
  · intro hS s' hs' h' u' v' hu' hv'
    obtain ⟨w, hw⟩ := Thm25.exists_cone_of_class hℓ hr c
    have hs := good_runSteps w.1
    have hl' := UL_length_of_KReps hs' h'
    have hl := UL_length_of_KReps hs hw
    obtain ⟨u, hu⟩ := ulVtx_eq_some hs (i := ℓ - b) (by omega)
    obtain ⟨v, hv⟩ := ulVtx_eq_some hs (i := ℓ) (by omega)
    have := hS _ hs hw ⟨u, ulVtx_lt hs hu⟩ ⟨v, ulVtx_lt hs hv⟩ hu hv
    rw [← key hs hs' hw h' u' v' ⟨u, ulVtx_lt hs hu⟩ ⟨v, ulVtx_lt hs hv⟩ hu' hv' hu hv] at this
    exact this


section Stage

theorem ulVtx_zero_eq_endId {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) :
    ulVtx (stageN ζ k) 0 = some (endId ζ 0 false) := by
  have hg := KState.good_stageN ζ k
  have hne : (stageN ζ k).UL ≠ [] := hg.inv.wf.ne
  rw [ulVtx_zero' hne, ← srcVtx_eq_root hL k]
  have hpos : 0 < (stageN ζ k).UL.length := List.length_pos_iff.2 hne
  unfold srcVtx
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  rfl

theorem ulVtx_last_eq_endId (ζ : ℕ → Step) (k : ℕ) :
    ulVtx (stageN ζ k) (stageN ζ k).UL.length = some (endId ζ k true) := by
  rw [ulVtx_last (KState.good_stageN ζ k)]
  rfl

/-- A source-side bound read off a hat stage is a class invariant. -/
theorem srcOK_of_stage {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {k : ℕ} {n ℓ r : ℕ}
    {c : Mnlr n ℓ r} (hk : KReps (stageN ζ k) c) {b : ℕ} (hb : b ≤ ℓ) (N : ℕ)
    (h : ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
      XDPKind.sdp.dist x y ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞)) : SrcOK N c b := by
  intro s2 hs2 h2 u v hu hv
  have hg := KState.good_stageN ζ k
  have hl := UL_length_of_KReps hg hk
  obtain ⟨u0, hu0⟩ := ulVtx_eq_some hg (i := 0) (by omega)
  obtain ⟨v0, hv0⟩ := ulVtx_eq_some hg (i := b) (by omega)
  have e := ulDist_eq_of_KReps hs2 hg h2 hk XDPKind.sdp (a := 0) (b := b) (Nat.zero_le _) hb
    hu hv hu0 hv0
  have hu0' : u0 = endId ζ 0 false := Option.some.inj (hu0.symm.trans (ulVtx_zero_eq_endId hL k))
  have := h ⟨u0, ulVtx_lt hg hu0⟩ ⟨v0, ulVtx_lt hg hv0⟩ hu0' hv0
  exact (by have := e.symm ▸ this; exact this)

/-- If `a ≤ b`, `SrcOK c b` and `SnkOK c a`, then the source-sink distance on a hat stage is `≤ 2N`. -/
theorem sdp_le_of_srcOK_snkOK {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {k : ℕ} {n ℓ r : ℕ}
    {c : Mnlr n ℓ r} (hk : KReps (stageN ζ k) c) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ℓ) {N : ℕ}
    (hS : SrcOK N c b) (hT : SnkOK N c a) :
    ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
      XDPKind.sdp.dist x y ≤ ((((N + N : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
  intro x y hx hy
  have hg := KState.good_stageN ζ k
  have hl := UL_length_of_KReps hg hk
  obtain ⟨ua, hua⟩ := ulVtx_eq_some hg (i := a) (by omega)
  obtain ⟨ub, hub⟩ := ulVtx_eq_some hg (i := b) (by omega)
  have h0 : ulVtx (stageN ζ k) 0 = some x.1 := by rw [ulVtx_zero_eq_endId hL k, hx]
  have hL' : ulVtx (stageN ζ k) (stageN ζ k).UL.length = some y.1 := by
    rw [ulVtx_last_eq_endId, hy]
  exact PlanarSep.planarSep_dist_le ζ k hab (by omega) (u0 := x) (u1 := y)
    (ua := ⟨ua, ulVtx_lt hg hua⟩) (ub := ⟨ub, ulVtx_lt hg hub⟩) h0 hub hua hL'
    (hS _ hg hk x ⟨ub, ulVtx_lt hg hub⟩ h0 hub)
    (hT _ hg hk ⟨ua, ulVtx_lt hg hua⟩ y hua (by rw [← hl]; exact hL'))

end Stage

end BipolarUniversality.Section7

end
