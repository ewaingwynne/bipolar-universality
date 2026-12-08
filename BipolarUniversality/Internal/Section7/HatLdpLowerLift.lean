module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatDict
public import BipolarBusemann.Internal.Section4.BdCoreRootHat
public import BipolarBusemann.Internal.Section4.CommonCutTransfer
public import BipolarUniversality.Internal.Section7.CellReach

/-!
# Section 7: out-closure of the hat cell at the stage level (Lemma 7.6, step 4(a); Lemma 7.8, Step 1)

Setting: `ξ : ℤ → Step` with the a.s. plane context `CmpCtx ξ n`, `ζ = shiftSeq ξ n`.  Under the dictionary
`DictB` of `canonQ_all` between the plain stage `stageN ζ N0` and the hat stage `stageN (Zhat ζ) (nS ζ N0)`:

* `plain_edge_S1c`: a present edge of the plain stage whose tail is the image of a hat vertex `endId (Zhat ζ) i σ`
  that is plane-reachable inside `M̂_{n,∞}` (`HatReach`) lies in the dictionary domain (`S1c`);
* `hat_lift_path`: a directed path of the plain stage starting at the image `ν v̂` of such a hat vertex is the
  image under `dictPrefunctor` of a directed path of the hat stage of the same length.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.LocalLimit.Ball

/-- A vertex id of the hat stage is a (plane-)reachable end of some hat edge `λ̂_i` with `i ≤ nS ζ N0`. -/
def HatRid (ξ : ℤ → Step) (n N0 : ℕ) (u : ℕ) : Prop :=
  ∃ (i : ℕ) (σ : Bool), i ≤ nS (shiftSeq ξ (n : ℤ)) N0 ∧
    endId (Zhat (shiftSeq ξ (n : ℤ))) i σ = u ∧ HatReach ξ n (usedEnd ξ n i σ)

theorem plain_edge_S1c {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {N0 : ℕ} {ι ν : ℕ → ℕ}
    (hd : DictB (stageN (shiftSeq ξ (n : ℤ)) N0) (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0))
      {e | S1c (shiftSeq ξ (n : ℤ)) e} ι ν)
    (hC : CanonQ (shiftSeq ξ (n : ℤ)) N0 ι) {i : ℕ} {σ : Bool}
    (hi : i ≤ nS (shiftSeq ξ (n : ℤ)) N0) (hjik : jdict (shiftSeq ξ (n : ℤ)) i ≤ N0)
    (hr : HatReach ξ n (usedEnd ξ n i σ)) {e : ℕ}
    (he : e < (stageN (shiftSeq ξ (n : ℤ)) N0).E.length)
    (hm : ((stageN (shiftSeq ξ (n : ℤ)) N0).edge e).missing = false)
    (ht : ((stageN (shiftSeq ξ (n : ℤ)) N0).edge e).tail = ν (endId (Zhat (shiftSeq ξ (n : ℤ))) i σ)) :
    S1c (shiftSeq ξ (n : ℤ)) e := by
  set ζ' := shiftSeq ξ (n : ℤ) with hζ'
  have hνv := canon_endId hd hC hi hjik σ
  obtain ⟨i', hi', hlam⟩ := KState.present_is_lam ζ' N0 e he hm
  have h1 : endId ζ' i' false = endId ζ' (jdict ζ' i) σ := by
    rw [endId_eq_edge_ends ζ' hi' false, hlam]
    simp only [Bool.false_eq_true, ite_false]
    rw [ht, ← hνv]
  have h2 := (endId0_iff ξ n i' (jdict ζ' i) false σ).2 h1
  obtain ⟨j', hj'⟩ := bd_hat_edge_at hc hr (t := n + i') h2
  rw [← hζ'] at hj'
  have hij' : i' = jdict ζ' j' := by omega
  rw [← hlam, hij']
  exact canon_lam_S1c hc.hL hc.hR j'

theorem jdict_le_of_le_nS (ζ : ℕ → Step) {i N0 : ℕ} (hi : i ≤ nS ζ N0) : jdict ζ i ≤ N0 := by
  classical
  unfold jdict
  split_ifs with h
  · exact Nat.zero_le _
  · unfold nS at hi
    have := Nat.nth_lt_of_lt_count (p := (· ∈ IdxSet ζ)) (n := N0) (k := i - 1) (by omega)
    unfold ph
    omega

/-- Reachability of a hat vertex id is monotone in the stage index. -/
theorem hatRid_mono (ξ : ℤ → Step) (n : ℕ) {N0 N1 : ℕ} (h : N0 ≤ N1) {u : ℕ} (hu : HatRid ξ n N0 u) :
    HatRid ξ n N1 u := by
  obtain ⟨i, σ, hi, hiu, hr⟩ := hu
  exact ⟨i, σ, hi.trans (nS_mono _ h), hiu, hr⟩

/-- Reachability inside `M̂_{n,∞}` propagates along a present hat edge. -/
theorem hatRid_step {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {N0 : ℕ} {u : ℕ} (hu : HatRid ξ n N0 u)
    {a : ℕ} (ha : a < (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).E.length)
    (hm : ((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).missing = false)
    (ht : ((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).tail = u) :
    HatRid ξ n N0 ((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).head := by
  obtain ⟨i, σ, hi, hiu, hr⟩ := hu
  obtain ⟨j, hj, hjl⟩ := KState.present_is_lam (Zhat (shiftSeq ξ (n : ℤ))) _ a ha hm
  have hk : endId (Zhat (shiftSeq ξ (n : ℤ))) j false = (usedEnd ξ n i σ).1 := by
    rw [endId_eq_edge_ends (Zhat (shiftSeq ξ (n : ℤ))) hj false, hjl]
    simp only [Bool.false_eq_true, ite_false]
    rw [ht, ← hiu]; rfl
  refine ⟨j, true, hj, ?_, hatReach_head hc hr hk⟩
  rw [endId_eq_edge_ends (Zhat (shiftSeq ξ (n : ℤ))) hj true, hjl]
  simp

/-- The root of the hat stage is reachable. -/
theorem hatRid_root {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) (N0 : ℕ) :
    HatRid ξ n N0 (endId (Zhat (shiftSeq ξ (n : ℤ))) 0 false) :=
  ⟨0, false, Nat.zero_le _, rfl, hatReach_root hc⟩

/-- Every hat-stage vertex reachable along present edges from a reachable vertex is reachable. -/
theorem hatRid_of_preach {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {N0 : ℕ} {u v : ℕ}
    (hu : HatRid ξ n N0 u)
    (h : PReach (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)) u v) :
    HatRid ξ n N0 v := by
  induction h with
  | refl => exact hu
  | tail _ hs ih =>
    obtain ⟨e, he, hm, ht, hh⟩ := hs
    rw [← hh]
    exact hatRid_step hc ih he hm ht

/-- One step of the lift: a plain edge out of the image of a reachable hat vertex is the image of a hat edge. -/
theorem hat_lift_step {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {N0 : ℕ} {ι ν : ℕ → ℕ}
    (hd : DictB (stageN (shiftSeq ξ (n : ℤ)) N0) (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0))
      {e | S1c (shiftSeq ξ (n : ℤ)) e} ι ν)
    (hC : CanonQ (shiftSeq ξ (n : ℤ)) N0 ι)
    (û : StageVtx (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)))
    (hû : HatRid ξ n N0 û.1)
    (w : StageVtx (stageN (shiftSeq ξ (n : ℤ)) N0))
    (e : (dictPrefunctor hd).obj û ⟶ w) :
    ∃ (ŵ : StageVtx (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0))) (_a : û ⟶ ŵ),
      (dictPrefunctor hd).obj ŵ = w ∧ HatRid ξ n N0 ŵ.1 := by
  obtain ⟨i, σ, hi, hiu, hr⟩ := hû
  obtain ⟨he1, he2, he3, he4⟩ := e.2
  have hS : S1c (shiftSeq ξ (n : ℤ)) e.1 := by
    refine plain_edge_S1c hc hd hC hi (jdict_le_of_le_nS (shiftSeq ξ (n : ℤ)) hi) hr he1 he2 ?_
    rw [he3]
    show ν û.1 = _
    rw [← hiu]
  obtain ⟨a, ha, hιa⟩ := hd.surj e.1 he1 hS
  have hrec := hd.erec a ha
  rw [hιa] at hrec
  have hwf := (KState.good_stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).inv.wf
  have hlt := hwf.edge_lt ha
  have hmiss : ((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).missing = false := by
    rw [← he2, hrec]
  have htail : ((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).tail = û.1 := by
    apply hd.νinj _ _ hlt.1 û.2
    have h := congrArg (fun r => r.tail) hrec
    simp only at h
    rw [he3] at h
    exact h.symm
  refine ⟨⟨((stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)).edge a).head, hlt.2⟩, ⟨a, ha, hmiss, htail, rfl⟩, ?_, ?_⟩
  · apply Subtype.ext
    have := congrArg (fun r => r.head) hrec
    simp only at this
    show ν _ = _
    rw [← this]; exact he4
  · exact hatRid_step hc ⟨i, σ, hi, hiu, hr⟩ ha hmiss htail

/-- **Out-closure lift.**  A directed path of the plain stage starting at the image of a reachable hat vertex is
the image, under `dictPrefunctor`, of a directed path of the hat stage of the same length. -/
theorem hat_lift_path {ξ : ℤ → Step} {n : ℕ} (hc : CmpCtx ξ n) {N0 : ℕ} {ι ν : ℕ → ℕ}
    (hd : DictB (stageN (shiftSeq ξ (n : ℤ)) N0) (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0))
      {e | S1c (shiftSeq ξ (n : ℤ)) e} ι ν)
    (hC : CanonQ (shiftSeq ξ (n : ℤ)) N0 ι)
    {x w : StageVtx (stageN (shiftSeq ξ (n : ℤ)) N0)} (p : Quiver.Path x w)
    (û : StageVtx (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)))
    (hû : HatRid ξ n N0 û.1) (hx : (dictPrefunctor hd).obj û = x) :
    ∃ (ŵ : StageVtx (stageN (Zhat (shiftSeq ξ (n : ℤ))) (nS (shiftSeq ξ (n : ℤ)) N0)))
      (q : Quiver.Path û ŵ), q.length = p.length ∧ (dictPrefunctor hd).obj ŵ = w ∧ HatRid ξ n N0 ŵ.1 := by
  induction p with
  | nil => exact ⟨û, Quiver.Path.nil, rfl, hx, hû⟩
  | @cons b c p e ih =>
    obtain ⟨b', q, hql, hb', hrb⟩ := ih
    subst hb'
    obtain ⟨c', a, hc', hrc⟩ := hat_lift_step hc hd hC b' hrb c e
    exact ⟨c', q.cons a, by simp [hql], hc', hrc⟩

end BipolarUniversality.Section7

end
