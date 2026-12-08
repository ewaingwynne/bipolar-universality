module

public import BipolarUniversality.Internal.Lemma53.RingFun
public import BipolarUniversality.Internal.Lemma53.PlaneWindow
public import BipolarUniversality.Internal.Lemma53.Step1
public import BipolarBusemann.Internal.Section4.ContainPath

/-!
# Lemma 5.3, Step 2a: the window bound for `x₁`-avoiding paths of `M_{0,∞}`

Let `I : MirrorPlaneIso ξ η` with a face map, both `ξ`, `η` regular (`PlaneReg`), `τ = tauUp (pastSeq η) = T`
finite and `τ₁ = n₁` (the first time at which `x_1 = λ_0^+` is a tail).

* `hp_step`, `hp_reach`, `hp_transGen`: arrows and paths of the half-plane quiver `HalfPlane (shiftSeq ξ 0)`
  are steps and paths of the plane map; `ids_nodup`: the edge ids of a path are pairwise distinct
  (acyclicity); `hp_path_of_reach`: a plane path from `x_1` is a half-plane path (all its edges have time
  `≥ τ₁`, `reach_ge`).
* `window_path`: along a path `q` of `M_{0,∞}` from `x_0` all of whose vertices except the last are not
  reachable from `x_1`, every edge `λ_k` has mirror time `I.tm k ∈ [1 - τ, 0]`.  Lower bound: `window_ge`.
  Upper bound: at `x_0` by `tm_lt_of_out`; at a later vertex `w` by `reach_of_past_in_future_out` (the
  previous edge has mirror time `≤ 0`; time `0` would give `w = x_1`, and a negative time together with an
  outgoing edge of positive time would make `w` reachable from `x_1`).
* `window_length`: such a path has at most `τ` edges.

This is the paper's inequality `#E_{0,1} ≤ τ'_- + UR_-` (5.17) in the form needed by Step 1: an
`x₁`-avoiding path never uses an edge of `β₁ᵛ`, so the `UR_-` missing edges of the window map are not needed
and the bound is `τ'_-` alone.
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open BipolarBusemann Relation BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.Section4

variable {ξ : ℤ → Step}

/-! ### Half-plane paths as plane paths -/

theorem hp_step {c d : HalfPlane (shiftSeq ξ 0)} (e : c ⟶ d) :
    PStep ξ (planeVtxOf ξ 0 c) (planeVtxOf ξ 0 d) := by
  obtain ⟨k, -, hk2, hk3⟩ := arrow_data e
  rw [planeVtxOf_of_endId ξ 0 hk2, planeVtxOf_of_endId ξ 0 hk3]
  exact ⟨0 + (k : ℤ), rfl, rfl⟩

theorem hp_reach {u c : HalfPlane (shiftSeq ξ 0)} (p : Quiver.Path u c) :
    ReflTransGen (PStep ξ) (planeVtxOf ξ 0 u) (planeVtxOf ξ 0 c) := by
  induction p with
  | nil => exact ReflTransGen.refl
  | cons p e ih => exact ih.tail (hp_step e)

theorem hp_transGen {u c : HalfPlane (shiftSeq ξ 0)} (p : Quiver.Path u c) (h : 0 < p.length) :
    TransGen (PStep ξ) (planeVtxOf ξ 0 u) (planeVtxOf ξ 0 c) := by
  cases p with
  | nil => simp at h
  | cons p e => exact TransGen.tail' (hp_reach p) (hp_step e)

theorem length_pathEdgeIds {a c : HalfPlane (shiftSeq ξ 0)} (q : Quiver.Path a c) :
    (pathEdgeIds q).length = q.length := by
  induction q with
  | nil => simp [pathEdgeIds]
  | cons p e ih => simp [pathEdgeIds, ih, Quiver.Path.length]

theorem ids_tail {a c : HalfPlane (shiftSeq ξ 0)} (q : Quiver.Path a c) {i : ℕ} (hi : i ∈ pathEdgeIds q) :
    ∃ (u : HalfPlane (shiftSeq ξ 0)) (r : Quiver.Path u c), 0 < r.length ∧
      edgeEnd (shiftSeq ξ 0) i false = some u := by
  induction q with
  | nil => simp [pathEdgeIds] at hi
  | @cons c d p e ih =>
    simp only [pathEdgeIds, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · obtain ⟨u, r, hr, hu⟩ := ih hi
      exact ⟨u, r.cons e, by simp [Quiver.Path.length], hu⟩
    · exact ⟨c, Quiver.Path.nil.cons e, by simp [Quiver.Path.length], e.2.2.1⟩

theorem ids_nodup (hA : PAcyclic ξ) {a c : HalfPlane (shiftSeq ξ 0)} (q : Quiver.Path a c) :
    (pathEdgeIds q).Nodup := by
  induction q with
  | nil => simp [pathEdgeIds]
  | @cons c d p e ih =>
    simp only [pathEdgeIds]
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, ?_⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    subst hj
    rintro rfl
    obtain ⟨u, r, hr, hu⟩ := ids_tail p hi
    have huc : u = c := by
      have := hu.symm.trans e.2.2.1
      exact Option.some.inj this
    subst huc
    exact hA _ (hp_transGen r hr)

/-! ### Plane paths from `x₁` as half-plane paths -/

theorem hp_path_of_reach (hR : PlaneReg ξ) {n : ℕ} (hn : tauK (shiftSeq ξ 0) 1 = some n) {w : Vtx ξ}
    (hr : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) ((n : ℤ), false)) w) :
    ∃ v : HalfPlane (shiftSeq ξ 0), IsUsedId (shiftSeq ξ 0) v ∧ planeVtxOf ξ 0 v = w ∧
      Nonempty (Quiver.Path (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false)) v) := by
  induction hr with
  | refl =>
    refine ⟨hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n false), ⟨n, false, rfl⟩, ?_, ⟨Quiver.Path.nil⟩⟩
    have := planeVtxOf_endId ξ 0 n false
    rw [zero_add] at this
    exact this
  | @tail w w' hrs hstep ih =>
    obtain ⟨t, htw, htw'⟩ := hstep
    obtain ⟨v, hv, hvw, ⟨p⟩⟩ := ih
    have hnt : (n : ℤ) ≤ t := reach_ge hR (tau_first hR hn) (t := t) (htw ▸ hrs)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = (k : ℤ) := ⟨t.toNat, by omega⟩
    have hvk : v = endId (shiftSeq ξ 0) k false := by
      apply planeVtxOf_injOn ξ 0 hv ⟨k, false, rfl⟩
      rw [hvw, planeVtxOf_endId, zero_add]
      exact htw.symm
    subst hvk
    let e : (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) k false)) ⟶
        (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) k true)) :=
      ⟨lamId (shiftSeq ξ 0) k, ⟨k, rfl⟩, edgeEnd_lamId _ k false, edgeEnd_lamId _ k true⟩
    refine ⟨hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) k true), ⟨k, true, rfl⟩, ?_, ⟨p.cons e⟩⟩
    have := planeVtxOf_endId ξ 0 k true
    rw [zero_add] at this
    exact this.trans htw'

/-! ### The window bound -/

section Main

variable {η : ℤ → Step} (I : MirrorPlaneIso ξ η) (F : MirrorFaceMap I) (hRξ : PlaneReg ξ)
  (hRη : PlaneReg η) {T : ℕ} (hT : tauUp (pastSeq η) = (T : ℕ∞)) {n₁ : ℕ}
  (hn : tauK (shiftSeq ξ 0) 1 = some n₁)

include F hRξ hRη hT hn in
/-- The induction along an `x₁`-avoiding path from `x₀`: every edge has mirror time in `[1 - τ, 0]`. -/
theorem window_path {a c : HalfPlane (shiftSeq ξ 0)}
    (ha : a = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 false)) (q : Quiver.Path a c)
    (hq : APath (fun v => Nonempty (Quiver.Path (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n₁ false)) v)) q) :
    (∀ i ∈ pathEdgeIds q, ∃ k : ℕ, i = lamId (shiftSeq ξ 0) k ∧ 1 - (T : ℤ) ≤ I.tm k ∧ I.tm k ≤ 0) ∧
      ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (0, false)) (planeVtxOf ξ 0 c) ∧
      (c = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 false) ∨ ∃ k' : ℕ,
        planeVtxOf ξ 0 c = Quot.mk (Glue ξ) ((k' : ℤ), true) ∧
        ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (0, false)) (Quot.mk (Glue ξ) ((k' : ℤ), false)) ∧
        I.tm k' ≤ 0) := by
  induction q with
  | nil =>
    refine ⟨by simp [pathEdgeIds], ?_, Or.inl ha⟩
    rw [ha]
    have := planeVtxOf_endId ξ 0 0 false
    rw [this]
    simpa using ReflTransGen.refl
  | @cons c d p e ih =>
    rw [aPath_cons] at hq
    obtain ⟨hp, hRc⟩ := hq
    obtain ⟨ih1, ih2, ih3⟩ := ih hp
    obtain ⟨k, hk1, hk2, hk3⟩ := arrow_data e
    have hc : planeVtxOf ξ 0 c = Quot.mk (Glue ξ) ((k : ℤ), false) := by
      rw [planeVtxOf_of_endId ξ 0 hk2, zero_add]
    have hd : planeVtxOf ξ 0 d = Quot.mk (Glue ξ) ((k : ℤ), true) := by
      rw [planeVtxOf_of_endId ξ 0 hk3, zero_add]
    rw [hc] at ih2
    have hcu : IsUsedId (shiftSeq ξ 0) c := (used_of_arrow e).1
    -- the mirror image of the vertex `[(t, σ)]`
    have hvm : ∀ (t : ℤ) (σ : Bool), I.vtx (Quot.mk (Glue ξ) (t, σ)) = Quot.mk (Glue η) (I.tm t, σ) :=
      fun t σ => rfl
    have hv0 : ∀ σ : Bool, I.vtx (Quot.mk (Glue ξ) (0, σ)) = Quot.mk (Glue η) (0, σ) := by
      intro σ; rw [hvm, I.tm_zero]
    -- reachability from `x₁` in the plane gives a half-plane path
    have hR1 : ReflTransGen (PStep ξ) (Quot.mk (Glue ξ) (0, true)) (Quot.mk (Glue ξ) ((k : ℤ), false)) →
        False := by
      intro hr
      rw [← tau_vtx hRξ hn] at hr
      obtain ⟨v, hv, hvw, hpath⟩ := hp_path_of_reach hRξ hn hr
      have : v = c := planeVtxOf_injOn ξ 0 hv hcu (hvw.trans hc.symm)
      subst this
      exact hRc hpath
    have hlow : 1 - (T : ℤ) ≤ I.tm k := by
      apply window_ge hT hRη
      have := (reach_vtx_iff I _ _).2 ih2
      rwa [hv0, hvm] at this
    have hup : I.tm k ≤ 0 := by
      rcases ih3 with hca | ⟨k', hk', hrk', htk'⟩
      · rw [hca] at hk2
        have hv : (Quot.mk (Glue ξ) ((k : ℤ), false) : Vtx ξ) = Quot.mk (Glue ξ) (0, false) := by
          have := (quot_eq_iff_endId ξ 0 k 0 false false).2 hk2
          simpa using this
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp [I.tm_zero]
        · have := tm_lt_of_out hRξ.osc hRξ.exh I F hv (by exact_mod_cast hpos)
          rw [I.tm_zero] at this
          exact this.le
      · by_contra hpos
        push Not at hpos
        have hkk : (Quot.mk (Glue ξ) ((k' : ℤ), true) : Vtx ξ) = Quot.mk (Glue ξ) ((k : ℤ), false) :=
          hk'.symm.trans hc
        rcases eq_or_lt_of_le htk' with h0 | hneg
        · have : (k' : ℤ) = 0 := I.tm.injective (h0.trans I.tm_zero.symm)
          rw [this] at hkk
          exact hR1 (hkk ▸ ReflTransGen.refl)
        · have h1 := reach_of_past_in_future_out hRη (w := Quot.mk (Glue η) (I.tm k, false))
            (e := I.tm k') (j := I.tm k) hneg
            (by rw [← hvm, ← hvm, hkk]) hpos rfl
            (by have := (reach_vtx_iff I _ _).2 hrk'; rwa [hv0, hvm] at this)
          rw [← hv0, ← hvm] at h1
          exact hR1 ((reach_vtx_iff I _ _).1 h1)
    refine ⟨?_, ?_, Or.inr ⟨k, hd, ih2, hup⟩⟩
    · intro i hi
      simp only [pathEdgeIds, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact ih1 i hi
      · exact ⟨k, hk1, hlow, hup⟩
    · rw [hd]
      exact ih2.tail ⟨(k : ℤ), rfl, rfl⟩

include F hRξ hRη hT hn in
/-- **The window bound**: an `x₁`-avoiding path from `x₀` has at most `τ` edges. -/
theorem window_length {a c : HalfPlane (shiftSeq ξ 0)}
    (ha : a = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 false)) (q : Quiver.Path a c)
    (hq : APath (fun v => Nonempty (Quiver.Path (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) n₁ false)) v)) q) :
    q.length ≤ T := by
  classical
  obtain ⟨h1, -, -⟩ := window_path I F hRξ hRη hT hn ha q hq
  have hnd := ids_nodup hRξ.acyc q
  set S : Finset ℕ := (Finset.Icc (1 - (T : ℤ)) 0).image
    (fun j => lamId (shiftSeq ξ 0) (I.tm.symm j).toNat) with hS
  have hsub : (pathEdgeIds q).toFinset ⊆ S := by
    intro i hi
    rw [List.mem_toFinset] at hi
    obtain ⟨k, rfl, hk1, hk2⟩ := h1 i hi
    rw [hS, Finset.mem_image]
    exact ⟨I.tm k, Finset.mem_Icc.2 ⟨hk1, hk2⟩, by simp⟩
  calc q.length = (pathEdgeIds q).length := (length_pathEdgeIds q).symm
    _ = (pathEdgeIds q).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc (1 - (T : ℤ)) 0).card := Finset.card_image_le
    _ = T := by simp

end Main

end BipolarUniversality.Lemma53
