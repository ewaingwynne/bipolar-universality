module

public import BipolarBusemann.Internal.Section4.GeoQuad
public import BipolarBusemann.Internal.KMSW.Lemma28
public import BipolarUniversality.Internal.Lemma53.Reverse

/-!
# Lemma 5.3, Step 2a: the window `[s, 0]` in the mirror map (plane level)

Let `η` be a two-sided step sequence with walk `Z = (L, R)`, `τ = tauUp (pastSeq η) = inf {k : L(-k) < 0}`
(a natural number `T` here) and `s = 1 - τ`.

* `glue_tail_iff`: Lemma 2.8 (initial endpoints) in the whole-plane map;
* `window_glue`: `λ_s^- = λ_0^-`; `window_first`: no edge of time `< s` starts at this vertex;
* `window_ge`: every edge whose tail is reachable from `λ_0^-` has time `≥ s`
  (`reach_ge`, i.e. `hat_no_past_out`, at time `s`);
* `exists_ring_dart_in`: a vertex with an incoming edge of time `< n` and an edge of time `≥ n` at it lies
  on the path `β_n^L ∪ {λ_n} ∪ β_n^R` (the variant of `exists_ring_dart` for an incoming past dart);
* `reach_of_past_in_future_out`: a vertex reachable from `λ_0^-` through a last edge of time `< 0` which is
  the tail of an edge of time `> 0` is reachable from `λ_0^+` (it lies on `β_0^R`: it cannot lie on `β_0^L`
  by acyclicity).
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.KState Relation BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.Section4

/-- Lemma 2.8 (initial endpoints) in the whole-plane map: for `s ≤ t`, `λ_t^- = λ_s^-` iff
`L(s) = L(t) = min_{[s,t]} L`. -/
theorem glue_tail_iff (ξ : ℤ → Step) {s t : ℤ} (hst : s ≤ t) :
    (Quot.mk (Glue ξ) (t, false) : Vtx ξ) = Quot.mk (Glue ξ) (s, false) ↔
      ((Zwalk ξ s).1 = (Zwalk ξ t).1 ∧ (Zwalk ξ t).1 =
        (Finset.Icc s t).inf' (Finset.nonempty_Icc.mpr hst) (fun j => (Zwalk ξ j).1)) := by
  have h := quot_eq_iff_endId ξ s (t - s).toNat 0 false false
  have e1 : s + (((t - s).toNat : ℕ) : ℤ) = t := by omega
  have e2 : s + ((0 : ℕ) : ℤ) = s := by simp
  rw [e1, e2] at h
  have hl : ((stage ξ s (t - s).toNat).edge (stage ξ s (t - s).toNat).active).tail =
      ((stage ξ s (t - s).toNat).edge 0).tail ↔ _ := lemma_2_8_tail ξ hst
  rw [h, ← hl]
  have h0 : ((stage ξ s (t - s).toNat).edge 0).tail = 0 := by
    have hst' : stage ξ s (t - s).toNat = runSteps ((List.range (t - s).toNat).map (shiftSeq ξ s)) :=
      stageN_eq_runSteps _ _
    rw [hst', runSteps_edge_zero]
  rw [h0, Internal.Quadrant.endId_zero_false]
  simp only [endId, stage]
  rfl

theorem zwalk_fst_step_le (ξ : ℤ → Step) (j : ℤ) : (Zwalk ξ j).1 ≤ (Zwalk ξ (j - 1)).1 + 1 := by
  have h := Zwalk_sub ξ (show j - 1 ≤ j by omega)
  have hI : Finset.Ioc (j - 1) j = {j} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  rw [incr, hI, Finset.sum_singleton] at h
  have h1 : (Zwalk ξ j).1 - (Zwalk ξ (j - 1)).1 = ((ξ j).vec).1 := by rw [← h]; rfl
  have h2 : ((ξ j).vec).1 ≤ 1 := by
    cases ξ j with
    | east => simp [Step.vec]
    | face x y => simp only [Step.vec]; omega
  omega

section Window

variable {η : ℤ → Step} {T : ℕ} (hT : tauUp (pastSeq η) = (T : ℕ∞))

include hT

theorem tauUp_nonneg {m : ℕ} (hm : m < T) : 0 ≤ (Zwalk η (-(m : ℤ))).1 := by
  have h := (le_tauUp_iff (pastSeq η) T).1 (le_of_eq hT.symm) m hm
  rw [ZwalkN_pastSeq] at h
  simpa using h

theorem tauUp_neg : (Zwalk η (-(T : ℤ))).1 < 0 := by
  have h : ¬ (((T + 1 : ℕ) : ℕ∞) ≤ tauUp (pastSeq η)) := by
    rw [hT]; exact_mod_cast (by omega : ¬ (T + 1 ≤ T))
  rw [le_tauUp_iff] at h
  push Not at h
  obtain ⟨n, hn, hpos⟩ := h
  rcases Nat.lt_or_ge n T with h1 | h1
  · have := (le_tauUp_iff (pastSeq η) T).1 (le_of_eq hT.symm) n h1
    omega
  · obtain rfl : n = T := by omega
    rw [ZwalkN_pastSeq] at hpos
    simpa using hpos

theorem tauUp_T_pos : 1 ≤ T := by
  have := tauUp_pos (pastSeq η)
  rw [hT] at this
  exact_mod_cast this

/-- `λ_s^- = λ_0^-` for `s = 1 - τ`. -/
theorem window_glue :
    (Quot.mk (Glue η) (1 - (T : ℤ), false) : Vtx η) = Quot.mk (Glue η) (0, false) := by
  have hT1 := tauUp_T_pos hT
  have hs0 : 1 - (T : ℤ) ≤ 0 := by omega
  have h0 : (Zwalk η 0).1 = 0 := by
    simp [Zwalk, incr]
  have hge : ∀ j ∈ Finset.Icc (1 - (T : ℤ)) 0, 0 ≤ (Zwalk η j).1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have := tauUp_nonneg hT (m := (-j).toNat) (by omega)
    rwa [show -(((-j).toNat : ℕ) : ℤ) = j by omega] at this
  have hs : (Zwalk η (1 - (T : ℤ))).1 = 0 := by
    have h1 := hge (1 - (T : ℤ)) (Finset.mem_Icc.2 ⟨le_rfl, hs0⟩)
    have h2 := zwalk_fst_step_le η (1 - (T : ℤ))
    have h3 := tauUp_neg hT
    rw [show (1 - (T : ℤ)) - 1 = -(T : ℤ) by ring] at h2
    omega
  symm
  rw [glue_tail_iff η hs0, hs, h0]
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · exact (Finset.le_inf'_iff _ _).2 hge
  · have := Finset.inf'_le (fun j => (Zwalk η j).1) (Finset.mem_Icc.2 ⟨hs0, le_refl (0 : ℤ)⟩)
    rw [h0] at this
    exact this

/-- No edge of time `< s` starts at `λ_s^-`. -/
theorem window_first : ∀ s' : ℤ, s' < 1 - (T : ℤ) →
    (Quot.mk (Glue η) (s', false) : Vtx η) ≠ Quot.mk (Glue η) (1 - (T : ℤ), false) := by
  intro s' hs' heq
  have h := (glue_tail_iff η hs'.le).1 heq.symm
  have hmem : -(T : ℤ) ∈ Finset.Icc s' (1 - (T : ℤ)) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h1 := Finset.inf'_le (fun j => (Zwalk η j).1) hmem
  rw [← h.2] at h1
  have h3 := tauUp_neg hT
  have h4 := tauUp_nonneg hT (m := T - 1) (by have := tauUp_T_pos hT; omega)
  have hT1 := tauUp_T_pos hT
  rw [show -(((T - 1 : ℕ)) : ℤ) = 1 - (T : ℤ) by omega] at h4
  omega

/-- **Lower bound.**  An edge whose tail is reachable from `λ_0^-` has time `≥ s = 1 - τ`. -/
theorem window_ge (hR : PlaneReg η) {j : ℤ}
    (hr : ReflTransGen (PStep η) (Quot.mk (Glue η) (0, false)) (Quot.mk (Glue η) (j, false))) :
    1 - (T : ℤ) ≤ j := by
  rw [← window_glue hT] at hr
  exact reach_ge hR (window_first hT) hr

end Window

/-- A vertex with an incoming past edge and a future edge at it lies on the ring `P`. -/
theorem exists_ring_dart_in {ξ : ℤ → Step} {n : ℤ} (hV : VertexExh ξ) (h : Sub213 ξ n)
    {e t' : ℤ} {σ' : Bool} {w : Vtx ξ}
    (he : e < n) (hew : (Quot.mk (Glue ξ) (e, true) : Vtx ξ) = w) (ht' : n ≤ t')
    (htw : (Quot.mk (Glue ξ) (t', σ') : Vtx ξ) = w) :
    ∃ r ∈ pathTimes ξ n, ∃ b : Bool, (Quot.mk (Glue ξ) (r, b) : Vtx ξ) = w := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ d : ℤ × Bool, Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (e, true) → d.1 ∉ pathTimes ξ n :=
    fun d hd hdP => hcon d.1 hdP d.2 (by rw [hew] at hd; exact hd)
  have heP : e ∉ pathTimes ξ n := hno (e, true) rfl
  have ht'P : t' ∉ pathTimes ξ n := hno (t', σ') (htw.trans hew.symm)
  obtain ⟨f0, g0, hf0, hg0, hf0F, hg0F⟩ := offRing_past hV h he heP
  obtain ⟨f1, g1, hf1, hg1, hf1G, hg1G⟩ := offRing_future hV h ht' ht'P
  have hseed : ∃ f, dartRightFace ξ (e, true) = some f ∧ f ∈ RightFacesPlane ξ (pathTimes ξ n) :=
    ⟨f0, hf0, hf0F⟩
  have key := (ring_const hV (rightFaces_closed ξ (pathTimes ξ n)) hno (z := (e, true)) rfl hseed
    (t', σ') (htw.trans hew.symm))
  obtain ⟨⟨fr, hfr, hfrF⟩, ⟨fl, hfl, hflF⟩⟩ := key
  cases σ'
  · have : dartLeftFace ξ (t', false) = some f1 := hf1
    rw [this] at hfl
    obtain rfl := Option.some.inj hfl
    exact ring_faces_disjoint h hflF hf1G
  · have : dartLeftFace ξ (t', true) = some g1 := hg1
    rw [this] at hfl
    obtain rfl := Option.some.inj hfl
    exact ring_faces_disjoint h hflF hg1G

/-- **Upper step.**  A vertex `w` reachable from `λ_0^-` through a last edge of time `< 0`, which is the tail
of an edge of time `> 0`, is reachable from `λ_0^+`. -/
theorem reach_of_past_in_future_out {η : ℤ → Step} (hR : PlaneReg η) {w : Vtx η} {e j : ℤ}
    (he : e < 0) (hew : (Quot.mk (Glue η) (e, true) : Vtx η) = w) (hj : 0 < j)
    (hjw : (Quot.mk (Glue η) (j, false) : Vtx η) = w)
    (hreach : ReflTransGen (PStep η) (Quot.mk (Glue η) (0, false)) (Quot.mk (Glue η) (e, false))) :
    ReflTransGen (PStep η) (Quot.mk (Glue η) (0, true)) w := by
  have hw : ReflTransGen (PStep η) (Quot.mk (Glue η) (0, false)) w := hreach.tail ⟨e, rfl, hew⟩
  have hcyc : w ≠ Quot.mk (Glue η) (0, false) := by
    intro h0
    have : TransGen (PStep η) (Quot.mk (Glue η) (0, false)) w :=
      TransGen.tail' hreach ⟨e, rfl, hew⟩
    rw [h0] at this
    exact hR.acyc _ this
  obtain ⟨r, hrP, b, hrb⟩ := exists_ring_dart_in hR.exh (hR.sub 0) he hew hj.le hjw
  rcases hrP with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
  · cases b
    · exact absurd hrb.symm hcyc
    · rw [← hrb]; exact ReflTransGen.refl
  · exact absurd (inVL_eq hR.acyc hw (hrb ▸ inVL_of_betaL hk b)) hcyc
  · obtain ⟨i, rfl⟩ := exists_succPNat k
    have h1 := betaR_tail_reach hR.osc hR.exh 0 i r hk
    cases b
    · rw [← hrb]; exact h1
    · rw [← hrb]; exact h1.tail ⟨r, rfl, rfl⟩

end BipolarUniversality.Lemma53
