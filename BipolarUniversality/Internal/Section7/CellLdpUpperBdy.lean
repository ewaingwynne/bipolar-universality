module

public import Mathlib
public import BipolarUniversality.Internal.Section7.LiveIndex
public import BipolarUniversality.Internal.Section7.CellReach
public import BipolarBusemann.Internal.Boundary.ConsumeUR
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.Infinite.LamId
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge
public import BipolarBusemann.Internal.Section4.Lemma43EastMain

/-!
# Boundary dictionary for the KMSW cell (upper side)

Tracking of `UR` edges through time and the identification of upper-boundary vertices of a stage map
with the right boundary vertices `x^n_k` of `M_{n,∞}`.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

/-- Not-yet-activated tracking of an edge of `UR`. -/
theorem ur_track_depth (ζ : ℕ → Step) (N p e : ℕ) (hp : (stageN ζ N).UR[p]? = some e) :
    ∀ T : ℕ, (∀ t ≤ T, -((p : ℤ) + 1) < (ZwalkN ζ (N + t)).2 - (ZwalkN ζ N).2) →
      ∃ q : ℕ, (q : ℤ) = p + (ZwalkN ζ (N + T)).2 - (ZwalkN ζ N).2 ∧
        (stageN ζ (N + T)).UR[q]? = some e := by
  intro T
  induction T with
  | zero => intro _; exact ⟨p, by simp, hp⟩
  | succ T ih =>
    intro hT
    obtain ⟨q, hq1, hq2⟩ := ih (fun t ht => hT t (by omega))
    have hT1 := hT (T + 1) le_rfl
    have hsucc : stageN ζ (N + (T + 1)) = (stageN ζ (N + T)).step (ζ (N + T)) := rfl
    have hZ : ZwalkN ζ (N + (T + 1)) = ZwalkN ζ (N + T) + (ζ (N + T)).vec := bdy_ZwalkN_succ ζ _
    cases hz : ζ (N + T) with
    | east =>
      have hstep : (stageN ζ (N + T)).step (ζ (N + T)) = (stageN ζ (N + T)).stepEast := by
        rw [hz]; rfl
      cases hUR : (stageN ζ (N + T)).UR with
      | nil => rw [hUR] at hq2; simp at hq2
      | cons e0 UR' =>
        rw [hUR] at hq2
        rcases q with _ | q'
        · exfalso
          rw [hZ, hz] at hT1
          simp only [Step.vec, Prod.snd_add] at hT1
          omega
        · refine ⟨q', ?_, ?_⟩
          · rw [hZ, hz]
            simp only [Step.vec, Prod.snd_add]
            push_cast at hq1 ⊢
            omega
          · rw [hsucc, hstep, (KState.stepEast_cons_fields _ e0 UR' hUR).2.2.1]
            simpa using hq2
    | face x y =>
      have hstep : (stageN ζ (N + T)).step (ζ (N + T)) = (stageN ζ (N + T)).stepFace x y := by
        rw [hz]; rfl
      refine ⟨y + q, ?_, ?_⟩
      · rw [hZ, hz]
        simp only [Step.vec, Prod.snd_add]
        push_cast
        omega
      · rw [hsucc, hstep, KState.stepFace_UR, List.getElem?_append_right (by simp)]
        simpa using hq2

/-- The `p`-th edge of `UR (stageN ζ N)` is activated at time `N + η'_{p+1}`. -/
theorem ur_eq_lamId {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (N p e : ℕ)
    (hp : (stageN ζ N).UR[p]? = some e) :
    lamId ζ (N + eta (stepShift ζ N) (p + 1)) = e := by
  have hR' := hR_stepShift hR N
  obtain ⟨h1, h2⟩ := eta_spec hR' (p + 1)
  have hE := eta_eq hR' (p + 1)
  obtain ⟨T, hT⟩ : ∃ T, eta (stepShift ζ N) (p + 1) = T + 1 := by
    refine ⟨eta (stepShift ζ N) (p + 1) - 1, ?_⟩
    have : 0 < eta (stepShift ζ N) (p + 1) := by
      by_contra h0
      have h0' : eta (stepShift ζ N) (p + 1) = 0 := by omega
      rw [h0'] at h1
      simp [Rw2, ZwalkN] at h1
      omega
    omega
  rw [hT] at h2 hE
  have hnot : ∀ t ≤ T, -((p : ℤ) + 1) < (ZwalkN ζ (N + t)).2 - (ZwalkN ζ N).2 := by
    intro t ht
    have := h2 t (by omega)
    have e1 := Rw2_stepShift ζ N t
    simp only [Rw2] at e1 this
    push_cast at this
    omega
  obtain ⟨q, hq1, hq2⟩ := ur_track_depth ζ N p e hp T hnot
  have hR1 := Rw2_succ_ge (stepShift ζ N) T
  have e0 := Rw2_stepShift ζ N T
  have e1 := Rw2_stepShift ζ N (T + 1)
  simp only [Rw2] at hR1 e0 e1 hE
  push_cast at hE
  have hTT := hnot T le_rfl
  have hq0 : q = 0 := by omega
  subst hq0
  have hZ : ZwalkN ζ (N + (T + 1)) = ZwalkN ζ (N + T) + (ζ (N + T)).vec := bdy_ZwalkN_succ ζ _
  rw [hT]
  show lamId ζ (N + T + 1) = e
  rw [KState.lamId_succ]
  cases hz : ζ (N + T) with
  | east =>
    cases hUR : (stageN ζ (N + T)).UR with
    | nil => rw [hUR] at hq2; simp at hq2
    | cons e0' UR' =>
      rw [hUR] at hq2
      have he0 : e0' = e := by simpa using hq2
      show ((stageN ζ (N + T)).stepEast).active = e
      rw [KState.active_stepEast_cons hUR, he0]
  | face x y =>
    exfalso
    have : (ZwalkN ζ (N + (T + 1))).2 = (ZwalkN ζ (N + T)).2 + (y : ℤ) := by
      rw [hZ, hz]; simp [Step.vec]
    omega

theorem head_ur_eq_endId {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (N p e : ℕ)
    (hp : (stageN ζ N).UR[p]? = some e) :
    ((stageN ζ N).edge e).head = endId ζ (N + eta (stepShift ζ N) (p + 1)) true := by
  have hl := ur_eq_lamId hR N p e hp
  have hmem : e ∈ (stageN ζ N).UR := List.mem_of_getElem? hp
  have hw := (KState.good_stageN ζ N).inv.wf
  have he : e < (stageN ζ N).E.length := hw.lt e (by simp [hmem])
  have h1 := endId_eq_edge_ends ζ (le_refl (N + eta (stepShift ζ N) (p + 1))) true
  rw [hl] at h1
  simp only [ite_true] at h1
  rw [h1]
  exact (stageN_edge_old ζ (Nat.le_add_right N _) he).2.2.1.symm

theorem tail_ur_eq_endId {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (N p e : ℕ)
    (hp : (stageN ζ N).UR[p]? = some e) :
    ((stageN ζ N).edge e).tail = endId ζ (N + eta (stepShift ζ N) (p + 1)) false := by
  have hl := ur_eq_lamId hR N p e hp
  have hmem : e ∈ (stageN ζ N).UR := List.mem_of_getElem? hp
  have hw := (KState.good_stageN ζ N).inv.wf
  have he : e < (stageN ζ N).E.length := hw.lt e (by simp [hmem])
  have h1 := endId_eq_edge_ends ζ (le_refl (N + eta (stepShift ζ N) (p + 1))) false
  rw [hl] at h1
  simp only [Bool.false_eq_true, ite_false] at h1
  rw [h1]
  exact (stageN_edge_old ζ (Nat.le_add_right N _) he).2.1.symm

theorem xk_pos_head {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (j : ℕ) :
    xk ζ ((j + 1 : ℕ) : ℤ) = some (endId ζ (eta ζ j) true) := by
  rw [xk_pos hR (Nat.succ_pos j)]
  have h1 := eastVtx_eta hR (j + 1)
  have h2 : eastVtx ζ (j + 1) = some (endId ζ (eta ζ j) true) := by
    show (lrEntry ζ j).bind (fun e => edgeEnd ζ e true) = _
    rw [lrEntry_eta hR j, Option.bind_some, edgeEnd_lamId]
  rw [h2] at h1
  exact h1.symm

/-- Every vertex of the upper boundary reaches, inside the cell, a vertex `x^n_k`, `1 ≤ k ≤ σ^R_n`, of the
right boundary of `M_{n,∞}` (given as the head of `λ'_{η'_{k-1}}`). -/
theorem upper_target {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (n : ℕ) {v : ℕ}
    (hv : IsUpperBdyVtx (stageN ζ n) v) :
    ∃ v' k : ℕ, PReach (stageN ζ n) v v' ∧ 1 ≤ k ∧ k ≤ sigmaRn ζ n ∧
      v' = endId ζ (n + eta (stepShift ζ n) (k - 1)) true := by
  have hg := KState.good_stageN ζ n
  have hft : endId ζ (n + eta (stepShift ζ n) 0) true = KState.ft (stageN ζ n) := by
    rw [eta_zero]; simp [endId, KState.ft]
  rw [← mem_upperBdyVtxList_iff hg, mem_upperBdyVtxList_def] at hv
  rcases hv with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · refine ⟨_, 1, ul_preach hg, le_rfl, ?_, ?_⟩
    · unfold sigmaRn; omega
    · simpa [KState.ft] using hft.symm
  · have := (ul_drop_preach hg 0 e (by simpa using he)).2
    refine ⟨KState.ft (stageN ζ n), 1, ?_, le_rfl, ?_, ?_⟩
    · exact this
    · unfold sigmaRn; omega
    · simpa [KState.ft] using hft.symm
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 he
    have hlt : p < (stageN ζ n).UR.length := (List.getElem?_eq_some_iff.1 hp).1
    refine ⟨_, p + 2, Relation.ReflTransGen.refl, by omega, ?_, ?_⟩
    · unfold sigmaRn; omega
    · simpa using head_ur_eq_endId hR n p e hp

end BipolarUniversality.Section7
