module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpExitPath
public import BipolarUniversality.Internal.Section7.LiveIndex

/-!
# One-step facts for the upper-left dictionary of the SDP upper bound (packet S7-G2)

Single-step descriptions of the upper-left boundary `UL` of a KMSW state under `Step.east` and `Step.face`
(`sdpDict_east_data`, `sdpDict_face_data`), the backward monotonicity of the upper-right vertex list on
old vertices (`sdpDict_urV_step`, `sdpDict_urV_stageN`), and the tail of the active edge after a step.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

theorem sdpDict_east_data {A : KState} (h : KState.Inv A) :
    ∃ e', (A.step Step.east).UL = A.UL ++ [e'] ∧ (A.step Step.east).active = e' ∧
      ((A.step Step.east).edge e').tail = KState.ft A ∧
      (∀ f, f < A.E.length → ((A.step Step.east).edge f).tail = (A.edge f).tail) ∧
      A.nv ≤ (A.step Step.east).nv := by
  have hw := h.wf
  have hstep : A.step Step.east = A.stepEast := rfl
  rw [hstep]
  cases hUR : A.UR with
  | cons e UR' =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields A e UR' hUR
    obtain ⟨hth, -⟩ := KState.stepEast_cons_edge hw hUR
    refine ⟨e, hUL, ?_, ?_, fun f _ => (hth f).1, by omega⟩
    · exact active_eq (by rw [hUL]; simp)
    · rw [(hth e).1, Inv.ur_first h hUR]; rfl
  | nil =>
    obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields A hUR
    have old : ∀ f, f < A.E.length → A.stepEast.edge f = A.edge f := by
      intro f hf
      rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
    have new : A.stepEast.edge A.E.length = ⟨(A.edge A.active).head, A.nv, false⟩ := by
      rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
      simp
    refine ⟨A.E.length, hUL, ?_, ?_, fun f hf => by rw [old f hf], by omega⟩
    · exact active_eq (by rw [hUL]; simp)
    · rw [new]; rfl

theorem sdpDict_face_data {A : KState} (x y : ℕ) :
    (A.step (Step.face x y)).UL = A.UL.take (KState.fj A x) ++ [A.E.length + KState.fm A x] ∧
      (A.step (Step.face x y)).active = A.E.length + KState.fm A x ∧
      ((A.step (Step.face x y)).edge (A.E.length + KState.fm A x)).tail =
        (if 0 < KState.fm A x then A.nv else KState.fu A x) ∧
      (∀ f, f < A.E.length → (A.step (Step.face x y)).edge f = A.edge f) ∧
      A.nv ≤ (A.step (Step.face x y)).nv := by
  have hstep : A.step (Step.face x y) = A.stepFace x y := rfl
  rw [hstep]
  refine ⟨KState.stepFace_UL A x y, KState.active_stepFace A x y, ?_, fun f hf => KState.face_old A x y hf,
    by rw [KState.stepFace_nv]; omega⟩
  rw [KState.face_lam]
  rfl

/-- Old vertices of the upper-right list of a successor state were already in the upper-right list. -/
theorem sdpDict_urV_step {A : KState} (h : KState.Inv A) (t : Step) {v : ℕ}
    (hv : v ∈ KState.urV (A.step t)) (hold : v < A.nv) : v ∈ KState.urV A := by
  have hw := h.wf
  cases t with
  | east =>
    have hstep : A.step Step.east = A.stepEast := rfl
    rw [hstep] at hv
    cases hUR : A.UR with
    | cons e UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_cons_fields A e UR' hUR
      obtain ⟨hth, -⟩ := KState.stepEast_cons_edge hw hUR
      have hact : A.stepEast.active = e := by
        apply active_eq; rw [hUL]; simp
      have hurV : KState.urV A = (A.edge A.active).head :: (A.edge e).head ::
          UR'.map (fun e => (A.edge e).head) := by simp [KState.urV, hUR]
      have hurV' : KState.urV A.stepEast = (A.edge e).head :: UR'.map (fun e => (A.edge e).head) := by
        simp only [KState.urV, hact, hUR', (hth _).2]
      rw [hurV'] at hv
      rw [hurV]; exact List.mem_cons_of_mem _ hv
    | nil =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv', hfa⟩ := KState.stepEast_nil_fields A hUR
      have hact : A.stepEast.active = A.E.length := by
        apply active_eq; rw [hUL]; simp
      have new : A.stepEast.edge A.E.length = ⟨(A.edge A.active).head, A.nv, false⟩ := by
        rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
        simp
      simp only [KState.urV, hact, hUR', new, List.map_nil, List.mem_singleton] at hv
      omega
  | face x y =>
    have hstep : A.step (Step.face x y) = A.stepFace x y := rfl
    rw [hstep] at hv
    have old : ∀ f, f < A.E.length → (A.stepFace x y).edge f = A.edge f :=
      fun f hf => KState.face_old A x y hf
    have hmR : ∀ i, i < y → (A.stepFace x y).edge (A.E.length + KState.fm A x + 1 + i) =
        ⟨A.nv + KState.fm A x + i,
          if i + 1 < y then A.nv + KState.fm A x + i + 1 else KState.ft A, true⟩ :=
      fun i hi => KState.face_mR A x y hi
    have hUR := KState.stepFace_UR A x y
    have hact : (A.stepFace x y).active = A.E.length + KState.fm A x := KState.active_stepFace A x y
    have hlamF : (A.stepFace x y).edge (A.E.length + KState.fm A x) =
        ⟨if 0 < KState.fm A x then A.nv else KState.fu A x,
          if 0 < y then A.nv + KState.fm A x else KState.ft A, false⟩ := KState.face_lam A x y
    have hft : KState.ft A ∈ KState.urV A := by simp [KState.urV, KState.ft]
    have hurV' : KState.urV (A.stepFace x y) =
        (if 0 < y then A.nv + KState.fm A x else KState.ft A) ::
          (((List.range y).map (fun i => A.E.length + KState.fm A x + 1 + i)).map
            (fun e => ((A.stepFace x y).edge e).head) ++
            A.UR.map (fun e => ((A.stepFace x y).edge e).head)) := by
      simp only [KState.urV, hact, hlamF, hUR, List.map_append]
    rw [hurV'] at hv
    rcases List.mem_cons.mp hv with h1 | h1
    · by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte] at h1; omega
      · simp only [hy, ↓reduceIte] at h1
        rw [h1]; exact hft
    · rcases List.mem_append.mp h1 with h2 | h2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hi' := List.mem_range.mp hi
        rw [hmR i hi'] at hold ⊢
        simp only at hold ⊢
        split_ifs at hold ⊢
        · omega
        · exact hft
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
        have hflt : f < A.E.length := hw.lt f (by simp [hf])
        rw [old f hflt]
        simp only [KState.urV, List.mem_cons, List.mem_map]
        exact Or.inr ⟨f, hf, rfl⟩

/-- Old vertices of the upper-right list of a later stage are in the upper-right list of an earlier stage. -/
theorem sdpDict_urV_stageN (ζ : ℕ → Step) {j k : ℕ} (hjk : j ≤ k) {v : ℕ}
    (hv : v ∈ KState.urV (stageN ζ k)) (hold : v < (stageN ζ j).nv) : v ∈ KState.urV (stageN ζ j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact hv
  | succ k hk ih =>
    have hnv := nv_stageN_mono ζ hk
    exact ih (sdpDict_urV_step (inv_stageN ζ k) (ζ k) hv (by omega))

end BipolarUniversality.Section7
