module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellReach
public import BipolarBusemann.Internal.Quadrant.StructureMap
public import BipolarBusemann.Internal.Section4.Lemma43Ladder
public import BipolarBusemann.Internal.Section4.Lemma43East
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.GeoEast

/-!
# Persistence of the upper boundary and the upper-right boundary (packet S7-D, geometry I)

Two deterministic facts about the KMSW states `stageN ζ n` used by the long-path lemma:

* `isUpperBdyVtx_stageN_back`: a vertex of the cell `M_{0,n}` that lies on the upper boundary `UL ∪ UR` of a
  later cell `M_{0,m}` already lies on the upper boundary of `M_{0,n}` (new edges only attach to the upper
  boundary, and the upper boundary of the new state consists of old upper boundary vertices and new vertices).
* `ur_isActiveEdge`: if the right walk `R` is unbounded below, every (missing) edge of the upper-right
  boundary `UR` of `M_{0,n}` is eventually present, i.e. it is an edge `λ_i` of the half-plane map.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4

section Back

variable {s : KState}

theorem isUpperBdyVtx_ft (hw : KState.WfP s) : IsUpperBdyVtx s (KState.ft s) :=
  ⟨s.active, by simp [List.mem_append, hw.active_mem], Or.inr rfl⟩

theorem isUpperBdyVtx_of_mem_UL (e : ℕ) (he : e ∈ s.UL) : IsUpperBdyVtx s (s.edge e).tail :=
  ⟨e, by simp [he], Or.inl rfl⟩

theorem isUpperBdyVtx_east_back (hi : KState.Inv s) {v : ℕ} (hv : v < s.nv)
    (h : IsUpperBdyVtx s.stepEast v) : IsUpperBdyVtx s v := by
  obtain ⟨e, he, hev⟩ := h
  cases hUR : s.UR with
  | nil =>
    obtain ⟨-, hUL, hUR', -⟩ := KState.stepEast_nil_fields s hUR
    rw [hUL, hUR'] at he
    simp only [List.append_nil, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · refine ⟨e, by simp [he, hUR], ?_⟩
      rwa [east_nil_old hUR (hi.wf.lt e (by simp [he]))] at hev
    · rw [east_nil_new hUR] at hev
      simp only at hev
      rcases hev with h1 | h1
      · rw [← h1]; exact isUpperBdyVtx_ft hi.wf
      · omega
  | cons e0 UR' =>
    obtain ⟨-, hUL, hUR', -⟩ := KState.stepEast_cons_fields s e0 UR' hUR
    obtain ⟨hth, -⟩ := KState.stepEast_cons_edge hi.wf hUR
    rw [hUL, hUR'] at he
    refine ⟨e, ?_, by rwa [(hth e).1, (hth e).2] at hev⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with (he | rfl) | he
    · exact Or.inl he
    · exact Or.inr (by simp [hUR])
    · exact Or.inr (by simp [hUR, he])

theorem isUpperBdyVtx_face_back (hi : KState.Inv s) (x y : ℕ) {v : ℕ} (hv : v < s.nv)
    (h : IsUpperBdyVtx (s.stepFace x y) v) : IsUpperBdyVtx s v := by
  obtain ⟨e, he, hev⟩ := h
  rw [KState.stepFace_UL, KState.stepFace_UR] at he
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at he
  have hfj : KState.fj s x < s.UL.length := by
    have hk : 0 < s.UL.length := List.length_pos_of_ne_nil hi.wf.ne
    exact KState.faceJ_lt x hk
  have hdrop : (s.UL.drop (KState.fj s x)).headD 0 ∈ s.UL := by
    have hne : s.UL.drop (KState.fj s x) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this; omega
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]
    have : a ∈ s.UL.drop (KState.fj s x) := by rw [hl]; simp
    simpa using List.mem_of_mem_drop this
  rcases he with (he | he) | (⟨i, hi', rfl⟩ | he)
  · -- old edge of the take part
    have heUL : e ∈ s.UL := List.mem_of_mem_take he
    have hlt := hi.wf.lt e (by simp [heUL])
    refine ⟨e, by simp [heUL], ?_⟩
    rwa [face_old x y hlt] at hev
  · -- the new active edge
    subst he
    rw [face_lam x y] at hev
    simp only [KState.faceLam] at hev
    rcases hev with h1 | h1
    · by_cases hm : 0 < KState.fm s x
      · simp only [hm, ↓reduceIte] at h1; omega
      · simp only [hm, ↓reduceIte] at h1
        rw [← h1]
        exact isUpperBdyVtx_of_mem_UL _ hdrop
    · by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte] at h1; omega
      · simp only [hy, ↓reduceIte] at h1
        rw [← h1]; exact isUpperBdyVtx_ft hi.wf
  · -- new missing upper-right edge
    rw [face_mR x y hi'] at hev
    simp only at hev
    rcases hev with h1 | h1
    · omega
    · by_cases hc : i + 1 < y
      · simp only [hc, ↓reduceIte] at h1; omega
      · simp only [hc, ↓reduceIte] at h1
        rw [← h1]; exact isUpperBdyVtx_ft hi.wf
  · -- old upper-right edge
    have hlt := hi.wf.lt e (by simp [he])
    refine ⟨e, by simp [he], ?_⟩
    rwa [face_old x y hlt] at hev

theorem isUpperBdyVtx_step_back (hi : KState.Inv s) (t : Step) {v : ℕ} (hv : v < s.nv)
    (h : IsUpperBdyVtx (s.step t) v) : IsUpperBdyVtx s v := by
  cases t with
  | east => exact isUpperBdyVtx_east_back hi hv h
  | face x y => exact isUpperBdyVtx_face_back hi x y hv h

/-- A vertex of the cell `M_{0,n}` on the upper boundary of a later cell `M_{0,m}` is on the upper boundary
of `M_{0,n}`. -/
theorem isUpperBdyVtx_stageN_back (ζ : ℕ → Step) {n m : ℕ} (hnm : n ≤ m) {v : ℕ}
    (hv : v < (stageN ζ n).nv) (h : IsUpperBdyVtx (stageN ζ m) v) : IsUpperBdyVtx (stageN ζ n) v := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    refine ih ?_
    exact isUpperBdyVtx_step_back (inv_stageN ζ m) (ζ m)
      (lt_of_lt_of_le hv (nv_stageN_mono ζ hnm)) h

end Back

section UR

/-- If the right walk `R` is unbounded below, every edge of the upper-right boundary of `M_{0,n}` is eventually
present, i.e. it is an edge `λ_i` of the half-plane map. -/
theorem ur_isActiveEdge {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n : ℕ) {e : ℕ}
    (he : e ∈ (stageN ζ n).UR) : IsActiveEdge ζ e := by
  classical
  set c : ℤ := walkMin (Rw2 ζ) n - 1 with hc
  have hex : ∃ j, Rw2 ζ j ≤ c := hR c
  set j := Nat.find hex with hj
  have hjc : Rw2 ζ j ≤ c := Nat.find_spec hex
  have hmin : ∀ i < j, c < Rw2 ζ i := fun i hi => not_le.1 (Nat.find_min hex hi)
  have hnj : n ≤ j := by
    by_contra hlt
    have h2 := walkMin_le (Rw2 ζ) (show j ≤ n by omega)
    omega
  have hnil : (stageN ζ j).UR = [] := by
    refine UR_nil_of_weakMin fun i hi => ?_
    have := hmin i hi
    exact le_trans hjc this.le
  rcases UR_or_present he j hnj with h | ⟨h1, h2⟩
  · rw [hnil] at h; simp at h
  · exact (isActiveEdge_iff ζ e).2 ⟨j, h1, h2⟩

end UR

end BipolarUniversality.Section7
