module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoFace
public import BipolarBusemann.Internal.KMSW.Props

/-!
# Section 8: one-step persistence facts for the KMSW state machine

For a state `s` satisfying `KState.Inv`, one step of the procedure never changes the tail, head or
presence of an existing edge, never decreases `E.length` and `nv`, and the only edge that can become
present is the new active edge.
-/

@[expose] public section

open BipolarBusemann

namespace BipolarUniversality.Sec8


theorem active_eq_of_UL {s : KState} {l : List ℕ} {e : ℕ} (h : s.UL = l ++ [e]) : s.active = e := by
  simp [KState.active, h]

/-- Persistence facts for one step. -/
theorem step_facts {s : KState} (hi : KState.Inv s) (t : Step) :
    s.E.length ≤ (s.step t).E.length ∧ s.nv ≤ (s.step t).nv ∧
    (∀ e < s.E.length, ((s.step t).edge e).tail = (s.edge e).tail ∧
        ((s.step t).edge e).head = (s.edge e).head ∧
        ((s.edge e).missing = false → ((s.step t).edge e).missing = false)) ∧
    (∀ e < (s.step t).E.length, ((s.step t).edge e).missing = false →
        (e < s.E.length ∧ (s.edge e).missing = false) ∨ e = (s.step t).active) := by
  cases t with
  | east =>
    rw [show s.step Step.east = s.stepEast from rfl]
    cases hUR : s.UR with
    | cons e UR' =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
      obtain ⟨ed, ed2, hlen, hem⟩ := KState.stepEast_cons_edge hi.wf hUR
      have hact : s.stepEast.active = e := active_eq_of_UL hUL
      refine ⟨hlen.ge, hnv.ge, fun f hf => ⟨(ed f).1, (ed f).2, fun hm => ?_⟩, fun f hf hm => ?_⟩
      · by_cases hfe : f = e
        · subst hfe; exact hem
        · rw [ed2 f hfe]; exact hm
      · by_cases hfe : f = e
        · right; rw [hact, hfe]
        · left; rw [ed2 f hfe] at hm; exact ⟨hlen ▸ hf, hm⟩
    | nil =>
      obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s hUR
      have hact : s.stepEast.active = s.E.length := active_eq_of_UL hUL
      have hold : ∀ f < s.E.length, s.stepEast.edge f = s.edge f := by
        intro f hf; rw [KState.edge_def, hE, List.getElem?_append_left hf, KState.edge_def]
      refine ⟨by rw [hE]; simp, by omega, fun f hf => ?_, fun f hf hm => ?_⟩
      · rw [hold f hf]; exact ⟨rfl, rfl, id⟩
      · by_cases hf' : f < s.E.length
        · left; rw [hold f hf'] at hm; exact ⟨hf', hm⟩
        · right
          rw [hE] at hf; simp at hf
          rw [hact]; omega
  | face x y =>
    rw [show s.step (Step.face x y) = s.stepFace x y from rfl]
    have hlen := KState.face_len s x y
    have hact : (s.stepFace x y).active = s.E.length + KState.fm s x :=
      active_eq_of_UL (KState.stepFace_UL s x y)
    refine ⟨by omega, by rw [KState.stepFace_nv]; omega, fun f hf => ?_, fun f hf hm => ?_⟩
    · rw [KState.face_old s x y hf]; exact ⟨rfl, rfl, id⟩
    · by_cases hf' : f < s.E.length
      · left; rw [KState.face_old s x y hf'] at hm; exact ⟨hf', hm⟩
      · right
        rw [hact]
        by_contra hne
        rw [hlen] at hf
        by_cases h1 : f < s.E.length + KState.fm s x
        · rw [show f = s.E.length + (f - s.E.length) by omega, KState.face_nR s x y (by omega)] at hm
          simp at hm
        · have h2 : s.E.length + KState.fm s x + 1 ≤ f := by omega
          rw [show f = s.E.length + KState.fm s x + 1 + (f - (s.E.length + KState.fm s x + 1)) by omega,
            KState.face_mR s x y (by omega)] at hm
          simp at hm

end BipolarUniversality.Sec8
