module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoFace
public import BipolarUniversality.Internal.Sec8.StepFacts

/-!
# Section 8: the height invariant on KMSW states for diagonal steps

For steps `east` and `face h h` (the support of the step law `ν⁰` of the `γ = 0` case), every state of the
KMSW procedure carries a height function `H` on vertex ids with `H head = H tail + 1` on every edge
(missing or not), and `H (tail of the active edge) = L(k)`.
-/

@[expose] public section

open BipolarBusemann

namespace BipolarUniversality.Sec8

def DiagStep (t : Step) : Prop := t = Step.east ∨ ∃ h : ℕ, t = Step.face h h

structure HG (s : KState) (H : ℕ → ℤ) (S : ℤ) : Prop where
  edge : ∀ r ∈ s.E, H r.head = H r.tail + 1
  act : H (s.edge s.active).tail = S

theorem HG.edge' {s : KState} {H S} (h : HG s H S) {e : ℕ} (he : e < s.E.length) :
    H (s.edge e).head = H (s.edge e).tail + 1 := by
  rw [KState.edge_of_lt s he]; exact h.edge _ (List.getElem_mem _)

theorem fw_height {s : KState} {H : ℕ → ℤ} :
    ∀ {l : List ℕ} {a b : ℕ}, (∀ e ∈ l, H (s.edge e).head = H (s.edge e).tail + 1) →
      s.FW a l b → H b = H a + l.length := by
  intro l
  induction l with
  | nil => intro a b _ h; rw [KState.FW_nil_iff] at h; subst h; simp
  | cons e l ih =>
    intro a b he h
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have := ih (fun f hf => he f (List.mem_cons_of_mem _ hf)) h2
    rw [this, he e List.mem_cons_self, h1]; simp; ring

theorem HG.east_cons {s : KState} (hi : KState.Inv s) {H S} (hg : HG s H S) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : HG s.stepEast H (S + 1) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  have helt : e < s.E.length := hi.wf.lt e (by simp [hUR])
  obtain ⟨ed, -, -, -⟩ := KState.stepEast_cons_edge hi.wf hUR
  have hact : s.stepEast.active = e := active_eq_of_UL hUL
  have hch := hi.ur_chain
  have htail : (s.edge e).tail = (s.edge s.active).head := by
    rw [hUR] at hch
    cases UR' with
    | nil => simpa [KState.urV, hUR] using hch
    | cons f UR'' => exact (by simpa [KState.urV, hUR] using hch : _ ∧ _).1
  have hact_lt : s.active < s.E.length := hi.wf.lt _ (by simp [hi.wf.active_mem])
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [hE] at hr
    rcases List.mem_or_eq_of_mem_set hr with h | h
    · exact hg.edge r h
    · subst h; exact hg.edge' helt
  · rw [hact, (ed e).1, htail]
    have := hg.edge' hact_lt
    rw [this, hg.act]

theorem HG.east_nil {s : KState} (hi : KState.Inv s) {H S} (hg : HG s H S) (hUR : s.UR = []) :
    HG s.stepEast (fun v => if v = s.nv then S + 2 else H v) (S + 1) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s hUR
  have hact_lt : s.active < s.E.length := hi.wf.lt _ (by simp [hi.wf.active_mem])
  have hlt := hi.wf.edge_lt hact_lt
  have hH : H (s.edge s.active).head = S + 1 := by rw [hg.edge' hact_lt, hg.act]
  have hne : (s.edge s.active).head ≠ s.nv := hlt.2.ne
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [hE] at hr
    rcases List.mem_append.mp hr with h | h
    · have := hi.wf.vlt r h
      simp only [this.1.ne, this.2.ne, ite_false]
      exact hg.edge r h
    · simp only [List.mem_singleton] at h
      subst h
      simp only [hne, ite_false, ite_true, hH]; ring
  · have hact : s.stepEast.active = s.E.length := active_eq_of_UL hUL
    rw [hact, KState.edge_def, hE]
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
    simp only [hne, ite_false, hH]

theorem HG.east {s : KState} (hi : KState.Inv s) {H S} (hg : HG s H S) :
    ∃ H', HG s.stepEast H' (S + 1) ∧ ∀ v < s.nv, H' v = H v := by
  cases hUR : s.UR with
  | cons e UR' => exact ⟨H, HG.east_cons hi hg hUR, fun _ _ => rfl⟩
  | nil => exact ⟨_, HG.east_nil hi hg hUR, fun v hv => by simp [hv.ne]⟩

theorem HG.face_fu {s : KState} (hi : KState.Inv s) (hge : KState.Geo s) {H S} (hg : HG s H S) (x : ℕ) :
    H (KState.fu s x) = S - x + KState.fm s x := by
  have hne := hi.wf.ne
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hne
  obtain ⟨a0, t1, t2, b, h1, -, -, -⟩ := hge.ex
  have ht1 : (s.edge s.active).head = t1 := KState.FW.head_active hne h1
  have hjk : KState.fj s x < s.UL.length := KState.faceJ_lt x hk
  have hsplit : s.UL = s.UL.take (KState.fj s x) ++ s.UL.drop (KState.fj s x) :=
    (List.take_append_drop _ _).symm
  have h1' := h1
  rw [hsplit, KState.FW_append_iff] at h1'
  obtain ⟨c, -, h2⟩ := h1'
  have hdne : s.UL.drop (KState.fj s x) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hc : c = KState.fu s x := by
    obtain ⟨d, l, hdl⟩ := List.exists_cons_of_ne_nil hdne
    rw [hdl] at h2
    rw [KState.FW_cons_iff] at h2
    simp [KState.fu, hdl, h2.1]
  have hH := fw_height (s := s) (H := H) (fun e he => hg.edge' (hi.wf.ul_lt e (List.mem_of_mem_drop he))) h2
  have hact_lt : s.active < s.E.length := hi.wf.lt _ (by simp [hi.wf.active_mem])
  have hha : H (s.edge s.active).head = S + 1 := by rw [hg.edge' hact_lt, hg.act]
  rw [ht1] at hha
  rw [hha] at hH; rw [← hc]
  have hlen : (s.UL.drop (KState.fj s x)).length + KState.fm s x = x + 1 := by
    simp only [List.length_drop, KState.fj, KState.fm, KState.faceJ, KState.faceM]
    omega
  have : ((s.UL.drop (KState.fj s x)).length : ℤ) + KState.fm s x = x + 1 := by exact_mod_cast hlen
  omega

/-- the height function of the face step. -/
def faceH (H : ℕ → ℤ) (nv m x : ℕ) (S : ℤ) : ℕ → ℤ := fun v =>
  if v < nv then H v else if v < nv + m then S - x + ((v : ℤ) - nv)
      else S - x + 1 + ((v : ℤ) - nv - m)

theorem faceH_edges (E : List ERec) (H : ℕ → ℤ) (nv m u ft x : ℕ) (S : ℤ)
    (hold : ∀ r ∈ E, r.tail < nv ∧ r.head < nv ∧ H r.head = H r.tail + 1)
    (hu : H u = S - x + m) (hulu : u < nv) (hft : H ft = S + 1) (hftlt : ft < nv) :
    (∀ r ∈ E ++ KState.faceNR nv m u ++ [KState.faceLam nv m x u ft] ++ KState.faceMR (nv + m) x ft,
      faceH H nv m x S r.head = faceH H nv m x S r.tail + 1) ∧
    faceH H nv m x S (KState.faceLam nv m x u ft).tail = S - x := by
  constructor
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · obtain ⟨h1, h2, h3⟩ := hold r hr
      simp only [faceH, h1, h2, ite_true]; exact h3
    · simp only [KState.faceNR, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi', rfl⟩ := hr
      by_cases h : i + 1 < m
      · simp only [faceH, h, ite_true, show ¬ (nv + i < nv) by omega, show ¬ (nv + i + 1 < nv) by omega,
          ite_false, show nv + i < nv + m by omega, show nv + i + 1 < nv + m by omega]
        push_cast; ring
      · have : i + 1 = m := by omega
        simp only [faceH, h, ite_false, show ¬ (nv + i < nv) by omega, hulu,
          show nv + i < nv + m by omega, ite_true]
        rw [hu]; push_cast; omega
    · subst hr
      simp only [KState.faceLam]
      by_cases hm : 0 < m <;> by_cases hy : 0 < x
      · simp only [faceH, hm, hy, ite_true, show ¬ (nv < nv) by omega, show nv < nv + m by omega,
          show ¬ (nv + m < nv) by omega, show ¬ (nv + m < nv + m) by omega, ite_false]
        push_cast; ring
      · have : x = 0 := by omega
        subst this
        simp only [faceH, hm, hy, ite_true, ite_false, hftlt, show ¬ (nv < nv) by omega, show nv < nv + m by omega]
        rw [hft]; push_cast; ring
      · have : m = 0 := by omega
        subst this
        simp only [faceH, hm, hy, hulu, ite_true, ite_false, show ¬ (nv + 0 < nv) by omega,
          show ¬ (nv + 0 < nv + 0) by omega]
        rw [hu]; push_cast; ring
      · have : x = 0 := by omega
        have : m = 0 := by omega
        subst_vars
        simp only [faceH, hm, hy, hulu, hftlt, ite_true, ite_false]
        rw [hu, hft]; push_cast; ring
    · simp only [KState.faceMR, List.mem_map, List.mem_range] at hr
      obtain ⟨i, hi', rfl⟩ := hr
      by_cases h : i + 1 < x
      · simp only [faceH, h, ite_true, show ¬ (nv + m + i < nv) by omega,
          show ¬ (nv + m + i + 1 < nv) by omega, ite_false, show ¬ (nv + m + i < nv + m) by omega,
          show ¬ (nv + m + i + 1 < nv + m) by omega]
        push_cast; ring
      · have : i + 1 = x := by omega
        simp only [faceH, h, ite_false, show ¬ (nv + m + i < nv) by omega, hftlt, ite_true,
          show ¬ (nv + m + i < nv + m) by omega]
        rw [hft]; push_cast; omega
  · simp only [KState.faceLam]
    by_cases hm : 0 < m
    · simp only [faceH, hm, ite_true, show ¬ (nv < nv) by omega, show nv < nv + m by omega, ite_false]
      push_cast; ring
    · have : m = 0 := by omega
      subst this
      simp only [faceH, hm, hulu, ite_true, ite_false]
      rw [hu]; push_cast; ring

theorem HG.face {s : KState} (hi : KState.Inv s) (hge : KState.Geo s) {H S} (hg : HG s H S) (x : ℕ) :
    ∃ H', HG (s.stepFace x x) H' (S - x) ∧ ∀ v < s.nv, H' v = H v := by
  have hact_lt : s.active < s.E.length := hi.wf.lt _ (by simp [hi.wf.active_mem])
  have hlt := hi.wf.edge_lt hact_lt
  have hft : H (KState.ft s) = S + 1 := by
    unfold KState.ft; rw [hg.edge' hact_lt, hg.act]
  have hftlt : KState.ft s < s.nv := hlt.2
  have hu := HG.face_fu hi hge hg x
  have hulu : KState.fu s x < s.nv := by
    unfold KState.fu
    have hne := hi.wf.ne
    have hk : 0 < s.UL.length := List.length_pos_iff.mpr hne
    have hjk : KState.fj s x < s.UL.length := KState.faceJ_lt x hk
    have hmem : (s.UL.drop (KState.fj s x)).headD 0 ∈ s.UL := by
      have hdne : s.UL.drop (KState.fj s x) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨d, l, hdl⟩ := List.exists_cons_of_ne_nil hdne
      rw [hdl]; simp
      exact List.mem_of_mem_drop (by rw [hdl]; simp)
    exact (hi.wf.edge_lt (hi.wf.ul_lt _ hmem)).1
  have hold : ∀ r ∈ s.E, r.tail < s.nv ∧ r.head < s.nv ∧ H r.head = H r.tail + 1 :=
    fun r hr => ⟨(hi.wf.vlt r hr).1, (hi.wf.vlt r hr).2, hg.edge r hr⟩
  obtain ⟨hedges, hlamtail⟩ := faceH_edges s.E H s.nv (KState.fm s x) (KState.fu s x) (KState.ft s) x S
    hold hu hulu hft hftlt
  refine ⟨faceH H s.nv (KState.fm s x) x S, ⟨fun r hr => ?_, ?_⟩, fun v hv => by simp [faceH, hv]⟩
  · rw [KState.stepFace_E] at hr
    exact hedges r hr
  · have hact : (s.stepFace x x).active = s.E.length + KState.fm s x :=
      active_eq_of_UL (KState.stepFace_UL s x x)
    rw [hact, KState.face_lam]
    exact hlamtail

theorem HG.step {s : KState} (hi : KState.Inv s) (hge : KState.Geo s) {H S} (hg : HG s H S) {t : Step}
    (ht : DiagStep t) :
    ∃ H', HG (s.step t) H' (S + t.vec.1) ∧ ∀ v < s.nv, H' v = H v := by
  rcases ht with rfl | ⟨h, rfl⟩
  · exact HG.east hi hg
  · obtain ⟨H', h1, h2⟩ := HG.face hi hge hg h
    exact ⟨H', by simpa [Step.vec, KState.step, sub_eq_add_neg] using h1, h2⟩

end BipolarUniversality.Sec8
