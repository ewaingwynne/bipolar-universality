module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairDef
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.GeoAcyc
public import BipolarBusemann.Internal.Infinite.EmbFaceR
public import BipolarBusemann.Internal.Quadrant.StructureBdy

/-!
# Section 7: the upper-left chain `ulVtx` of a good state (Lemma 7.8, Step 2)

For a good state `s` with `UR = []` (true for all states representing a bipolar map, which has no missing
edges) the vertices `ulVtx s i`, `0 ≤ i ≤ |UL|`, are the vertices of the directed path `UL`.  They are
pairwise distinct (acyclicity and `snk_pres`), `ulVtx s i` is the tail of `UL[i]` for `i < |UL|`, the head of
`UL[i - 1]` for `i ≥ 1`, and `ulVtx s |UL|` is the head of the active edge, which is not the tail of any
present edge.
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState

variable {s : KState}

theorem UL_nodup (h : WfP s) : s.UL.Nodup := by
  have h1 : s.cycles.flatten.Nodup := h.perm.nodup_iff.mpr List.nodup_range
  have h2 : s.outerCycle.Nodup := by
    simp only [cycles, List.flatten_cons] at h1
    exact (List.nodup_append.mp h1).1
  simp only [outerCycle, List.nodup_append] at h2
  obtain ⟨⟨⟨h3, _, _⟩, _⟩, _⟩ := h2
  exact List.Nodup.of_map _ h3

theorem UL_chain (hs : Good s) (i : ℕ) (hi : i + 1 < s.UL.length) :
    (s.edge s.UL[i]).head = (s.edge s.UL[i + 1]).tail := by
  obtain ⟨a0, t1, t2, b, h1, -⟩ := hs.geo.ex
  exact h1.chain_succ i hi

theorem UL_chain' (hs : Good s) {i : ℕ} {a b : ℕ} (ha : s.UL[i]? = some a) (hb : s.UL[i + 1]? = some b) :
    (s.edge a).head = (s.edge b).tail := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact UL_chain hs i hi'

theorem UL_lt (hs : Good s) {e : ℕ} (he : e ∈ s.UL) : e < s.E.length :=
  hs.inv.wf.lt e (by simp [he])

theorem ulVtx_succ (i : ℕ) (hi : i < s.UL.length) :
    ulVtx s (i + 1) = some (s.edge s.UL[i]).head := by
  simp [ulVtx, List.getElem?_eq_getElem hi]

theorem ulVtx_zero' (hne : s.UL ≠ []) :
    ulVtx s 0 = some (s.edge (s.UL[0]'(List.length_pos_iff.mpr hne))).tail := by
  simp [ulVtx, List.getElem?_eq_getElem (List.length_pos_iff.mpr hne)]

theorem ulVtx_tail (hs : Good s) {i : ℕ} (hi : i < s.UL.length) :
    ulVtx s i = some (s.edge s.UL[i]).tail := by
  cases i with
  | zero => exact ulVtx_zero' (List.length_pos_iff.mp hi)
  | succ j =>
    rw [ulVtx_succ j (by omega), UL_chain hs j hi]

theorem ulVtx_eq_some (hs : Good s) {i : ℕ} (hi : i ≤ s.UL.length) : ∃ v, ulVtx s i = some v := by
  rcases Nat.lt_or_ge i s.UL.length with h | h
  · exact ⟨_, ulVtx_tail hs h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := hs.inv.wf.ne; have := List.length_pos_iff.mpr this; omega⟩
    exact ⟨_, ulVtx_succ j (by omega)⟩

theorem ulVtx_lt (hs : Good s) {i v : ℕ} (h : ulVtx s i = some v) : v < s.nv := by
  rcases Nat.lt_or_ge i s.UL.length with hi | hi
  · rw [ulVtx_tail hs hi] at h
    cases h
    exact (hs.inv.wf.edge_lt (UL_lt hs (List.getElem_mem hi))).1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
      refine ⟨i - 1, ?_⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have := List.length_pos_iff.mpr hs.inv.wf.ne
        omega
      · omega
    by_cases hj : j < s.UL.length
    · rw [ulVtx_succ j hj] at h
      cases h
      exact (hs.inv.wf.edge_lt (UL_lt hs (List.getElem_mem hj))).2
    · simp only [ulVtx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        Option.map_eq_some_iff] at h
      obtain ⟨a, ha, -⟩ := h
      rw [List.getElem?_eq_none (by omega)] at ha
      exact absurd ha (by simp)

theorem UR_nil (hs : Good s) (hp : ∀ e < s.E.length, (s.edge e).missing = false) : s.UR = [] := by
  by_contra h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  have h1 := hs.inv.wf.ur e he
  have h2 := hp e (hs.inv.wf.lt e (by simp [he]))
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem ulVtx_last (hs : Good s) :
    ulVtx s s.UL.length = some (s.edge s.active).head := by
  have hne := hs.inv.wf.ne
  have hpos := List.length_pos_iff.mpr hne
  obtain ⟨j, hj⟩ : ∃ j, s.UL.length = j + 1 := ⟨s.UL.length - 1, by omega⟩
  rw [hj, ulVtx_succ j (by omega)]
  congr 2
  unfold KState.active
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
  simp [hj]

theorem not_tail_sink (hs : Good s) (hUR : s.UR = []) {e : ℕ} (he : e < s.E.length)
    (hm : (s.edge e).missing = false) : (s.edge e).tail ≠ (s.edge s.active).head := by
  intro h
  apply hs.inv.snk_pres e he hm
  simp [urV, hUR, h]

/-- The vertices of the upper-left chain are pairwise distinct. -/
theorem ulVtx_inj' (hs : Good s) (hp : ∀ e < s.E.length, (s.edge e).missing = false) {a b v : ℕ}
    (ha : a ≤ s.UL.length) (hb : b ≤ s.UL.length) (h1 : ulVtx s a = some v)
    (h2 : ulVtx s b = some v) : a = b := by
  have hUR := UR_nil hs hp
  have hl : ∀ e ∈ s.UL, e < s.E.length ∧ (s.edge e).missing = false :=
    fun e he => ⟨UL_lt hs he, hp e (UL_lt hs he)⟩
  rcases Nat.lt_or_ge a s.UL.length with ha' | ha'
  · rcases Nat.lt_or_ge b s.UL.length with hb' | hb'
    · rw [ulVtx_tail hs ha'] at h1
      rw [ulVtx_tail hs hb'] at h2
      exact BipolarBusemann.Internal.Quadrant.tails_inj hs.acyc s.UL hl (fun i a b ha hb => UL_chain' hs ha hb)
        (List.getElem?_eq_getElem ha') (List.getElem?_eq_getElem hb')
        ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    · have hb2 : b = s.UL.length := by omega
      subst hb2
      rw [ulVtx_tail hs ha'] at h1
      rw [ulVtx_last hs] at h2
      exact absurd ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        (not_tail_sink hs hUR (UL_lt hs (List.getElem_mem ha')) (hp _ (UL_lt hs (List.getElem_mem ha'))))
  · have ha2 : a = s.UL.length := by omega
    subst ha2
    rcases Nat.lt_or_ge b s.UL.length with hb' | hb'
    · rw [ulVtx_tail hs hb'] at h2
      rw [ulVtx_last hs] at h1
      exact absurd ((Option.some.inj h2).trans (Option.some.inj h1).symm)
        (not_tail_sink hs hUR (UL_lt hs (List.getElem_mem hb')) (hp _ (UL_lt hs (List.getElem_mem hb'))))
    · omega

theorem LL_nil (hs : Good s) (hp : ∀ e < s.E.length, (s.edge e).missing = false) : s.LL = [] := by
  by_contra h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  have h1 := hs.inv.wf.ll e he
  have h2 := hp e (hs.inv.wf.lt e (by simp [he]))
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem not_head_source (hs : Good s) (hLL : s.LL = []) {e : ℕ} (he : e < s.E.length)
    (hm : (s.edge e).missing = false) {v : ℕ} (hv : ulVtx s 0 = some v) : (s.edge e).head ≠ v := by
  intro h
  apply hs.inv.src_pres e he hm
  have hne := hs.inv.wf.ne
  have h0 := ulVtx_zero' (s := s) hne
  rw [hv] at h0
  have h1 : s.UL.headD 0 = s.UL[0]'(List.length_pos_iff.mpr hne) := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (List.length_pos_iff.mpr hne)]
    rfl
  unfold ssV
  rw [h1, hLL]
  simp [h, Option.some.inj h0]

end BipolarUniversality.Section7

end
