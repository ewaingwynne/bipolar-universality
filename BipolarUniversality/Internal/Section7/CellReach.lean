module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cell
public import BipolarBusemann.Internal.KMSW.KMap
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# Reachability inside the cell `M_{0,n}` (packet S7-Z2, item 1)

The literal statement "every vertex of the cell `M_{0,n}` is reachable from `x_0`" is false
(`exists_vertex_not_reachable_from_root`: `stageN ζ 1` with `ζ 0 = Step.face 1 0`).  What the cell
corollaries (Cors 1.12, 1.13, [BG25, Step 3 of Lemma 7.4]) need is proved here by induction over the KMSW
steps (invariants `LowReach`, `UpReach`, preserved by `east` with `UR` empty / non-empty and by `face`):

* `lowReach_stageN`: the tail of every present edge is reachable, along present edges, from a vertex of the
  lower boundary (`IsLowerBdyVtx`);
* `upReach_stageN`: from the head of every present edge a vertex of the upper boundary is reachable.

Consequences in the quiver `StageVtx (stageN ζ n)` (all also for `stage ξ a n`):

* `exists_lower_live_reachable`, `exists_upper_live_reachable`: every vertex carrying a present edge is
  reachable from a *live* (outgoing edge) lower-boundary vertex and reaches a (incoming edge) upper-boundary
  vertex;
* `exists_upper_reachable_of_hasOut` (Cor 1.13 bullet 1) and `exists_lower_reachable_of_hasIn` (bullet 2):
  the witnesses exist and their `XDPKind.sdp.dist` is a natural number;
* `lr_head_reachable_root` (bullet 3): `x_0` reaches every `LR`-head along `LR`;
* `reachable_to_isolated_iff`, `reachable_from_isolated_iff`: a vertex with no present edge is reachable
  only from itself (so `XDPKind.ldp.dist = ⊥` and `XDPKind.sdp.dist = ⊤` for every other pair, see
  `dist_ldp_eq_bot_iff`, `dist_sdp_eq_top_iff`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann

/-- One directed present edge of a KMSW state, as a relation on vertex ids. -/
def PresStep (s : KState) (u v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = u ∧ (s.edge e).head = v

/-- Reachability along present edges (reflexive-transitive closure of `PresStep`). -/
def PReach (s : KState) : ℕ → ℕ → Prop := Relation.ReflTransGen (PresStep s)

/-- `s'` extends `s`: old edges keep their endpoints and stay present. -/
structure Ext (s s' : KState) : Prop where
  len : s.E.length ≤ s'.E.length
  tail : ∀ f < s.E.length, (s'.edge f).tail = (s.edge f).tail
  head : ∀ f < s.E.length, (s'.edge f).head = (s.edge f).head
  pres : ∀ f < s.E.length, (s.edge f).missing = false → (s'.edge f).missing = false

theorem PReach.mono {s s' : KState} (h : Ext s s') {a b : ℕ} (hab : PReach s a b) : PReach s' a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨e, he, hm, ht, hh⟩ := hbc
    exact ih.tail ⟨e, lt_of_lt_of_le he h.len, h.pres e he hm, (h.tail e he).trans ht,
      (h.head e he).trans hh⟩

theorem PReach.of_edge {s : KState} {e : ℕ} (he : e < s.E.length) (hm : (s.edge e).missing = false) :
    PReach s (s.edge e).tail (s.edge e).head :=
  Relation.ReflTransGen.single ⟨e, he, hm, rfl, rfl⟩

theorem FW_preach {s : KState} :
    ∀ {l : List ℕ} {a b : ℕ}, s.FW a l b → (∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) →
      PReach s a b ∧ ∀ e ∈ l, PReach s (s.edge e).tail b ∧ PReach s (s.edge e).head b := by
  intro l
  induction l with
  | nil =>
    intro a b h _
    refine ⟨?_, fun e he => by simp at he⟩
    rw [KState.FW_nil_iff.1 h]; exact Relation.ReflTransGen.refl
  | cons d l ih =>
    intro a b h hp
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih h2 (fun e he => hp e (List.mem_cons_of_mem _ he))
    have hd := hp d List.mem_cons_self
    have step : PReach s a (s.edge d).head := h1 ▸ PReach.of_edge hd.1 hd.2
    refine ⟨step.trans ih1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1 ▸ step.trans ih1, ih1⟩
    · exact ih2 e he


/-! ### Edge records of the three step kinds -/

section Steps

variable {s : KState}

theorem ext_east_cons (hw : KState.WfP s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    Ext s s.stepEast := by
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  refine ⟨hlen.ge, fun f _ => (hth f).1, fun f _ => (hth f).2, fun f _ hm => ?_⟩
  by_cases hfe : f = e
  · subst hfe; exact hem
  · rw [hmiss f hfe]; exact hm

theorem east_nil_old (hUR : s.UR = []) {f : ℕ} (hf : f < s.E.length) :
    s.stepEast.edge f = s.edge f := by
  obtain ⟨hE, -⟩ := KState.stepEast_nil_fields s hUR
  simp [KState.edge_def, hE, List.getElem?_append_left hf]

theorem east_nil_new (hUR : s.UR = []) :
    s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
  obtain ⟨hE, -⟩ := KState.stepEast_nil_fields s hUR
  simp [KState.edge_def, hE]

theorem ext_east_nil (hUR : s.UR = []) : Ext s s.stepEast := by
  obtain ⟨hE, -⟩ := KState.stepEast_nil_fields s hUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
  exact ⟨by omega, fun f hf => by rw [east_nil_old hUR hf], fun f hf => by rw [east_nil_old hUR hf],
    fun f hf hm => by rw [east_nil_old hUR hf]; exact hm⟩

theorem face_old (x y : ℕ) {f : ℕ} (hf : f < s.E.length) :
    (s.stepFace x y).edge f = s.edge f := by
  rw [KState.edge_def, KState.edge_def, KState.stepFace_E]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left hf]

theorem face_nR (x y : ℕ) {i : ℕ} (hi : i < KState.fm s x) :
    (s.stepFace x y).edge (s.E.length + i) =
      ⟨s.nv + i, if i + 1 < KState.fm s x then s.nv + i + 1 else KState.fu s x, true⟩ := by
  rw [KState.edge_def, KState.stepFace_E]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp [KState.faceNR]; omega)]
  simp [KState.faceNR, hi]

theorem face_lam (x y : ℕ) :
    (s.stepFace x y).edge (s.E.length + KState.fm s x) =
      KState.faceLam s.nv (KState.fm s x) y (KState.fu s x) (KState.ft s) := by
  rw [KState.edge_def, KState.stepFace_E]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp [KState.faceNR])]
  simp [KState.faceNR]

theorem face_mR (x y : ℕ) {i : ℕ} (hi : i < y) :
    (s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i) =
      ⟨s.nv + KState.fm s x + i, if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s, true⟩ := by
  rw [KState.edge_def, KState.stepFace_E]
  simp only [List.append_assoc]
  have e : s.E.length + KState.fm s x + 1 + i - s.E.length = KState.fm s x + 1 + i := by omega
  rw [List.getElem?_append_right (by omega), e, List.getElem?_append_right (by simp [KState.faceNR]; omega)]
  have e2 : KState.fm s x + 1 + i - (KState.faceNR s.nv (KState.fm s x) (KState.fu s x)).length = 1 + i := by
    simp only [KState.faceNR, List.length_map, List.length_range]; omega
  rw [e2, List.getElem?_append_right (by simp)]
  simp [KState.faceMR, hi]

theorem ext_face (x y : ℕ) : Ext s (s.stepFace x y) := by
  have hlen : s.E.length ≤ (s.stepFace x y).E.length := by
    rw [KState.stepFace_E]; simp
  exact ⟨hlen, fun f hf => by rw [face_old x y hf], fun f hf => by rw [face_old x y hf],
    fun f hf hm => by rw [face_old x y hf]; exact hm⟩

end Steps


/-! ### The two reachability invariants -/

/-- Every present edge has its tail reachable from a lower-boundary vertex. -/
def LowReach (s : KState) : Prop :=
  ∀ e < s.E.length, (s.edge e).missing = false →
    ∃ x, IsLowerBdyVtx s x ∧ PReach s x (s.edge e).tail

/-- From the head of every present edge an upper-boundary vertex is reachable. -/
def UpReach (s : KState) : Prop :=
  ∀ e < s.E.length, (s.edge e).missing = false →
    ∃ y, IsUpperBdyVtx s y ∧ PReach s (s.edge e).head y

section Aux

variable {s : KState}

theorem IsLowerBdyVtx.mono {s s' : KState} (hw : KState.WfP s) (h : Ext s s')
    (hsub : ∀ e, e ∈ s.LL ++ s.LR → e ∈ s'.LL ++ s'.LR) {v : ℕ} (hv : IsLowerBdyVtx s v) :
    IsLowerBdyVtx s' v := by
  obtain ⟨e, he, hv⟩ := hv
  have hl : e < s.E.length := by
    rcases List.mem_append.1 he with he | he
    · exact hw.ll_lt e he
    · exact hw.lr_lt e he
  exact ⟨e, hsub e he, by rw [h.tail e hl, h.head e hl]; exact hv⟩

theorem IsUpperBdyVtx.mono {s s' : KState} (hw : KState.WfP s) (h : Ext s s')
    (hsub : ∀ e, e ∈ s.UL ++ s.UR → e ∈ s'.UL ++ s'.UR) {v : ℕ} (hv : IsUpperBdyVtx s v) :
    IsUpperBdyVtx s' v := by
  obtain ⟨e, he, hv⟩ := hv
  have hl : e < s.E.length := by
    rcases List.mem_append.1 he with he | he
    · exact hw.ul_lt e he
    · exact hw.ur_lt e he
  exact ⟨e, hsub e he, by rw [h.tail e hl, h.head e hl]; exact hv⟩

theorem isLower_srcVtx (hg : KState.Good s) : IsLowerBdyVtx s (srcVtx s) :=
  (mem_lowerBdyVtxList_iff hg _).1 (by simp [lowerBdyVtxList])

theorem ul_fw (hg : KState.Good s) : s.FW (srcVtx s) s.UL (s.edge s.active).head := by
  obtain ⟨t1, t2, b, h1, -⟩ := geo_data hg.geo hg.inv.wf.ne
  rwa [KState.FW.head_active hg.inv.wf.ne h1]

theorem ul_present (hw : KState.WfP s) : ∀ e ∈ s.UL, e < s.E.length ∧ (s.edge e).missing = false :=
  fun e he => ⟨hw.ul_lt e he, hw.ul e he⟩

theorem ul_preach (hg : KState.Good s) : PReach s (srcVtx s) (s.edge s.active).head :=
  (FW_preach (ul_fw hg) (ul_present hg.inv.wf)).1

/-- The prefix of `UL` reaches the tail of the first consumed edge. -/
theorem ul_prefix_preach (hg : KState.Good s) {j : ℕ} (hj : j < s.UL.length) :
    PReach s (srcVtx s) (s.edge ((s.UL.drop j).headD 0)).tail := by
  have h := ul_fw hg
  rw [← List.take_append_drop j s.UL, KState.FW_append_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨d, l, hd⟩ : ∃ d l, s.UL.drop j = d :: l :=
    ⟨s.UL[j], s.UL.drop (j + 1), List.drop_eq_getElem_cons hj⟩
  rw [hd] at h2 ⊢
  have hc : (s.edge d).tail = c := (KState.FW_cons_iff.1 h2).1
  simp only [List.headD_cons, hc]
  exact (FW_preach h1 (fun e he => ul_present hg.inv.wf e (List.mem_of_mem_take he))).1

/-- The tail of the first `UR` edge is the head of the active edge. -/
theorem ur_first_tail (hi : KState.Inv s) {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') :
    (s.edge e).tail = (s.edge s.active).head := by
  have h := hi.ur_chain
  simp only [KState.urV, hUR, List.map_cons] at h
  rw [List.dropLast_cons_cons] at h
  exact (List.cons.inj h).1

end Aux


section LowStep

variable {s : KState}

theorem lowReach_east_cons (hg : KState.Good s) (hL : LowReach s) {e0 : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e0 :: UR') : LowReach s.stepEast := by
  have hw := hg.inv.wf
  have hE := ext_east_cons hw hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  obtain ⟨-, -, -, hLR', hLL', -⟩ := KState.stepEast_cons_fields s e0 UR' hUR
  have hsub : ∀ e, e ∈ s.LL ++ s.LR → e ∈ s.stepEast.LL ++ s.stepEast.LR := by
    intro e he; rwa [hLL', hLR']
  intro f hf hfm
  have hf' : f < s.E.length := by rwa [hlen] at hf
  by_cases hfe : f = e0
  · subst hfe
    refine ⟨srcVtx s, IsLowerBdyVtx.mono hw hE hsub (isLower_srcVtx hg), ?_⟩
    rw [hE.tail f hf', ur_first_tail hg.inv hUR]
    exact PReach.mono hE (ul_preach hg)
  · rw [hmiss f hfe] at hfm
    obtain ⟨x, hx, hxr⟩ := hL f hf' hfm
    exact ⟨x, IsLowerBdyVtx.mono hw hE hsub hx, by rw [hE.tail f hf']; exact PReach.mono hE hxr⟩

theorem lowReach_east_nil (hg : KState.Good s) (hL : LowReach s) (hUR : s.UR = []) :
    LowReach s.stepEast := by
  have hw := hg.inv.wf
  have hE := ext_east_nil hUR
  obtain ⟨hE', -, -, hLR', hLL', -⟩ := KState.stepEast_nil_fields s hUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE']
  have hsub : ∀ e, e ∈ s.LL ++ s.LR → e ∈ s.stepEast.LL ++ s.stepEast.LR := by
    intro e he
    rw [hLL', hLR']
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_append_left _ he)
  intro f hf hfm
  rw [hlen] at hf
  by_cases hfl : f < s.E.length
  · have hfm' : (s.edge f).missing = false := by rw [← east_nil_old hUR hfl]; exact hfm
    obtain ⟨x, hx, hxr⟩ := hL f hfl hfm'
    exact ⟨x, IsLowerBdyVtx.mono hw hE hsub hx, by rw [hE.tail f hfl]; exact PReach.mono hE hxr⟩
  · have : f = s.E.length := by omega
    subst this
    refine ⟨srcVtx s, IsLowerBdyVtx.mono hw hE hsub (isLower_srcVtx hg), ?_⟩
    rw [east_nil_new hUR]
    exact PReach.mono hE (ul_preach hg)

theorem face_new_present {x y f : ℕ} (hf : f < (s.stepFace x y).E.length) (hfo : ¬ f < s.E.length)
    (hm : ((s.stepFace x y).edge f).missing = false) : f = s.E.length + KState.fm s x := by
  rw [KState.face_len] at hf
  by_contra hne
  by_cases h1 : f < s.E.length + KState.fm s x
  · obtain ⟨i, rfl⟩ : ∃ i, f = s.E.length + i := ⟨f - s.E.length, by omega⟩
    rw [face_nR x y (by omega)] at hm
    simp at hm
  · obtain ⟨i, rfl⟩ : ∃ i, f = s.E.length + KState.fm s x + 1 + i :=
      ⟨f - (s.E.length + KState.fm s x + 1), by omega⟩
    rw [face_mR x y (by omega)] at hm
    simp at hm

theorem lowReach_face (hg : KState.Good s) (hL : LowReach s) (x y : ℕ) :
    LowReach (s.stepFace x y) := by
  have hw := hg.inv.wf
  have hE := ext_face (s := s) x y
  have hsub : ∀ e, e ∈ s.LL ++ s.LR → e ∈ (s.stepFace x y).LL ++ (s.stepFace x y).LR := by
    intro e he
    rw [KState.stepFace_LL, KState.stepFace_LR]
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  intro f hf hfm
  by_cases hfl : f < s.E.length
  · rw [face_old x y hfl] at hfm
    obtain ⟨x', hx, hxr⟩ := hL f hfl hfm
    exact ⟨x', IsLowerBdyVtx.mono hw hE hsub hx, by rw [hE.tail f hfl]; exact PReach.mono hE hxr⟩
  · have hf0 := face_new_present hf hfl hfm
    subst hf0
    rw [face_lam x y, KState.faceLam]
    by_cases hm : 0 < KState.fm s x
    · refine ⟨s.nv, ⟨s.E.length + 0, ?_, Or.inl ?_⟩, ?_⟩
      · rw [KState.stepFace_LL]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_range.2 hm, rfl⟩))
      · rw [face_nR x y hm]; simp
      · simp only [hm, ite_true]; exact Relation.ReflTransGen.refl
    · refine ⟨srcVtx s, IsLowerBdyVtx.mono hw hE hsub (isLower_srcVtx hg), ?_⟩
      simp only [hm, ite_false]
      have hj : KState.fj s x < s.UL.length := KState.faceJ_lt x (List.length_pos_iff.2 hw.ne)
      exact PReach.mono hE (ul_prefix_preach hg hj)

end LowStep


section UpStep

variable {s : KState}

theorem lowReach_init : LowReach KState.init := by
  intro e he hm
  have h0 : e = 0 := by simpa [KState.init] using he
  subst h0
  have hedge : KState.init.edge 0 = ⟨0, 1, false⟩ := by simp [KState.edge_def, KState.init]
  refine ⟨0, ⟨0, by simp [KState.init], Or.inl (by rw [hedge])⟩, ?_⟩
  rw [hedge]; exact Relation.ReflTransGen.refl

theorem upReach_init : UpReach KState.init := by
  intro e he hm
  have h0 : e = 0 := by simpa [KState.init] using he
  subst h0
  have hedge : KState.init.edge 0 = ⟨0, 1, false⟩ := by simp [KState.edge_def, KState.init]
  refine ⟨1, ⟨0, by simp [KState.init], Or.inr (by rw [hedge])⟩, ?_⟩
  rw [hedge]; exact Relation.ReflTransGen.refl

theorem upReach_east_cons (hg : KState.Good s) (hU : UpReach s) {e0 : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e0 :: UR') : UpReach s.stepEast := by
  have hw := hg.inv.wf
  have hE := ext_east_cons hw hUR
  obtain ⟨hth, hmiss, hlen, hem⟩ := KState.stepEast_cons_edge hw hUR
  obtain ⟨-, hUL', hUR'', -⟩ := KState.stepEast_cons_fields s e0 UR' hUR
  have hsub : ∀ e, e ∈ s.UL ++ s.UR → e ∈ s.stepEast.UL ++ s.stepEast.UR := by
    intro e he
    rw [hUL', hUR'']
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · rw [hUR] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact List.mem_append_right _ he
  intro f hf hfm
  have hf' : f < s.E.length := by rwa [hlen] at hf
  by_cases hfe : f = e0
  · subst hfe
    refine ⟨(s.stepEast.edge f).head, ⟨f, ?_, Or.inr rfl⟩, Relation.ReflTransGen.refl⟩
    rw [hUL']
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · rw [hmiss f hfe] at hfm
    obtain ⟨y, hy, hyr⟩ := hU f hf' hfm
    exact ⟨y, IsUpperBdyVtx.mono hw hE hsub hy, by rw [hE.head f hf']; exact PReach.mono hE hyr⟩

theorem upReach_east_nil (hg : KState.Good s) (hU : UpReach s) (hUR : s.UR = []) :
    UpReach s.stepEast := by
  have hw := hg.inv.wf
  have hE := ext_east_nil hUR
  obtain ⟨hE', hUL', hUR'', -⟩ := KState.stepEast_nil_fields s hUR
  have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE']
  have hsub : ∀ e, e ∈ s.UL ++ s.UR → e ∈ s.stepEast.UL ++ s.stepEast.UR := by
    intro e he
    rw [hUL', hUR'']
    rw [hUR] at he
    simp only [List.append_nil, List.mem_append] at he ⊢
    exact Or.inl he
  intro f hf hfm
  rw [hlen] at hf
  by_cases hfl : f < s.E.length
  · have hfm' : (s.edge f).missing = false := by rw [← east_nil_old hUR hfl]; exact hfm
    obtain ⟨y, hy, hyr⟩ := hU f hfl hfm'
    exact ⟨y, IsUpperBdyVtx.mono hw hE hsub hy, by rw [hE.head f hfl]; exact PReach.mono hE hyr⟩
  · have : f = s.E.length := by omega
    subst this
    refine ⟨(s.stepEast.edge s.E.length).head, ⟨s.E.length, ?_, Or.inr rfl⟩, Relation.ReflTransGen.refl⟩
    rw [hUL']
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The consumed part of `UL` reaches the terminal vertex of the active edge. -/
theorem ul_drop_preach (hg : KState.Good s) (j : ℕ) :
    ∀ g ∈ s.UL.drop j, PReach s (s.edge g).tail (KState.ft s) ∧ PReach s (s.edge g).head (KState.ft s) := by
  have h := ul_fw hg
  rw [← List.take_append_drop j s.UL, KState.FW_append_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact (FW_preach h2 (fun e he => ul_present hg.inv.wf e (List.mem_of_mem_drop he))).2

theorem isUpper_ft_face (x y : ℕ) : IsUpperBdyVtx (s.stepFace x y) (KState.ft s) := by
  by_cases hy : 0 < y
  · refine ⟨s.E.length + KState.fm s x + 1 + (y - 1), ?_, Or.inr ?_⟩
    · rw [KState.stepFace_UR]
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨y - 1, List.mem_range.2 (by omega), rfl⟩))
    · rw [face_mR x y (by omega)]
      simp [show ¬ (y - 1 + 1 < y) by omega]
  · refine ⟨s.E.length + KState.fm s x, ?_, Or.inr ?_⟩
    · rw [KState.stepFace_UL]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · rw [face_lam x y, KState.faceLam]
      simp [hy]

theorem upReach_face (hg : KState.Good s) (hU : UpReach s) (x y : ℕ) :
    UpReach (s.stepFace x y) := by
  have hw := hg.inv.wf
  have hE := ext_face (s := s) x y
  intro f hf hfm
  by_cases hfl : f < s.E.length
  · rw [face_old x y hfl] at hfm
    obtain ⟨y0, ⟨g, hg1, hv⟩, hr⟩ := hU f hfl hfm
    have hgl : g < s.E.length := by
      rcases List.mem_append.1 hg1 with h | h
      · exact hw.ul_lt g h
      · exact hw.ur_lt g h
    have hv' : (s.stepFace x y).edge g = s.edge g := face_old x y hgl
    have hr' : PReach (s.stepFace x y) (s.stepFace x y |>.edge f).head y0 := by
      rw [hE.head f hfl]; exact PReach.mono hE hr
    have keep : g ∈ (s.stepFace x y).UL ++ (s.stepFace x y).UR →
        ∃ y', IsUpperBdyVtx (s.stepFace x y) y' ∧ PReach (s.stepFace x y) (s.stepFace x y |>.edge f).head y' :=
      fun hm => ⟨y0, ⟨g, hm, by rw [hv']; exact hv⟩, hr'⟩
    rcases List.mem_append.1 hg1 with hgUL | hgUR
    · have hsp : g ∈ s.UL.take (KState.fj s x) ∨ g ∈ s.UL.drop (KState.fj s x) := by
        rw [← List.mem_append, List.take_append_drop]; exact hgUL
      rcases hsp with h | h
      · refine keep ?_
        rw [KState.stepFace_UL]
        exact List.mem_append_left _ (List.mem_append_left _ h)
      · obtain ⟨h1, h2⟩ := ul_drop_preach hg (KState.fj s x) g h
        refine ⟨KState.ft s, isUpper_ft_face x y, hr'.trans (PReach.mono hE ?_)⟩
        rcases hv with hv | hv
        · rw [← hv]; exact h1
        · rw [← hv]; exact h2
    · refine keep ?_
      rw [KState.stepFace_UR]
      exact List.mem_append_right _ (by
        rw [KState.stepFace_UR] at *; exact List.mem_append_right _ hgUR)
  · have hf0 := face_new_present hf hfl hfm
    subst hf0
    refine ⟨((s.stepFace x y).edge (s.E.length + KState.fm s x)).head,
      ⟨s.E.length + KState.fm s x, ?_, Or.inr rfl⟩, Relation.ReflTransGen.refl⟩
    rw [KState.stepFace_UL]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

end UpStep


/-! ### Invariants along runs -/

section Run

variable {s : KState}

theorem reach_step (hg : KState.Good s) (hL : LowReach s) (hU : UpReach s) (t : Step) :
    LowReach (s.step t) ∧ UpReach (s.step t) := by
  cases t with
  | east =>
    change LowReach s.stepEast ∧ UpReach s.stepEast
    cases hUR : s.UR with
    | nil => exact ⟨lowReach_east_nil hg hL hUR, upReach_east_nil hg hU hUR⟩
    | cons e UR' => exact ⟨lowReach_east_cons hg hL hUR, upReach_east_cons hg hU hUR⟩
  | face x y => exact ⟨lowReach_face hg hL x y, upReach_face hg hU x y⟩

theorem reach_runSteps (w : List Step) : LowReach (runSteps w) ∧ UpReach (runSteps w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨lowReach_init, upReach_init⟩
  | append_singleton w t ih =>
    rw [runSteps_append_singleton]
    exact reach_step (KState.good_runSteps w) ih.1 ih.2 t

/-- Every present edge of the cell `stageN ζ n` has its tail reachable (along present edges) from a
vertex of the lower boundary. -/
theorem lowReach_stageN (ζ : ℕ → Step) (n : ℕ) : LowReach (stageN ζ n) := by
  rw [stageN_eq_runSteps]; exact (reach_runSteps _).1

/-- From the head of every present edge of `stageN ζ n` a vertex of the upper boundary is reachable. -/
theorem upReach_stageN (ζ : ℕ → Step) (n : ℕ) : UpReach (stageN ζ n) := by
  rw [stageN_eq_runSteps]; exact (reach_runSteps _).2

end Run


/-! ### From `PReach` to the quiver `StageVtx` -/

section Quiv

variable {s : KState}

theorem hasOut_of_preach_ne {a b : ℕ} (h : PReach s a b) (hne : a ≠ b) : HasOutEdge s a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hm, ht, hh⟩, -⟩
  · exact absurd h hne
  · exact ⟨e, he, hm, ht⟩

theorem hasIn_of_preach_ne {a b : ℕ} (h : PReach s a b) (hne : a ≠ b) : HasInEdge s b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, ⟨e, he, hm, ht, hh⟩⟩
  · exact absurd h.symm hne
  · exact ⟨e, he, hm, hh⟩

theorem preach_reachable (hw : KState.WfP s) (x : StageVtx s) {b : ℕ} (h : PReach s x.1 b) :
    ∃ y : StageVtx s, y.1 = b ∧ Quiver.Reachable x y := by
  induction h with
  | refl => exact ⟨x, rfl, ⟨Quiver.Path.nil⟩⟩
  | @tail c d _ hcd ih =>
    obtain ⟨c', hc', ⟨p⟩⟩ := ih
    obtain ⟨e, he, hm, ht, hh⟩ := hcd
    have hd : d < s.nv := hh ▸ (hw.edge_lt he).2
    refine ⟨⟨d, hd⟩, rfl, ⟨p.cons ?_⟩⟩
    exact ⟨e, he, hm, ht.trans hc'.symm, hh⟩

/-- Reachability along present edges, read in the quiver `StageVtx s`. -/
theorem reachable_of_preach (hw : KState.WfP s) (x y : StageVtx s) (h : PReach s x.1 y.1) :
    Quiver.Reachable x y := by
  obtain ⟨y', hy', hr⟩ := preach_reachable hw x h
  rwa [show y = y' from Subtype.ext hy'.symm]

theorem preach_of_reachable {x y : StageVtx s} (h : Quiver.Reachable x y) : PReach s x.1 y.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons c d p e ih => exact ih.tail ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩

theorem reachable_iff_preach (hw : KState.WfP s) (x y : StageVtx s) :
    Quiver.Reachable x y ↔ PReach s x.1 y.1 :=
  ⟨preach_of_reachable, reachable_of_preach hw x y⟩

/-- A reachable pair is either equal or starts with an outgoing edge. -/
theorem reachable_hasOut {x y : StageVtx s} (h : Quiver.Reachable x y) (hne : x ≠ y) :
    HasOutEdge s x.1 :=
  hasOut_of_preach_ne (preach_of_reachable h) (fun h' => hne (Subtype.ext h'))

theorem reachable_hasIn {x y : StageVtx s} (h : Quiver.Reachable x y) (hne : x ≠ y) :
    HasInEdge s y.1 :=
  hasIn_of_preach_ne (preach_of_reachable h) (fun h' => hne (Subtype.ext h'))

/-- A vertex carrying no present edge is isolated: it is reachable only from itself. -/
theorem reachable_to_isolated_iff {x v : StageVtx s} (hin : ¬ HasInEdge s v.1) :
    Quiver.Reachable x v ↔ x = v :=
  ⟨fun h => by_contra fun hne => hin (reachable_hasIn h hne), fun h => h ▸ ⟨Quiver.Path.nil⟩⟩

theorem reachable_from_isolated_iff {v y : StageVtx s} (hout : ¬ HasOutEdge s v.1) :
    Quiver.Reachable v y ↔ v = y :=
  ⟨fun h => by_contra fun hne => hout (reachable_hasOut h hne), fun h => h ▸ ⟨Quiver.Path.nil⟩⟩

end Quiv

section Dist

variable {V : Type*} [Quiver V]

theorem dist_ldp_eq_bot_iff (a b : V) :
    XDPKind.dist XDPKind.ldp a b = ⊥ ↔ ¬ Quiver.Reachable a b :=
  DirectedDistances.ldp_eq_bot_iff_not_reachable

theorem dist_sdp_eq_top_iff (a b : V) :
    XDPKind.dist XDPKind.sdp a b = (((⊤ : ℕ∞)) : WithBot ℕ∞) ↔ ¬ Quiver.Reachable a b := by
  change (((DirectedDistances.sdp a b : ℕ∞)) : WithBot ℕ∞) = (((⊤ : ℕ∞)) : WithBot ℕ∞) ↔ _
  rw [WithBot.coe_inj]
  exact DirectedDistances.sdp_eq_top_iff_not_reachable

/-- The shortest-path distance between reachable vertices is a natural number. -/
theorem exists_dist_sdp_eq_nat {a b : V} (h : Quiver.Reachable a b) :
    ∃ k : ℕ, XDPKind.dist XDPKind.sdp a b = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp h
  exact ⟨p.length, by change (((DirectedDistances.sdp a b : ℕ∞)) : WithBot ℕ∞) = _; rw [← hp]⟩

end Dist


/-! ### The cell `M_{0,n}` -/

section Cell

variable (ζ : ℕ → Step) (n : ℕ)

theorem FW_preach_from {s : KState} :
    ∀ {l : List ℕ} {a b : ℕ}, s.FW a l b → (∀ e ∈ l, e < s.E.length ∧ (s.edge e).missing = false) →
      ∀ e ∈ l, PReach s a (s.edge e).head := by
  intro l
  induction l with
  | nil => intro a b _ _ e he; simp at he
  | cons d l ih =>
    intro a b h hp e he
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hd := hp d List.mem_cons_self
    have step : PReach s a (s.edge d).head := h1 ▸ PReach.of_edge hd.1 hd.2
    rcases List.mem_cons.1 he with rfl | he
    · exact step
    · exact step.trans (ih h2 (fun e he => hp e (List.mem_cons_of_mem _ he)) e he)

/-- For every present edge, a *live* lower-boundary vertex (one with an outgoing edge) reaches its tail. -/
theorem lower_live_tail {e : ℕ} (he : e < (stageN ζ n).E.length)
    (hm : ((stageN ζ n).edge e).missing = false) :
    ∃ a, IsLowerBdyVtx (stageN ζ n) a ∧ HasOutEdge (stageN ζ n) a ∧
      PReach (stageN ζ n) a ((stageN ζ n).edge e).tail := by
  obtain ⟨a, ha, hr⟩ := lowReach_stageN ζ n e he hm
  refine ⟨a, ha, ?_, hr⟩
  by_cases hae : a = ((stageN ζ n).edge e).tail
  · exact ⟨e, he, hm, hae.symm⟩
  · exact hasOut_of_preach_ne hr hae

/-- For every present edge, a *live* upper-boundary vertex (one with an incoming edge) is reachable from
its head. -/
theorem upper_live_head {e : ℕ} (he : e < (stageN ζ n).E.length)
    (hm : ((stageN ζ n).edge e).missing = false) :
    ∃ b, IsUpperBdyVtx (stageN ζ n) b ∧ HasInEdge (stageN ζ n) b ∧
      PReach (stageN ζ n) ((stageN ζ n).edge e).head b := by
  obtain ⟨b, hb, hr⟩ := upReach_stageN ζ n e he hm
  refine ⟨b, hb, ?_, hr⟩
  by_cases hbe : ((stageN ζ n).edge e).head = b
  · exact ⟨e, he, hm, hbe⟩
  · exact hasIn_of_preach_ne hr hbe

/-- Every vertex of the cell carrying a present edge is reachable from a live vertex of the lower boundary. -/
theorem exists_lower_live_reachable (v : StageVtx (stageN ζ n))
    (hv : HasOutEdge (stageN ζ n) v.1 ∨ HasInEdge (stageN ζ n) v.1) :
    ∃ x : StageVtx (stageN ζ n), IsLowerBdyVtx (stageN ζ n) x.1 ∧ HasOutEdge (stageN ζ n) x.1 ∧
      Quiver.Reachable x v := by
  have hg := KState.good_stageN ζ n
  have hw := hg.inv.wf
  have key : ∀ {a : ℕ}, IsLowerBdyVtx (stageN ζ n) a → PReach (stageN ζ n) a v.1 →
      ∃ x : StageVtx (stageN ζ n), x.1 = a ∧ Quiver.Reachable x v := fun {a} ha hr =>
    ⟨⟨a, IsLowerBdyVtx.lt_nv hg ha⟩, rfl, reachable_of_preach hw _ v hr⟩
  rcases hv with ⟨e, he, hm, ht⟩ | ⟨e, he, hm, hh⟩
  · obtain ⟨a, ha, hout, hr⟩ := lower_live_tail ζ n he hm
    rw [ht] at hr
    obtain ⟨x, rfl, hx⟩ := key ha hr
    exact ⟨x, ha, hout, hx⟩
  · obtain ⟨a, ha, hout, hr⟩ := lower_live_tail ζ n he hm
    have hr' : PReach (stageN ζ n) a v.1 := by
      rw [← hh]; exact hr.trans (PReach.of_edge he hm)
    obtain ⟨x, rfl, hx⟩ := key ha hr'
    exact ⟨x, ha, hout, hx⟩

/-- Every vertex of the cell carrying a present edge reaches a live vertex of the upper boundary. -/
theorem exists_upper_live_reachable (v : StageVtx (stageN ζ n))
    (hv : HasOutEdge (stageN ζ n) v.1 ∨ HasInEdge (stageN ζ n) v.1) :
    ∃ y : StageVtx (stageN ζ n), IsUpperBdyVtx (stageN ζ n) y.1 ∧ HasInEdge (stageN ζ n) y.1 ∧
      Quiver.Reachable v y := by
  have hg := KState.good_stageN ζ n
  have hw := hg.inv.wf
  have key : ∀ {b : ℕ}, IsUpperBdyVtx (stageN ζ n) b → PReach (stageN ζ n) v.1 b →
      ∃ y : StageVtx (stageN ζ n), y.1 = b ∧ Quiver.Reachable v y := fun {b} hb hr =>
    ⟨⟨b, IsUpperBdyVtx.lt_nv hg hb⟩, rfl, reachable_of_preach hw v _ hr⟩
  rcases hv with ⟨e, he, hm, ht⟩ | ⟨e, he, hm, hh⟩
  · obtain ⟨b, hb, hin, hr⟩ := upper_live_head ζ n he hm
    have hr' : PReach (stageN ζ n) v.1 b := by
      rw [← ht]; exact (PReach.of_edge he hm).trans hr
    obtain ⟨y, rfl, hy⟩ := key hb hr'
    exact ⟨y, hb, hin, hy⟩
  · obtain ⟨b, hb, hin, hr⟩ := upper_live_head ζ n he hm
    rw [hh] at hr
    obtain ⟨y, rfl, hy⟩ := key hb hr
    exact ⟨y, hb, hin, hy⟩

/-- Cor 1.13, bullet 1 (reachability part): a vertex with an outgoing edge reaches a (live) vertex of the
upper boundary, so `XDPKind.sdp.dist` to it is a natural number. -/
theorem exists_upper_reachable_of_hasOut (x : StageVtx (stageN ζ n))
    (hx : HasOutEdge (stageN ζ n) x.1) :
    ∃ y : StageVtx (stageN ζ n), IsUpperBdyVtx (stageN ζ n) y.1 ∧ HasInEdge (stageN ζ n) y.1 ∧
      Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨y, hy, hin, hr⟩ := exists_upper_live_reachable ζ n x (Or.inl hx)
  exact ⟨y, hy, hin, hr, exists_dist_sdp_eq_nat hr⟩

/-- Cor 1.13, bullet 2 (reachability part): a vertex with an incoming edge is reached from a (live) vertex
of the lower boundary. -/
theorem exists_lower_reachable_of_hasIn (y : StageVtx (stageN ζ n))
    (hy : HasInEdge (stageN ζ n) y.1) :
    ∃ x : StageVtx (stageN ζ n), IsLowerBdyVtx (stageN ζ n) x.1 ∧ HasOutEdge (stageN ζ n) x.1 ∧
      Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨x, hx, hout, hr⟩ := exists_lower_live_reachable ζ n y (Or.inr hy)
  exact ⟨x, hx, hout, hr, exists_dist_sdp_eq_nat hr⟩

/-- The root `x_0` reaches every head of the lower-right boundary `LR` along `LR` itself. -/
theorem lr_head_reachable_root (x y : StageVtx (stageN ζ n))
    (hx : x.1 = ((stageN ζ n).edge 0).tail) (hy : IsLRHeadVtx (stageN ζ n) y.1) :
    Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have hg := KState.good_stageN ζ n
  have hw := hg.inv.wf
  obtain ⟨t1, t2, b, h1, h2, h3, h4⟩ := geo_data hg.geo hw.ne
  -- `LR` starts with the root edge, so `b` is the tail of edge `0`
  have hpre := lemma_2_7_mono_LR ζ (Nat.zero_le n)
  have hLR0 : (stageN ζ 0).LR = [0] := by simp [stageN, KState.init]
  rw [hLR0] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  rw [← hrest] at h4
  have hb : (((stageN ζ n)).edge 0).tail = b := (KState.FW_cons_iff.1 h4).1
  obtain ⟨e, he, hye⟩ := hy
  have hpres : ∀ e ∈ (stageN ζ n).LR, e < (stageN ζ n).E.length ∧ ((stageN ζ n).edge e).missing = false :=
    fun e he => ⟨hw.lr_lt e he, hw.lr e he⟩
  have hr := FW_preach_from h4 (fun e he' => hpres e (hrest ▸ he')) e (hrest ▸ he)
  have hr' : PReach (stageN ζ n) x.1 y.1 := by rw [hx, hb, ← hye]; exact hr
  have hq := reachable_of_preach hw x y hr'
  exact ⟨hq, exists_dist_sdp_eq_nat hq⟩

end Cell


/-! ### `stage ξ a n` forms and the failure of literal reachability from the root -/

section Plane

variable (ξ : ℤ → Step) (a : ℤ) (n : ℕ)

theorem lowReach_stage : LowReach (stage ξ a n) := lowReach_stageN _ n
theorem upReach_stage : UpReach (stage ξ a n) := upReach_stageN _ n

theorem exists_upper_reachable_of_hasOut_stage (x : StageVtx (stage ξ a n))
    (hx : HasOutEdge (stage ξ a n) x.1) :
    ∃ y : StageVtx (stage ξ a n), IsUpperBdyVtx (stage ξ a n) y.1 ∧ HasInEdge (stage ξ a n) y.1 ∧
      Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  exists_upper_reachable_of_hasOut (shiftSeq ξ a) n x hx

theorem exists_lower_reachable_of_hasIn_stage (y : StageVtx (stage ξ a n))
    (hy : HasInEdge (stage ξ a n) y.1) :
    ∃ x : StageVtx (stage ξ a n), IsLowerBdyVtx (stage ξ a n) x.1 ∧ HasOutEdge (stage ξ a n) x.1 ∧
      Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  exists_lower_reachable_of_hasIn (shiftSeq ξ a) n y hy

theorem lr_head_reachable_root_stage (x y : StageVtx (stage ξ a n))
    (hx : x.1 = ((stage ξ a n).edge 0).tail) (hy : IsLRHeadVtx (stage ξ a n) y.1) :
    Quiver.Reachable x y ∧
      ∃ k : ℕ, XDPKind.dist XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  lr_head_reachable_root (shiftSeq ξ a) n x y hx hy

end Plane

/-- The literal statement "every vertex of the cell is reachable from `x_0`" is false: in
`stageN ζ 1` with `ζ 0 = Step.face 1 0` the vertex `2` (a live vertex of the lower-left boundary) has
only the outgoing edge `2 → 1`. -/
theorem exists_vertex_not_reachable_from_root :
    ∃ (ζ : ℕ → Step) (n : ℕ) (x v : StageVtx (stageN ζ n)),
      x.1 = ((stageN ζ n).edge 0).tail ∧ ¬ Quiver.Reachable x v := by
  let ζ : ℕ → Step := fun _ => Step.face 1 0
  have hE : (stageN ζ 1).E = [⟨0, 1, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩] := by decide
  have hnv : (stageN ζ 1).nv = 3 := by decide
  refine ⟨ζ, 1, ⟨0, by omega⟩, ⟨2, by omega⟩, (root_tail_eq_zero ζ 1).symm, fun h => ?_⟩
  have hp := preach_of_reachable h
  have key : ∀ b, PReach (stageN ζ 1) 0 b → b ≤ 1 := by
    intro b hb
    induction hb with
    | refl => omega
    | tail _ hcd ih =>
      obtain ⟨e, he, hm, ht, hh⟩ := hcd
      rw [hE] at he
      simp only [List.length_cons, List.length_nil] at he
      have he3 : e < 3 := by omega
      rw [KState.edge_of_lt _ (by rw [hE]; simpa using he3)] at ht hh hm
      interval_cases e <;> simp [hE] at ht hh hm <;> omega
  have := key 2 hp
  omega

end BipolarUniversality.Section7
