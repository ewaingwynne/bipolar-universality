module

public import BipolarUniversality.Internal.Section7.ReversalComm
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.KMSW.InvFace
public import BipolarBusemann.Internal.KMSW.InvEast
public import BipolarBusemann.Internal.KMSW.FaceFields
public import BipolarBusemann.Internal.KMSW.Reach

/-!
# Reversal, bridge from `KState` to the id-free model (packet S7-R, part 3)

`toMS s` records the edge records of a KMSW state `s` as vertex-name pairs. For reachable states,
`toMS (s.step t) = back t (toMS s)`, hence `toMS (runSteps w) = backRun initMS w`, and the model theorem
`main_ms` gives `toMS (runSteps (revW w)) ~ Rv (toMS (runSteps w))`.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann

/-- The record of edge `e` of the state `s`, with vertex ids as `inl` names. -/
def recOf (s : KState) (e : ℕ) : Rec :=
  (Sum.inl (s.edge e).tail, Sum.inl (s.edge e).head)

/-- Multiset of the records of the present (non-missing) edges. -/
def presQ (s : KState) : Multiset Rec :=
  ∑ e ∈ Finset.range s.E.length,
    if (s.edge e).missing = false then ({recOf s e} : Multiset Rec) else 0

/-- The id-free model of a KMSW state. -/
def toMS (s : KState) : MS :=
  ⟨s.nv, 0, s.UL.map (recOf s), s.UR.map (recOf s), s.LR.map (recOf s), s.LL.map (recOf s),
    presQ s⟩

theorem toMS_init : toMS KState.init = initMS := by
  simp [toMS, presQ, KState.init, initMS, recOf, KState.edge]

theorem actHead_toMS {s : KState} (h : s.UL ≠ []) :
    actHead (s.UL.map (recOf s)) = Sum.inl (s.edge s.active).head := by
  obtain ⟨l, a, hl⟩ := List.eq_nil_or_concat s.UL |>.resolve_left h
  have : s.active = a := by simp [KState.active, hl]
  rw [this, hl]
  simp [actHead, recOf]


theorem recOf_east_cons {s : KState} {e : ℕ} {UR' : List ℕ} (hUR : s.UR = e :: UR') (f : ℕ) :
    recOf s.stepEast f = recOf s f := by
  obtain ⟨hE, -⟩ := KState.stepEast_cons_fields s e UR' hUR
  unfold recOf
  rw [KState.edge_of_E_eq s _ hE f]
  split_ifs <;> simp_all

theorem toMS_stepEast_cons {s : KState} (h : KState.Inv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : toMS s.stepEast = backEast (toMS s) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, -⟩ := KState.stepEast_cons_fields s e UR' hUR
  have hr := recOf_east_cons hUR
  have hrf : recOf s.stepEast = recOf s := funext hr
  have he : e < s.E.length := h.wf.lt e (by simp [hUR])
  have hm : (s.edge e).missing = true := h.wf.ur e (by simp [hUR])
  have hlen : s.stepEast.E.length = s.E.length := by simp [hE]
  have hQ : presQ s.stepEast = presQ s + {recOf s e} := by
    unfold presQ
    rw [hlen]
    have hmem : e ∈ Finset.range s.E.length := Finset.mem_range.mpr he
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have h1 : ∀ f ∈ (Finset.range s.E.length).erase e,
        (if (s.stepEast.edge f).missing = false then ({recOf s.stepEast f} : Multiset Rec) else 0) =
        (if (s.edge f).missing = false then ({recOf s f} : Multiset Rec) else 0) := by
      intro f hf
      have hfe : e ≠ f := fun h' => (Finset.mem_erase.mp hf).1 h'.symm
      rw [hr f, KState.edge_of_E_eq s _ hE f]
      simp [hfe]
    rw [Finset.sum_congr rfl h1]
    have h2 : (s.stepEast.edge e).missing = false := by
      rw [KState.edge_of_E_eq s _ hE e]; simp [he]
    simp [h2, hm, hr e]
    rw [← Multiset.singleton_add]
    exact add_comm _ _
  unfold toMS backEast
  simp only [hUR, List.map_cons, hUL, hUR', hLR, hLL, hnv, hQ, List.map_append, List.map_nil, hrf]


theorem toMS_stepEast_nil {s : KState} (h : KState.Inv s) (hUR : s.UR = []) :
    toMS s.stepEast = backEast (toMS s) := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, -⟩ := KState.stepEast_nil_fields s hUR
  have hold : ∀ f, f < s.E.length → recOf s.stepEast f = recOf s f := by
    intro f hf
    unfold recOf
    have : s.stepEast.edge f = s.edge f := by
      simp only [KState.edge_def, hE, List.getElem?_append_left hf]
    rw [this]
  have hnew : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    simp [KState.edge_def, hE]
  have hnewr : recOf s.stepEast s.E.length = (Sum.inl (s.edge s.active).head, Sum.inl s.nv) := by
    simp [recOf, hnew]
  have hlt : ∀ f ∈ s.UL ++ s.UR ++ s.LR ++ s.LL, f < s.E.length := h.wf.lt
  have hmap : ∀ l : List ℕ, (∀ f ∈ l, f < s.E.length) → l.map (recOf s.stepEast) = l.map (recOf s) :=
    fun l hl => List.map_congr_left fun f hf => hold f (hl f hf)
  have hQ : presQ s.stepEast = presQ s + {(Sum.inl (s.edge s.active).head, Sum.inl s.nv)} := by
    unfold presQ
    have hlen : s.stepEast.E.length = s.E.length + 1 := by simp [hE]
    rw [hlen, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro f hf
      have hf' := Finset.mem_range.mp hf
      have : s.stepEast.edge f = s.edge f := by
        simp only [KState.edge_def, hE, List.getElem?_append_left hf']
      rw [this, hold f hf']
    · simp [hnew, hnewr]
  have hact := actHead_toMS h.wf.ne
  have hUL' : s.UL.map (recOf s) = (toMS s).UL := rfl
  unfold toMS backEast
  simp only [hUR, hUR', List.map_nil, hUL, hLR, hLL, hnv, hQ, List.map_append, List.map_cons,
    hnewr, hmap s.UL (fun f hf => hlt f (by simp [hf])), hmap s.LR (fun f hf => hlt f (by simp [hf])),
    hmap s.LL (fun f hf => hlt f (by simp [hf])), hact]


theorem recOf_face_old (s : KState) (x y : ℕ) {f : ℕ} (hf : f < s.E.length) :
    recOf (s.stepFace x y) f = recOf s f := by
  unfold recOf; rw [KState.face_old s x y hf]

theorem recOf_face_nR (s : KState) (x y : ℕ) {i : ℕ} (hi : i < KState.fm s x) :
    recOf (s.stepFace x y) (s.E.length + i) =
      (Sum.inl (s.nv + i),
        Sum.inl (if i + 1 < KState.fm s x then s.nv + i + 1 else KState.fu s x)) := by
  unfold recOf; rw [KState.face_nR s x y hi]

theorem recOf_face_lam (s : KState) (x y : ℕ) :
    recOf (s.stepFace x y) (s.E.length + KState.fm s x) =
      (Sum.inl (if 0 < KState.fm s x then s.nv else KState.fu s x),
        Sum.inl (if 0 < y then s.nv + KState.fm s x else KState.ft s)) := by
  unfold recOf; rw [KState.face_lam s x y]; simp [KState.faceLam]

theorem recOf_face_mR (s : KState) (x y : ℕ) {i : ℕ} (hi : i < y) :
    recOf (s.stepFace x y) (s.E.length + KState.fm s x + 1 + i) =
      (Sum.inl (s.nv + KState.fm s x + i),
        Sum.inl (if i + 1 < y then s.nv + KState.fm s x + i + 1 else KState.ft s)) := by
  unfold recOf; rw [KState.face_mR s x y hi]

theorem uOld_toMS {s : KState} (hne : s.UL ≠ []) (x : ℕ) :
    ((((toMS s).UL).drop (s.UL.length - 1 - min (s.UL.length - 1) x)).headD dflt).1 =
      Sum.inl (KState.fu s x) := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hne
  have hlt : s.UL.length - 1 - min (s.UL.length - 1) x < s.UL.length := by omega
  have hne' : s.UL.drop (s.UL.length - 1 - min (s.UL.length - 1) x) ≠ [] := by
    intro hh
    have := congrArg List.length hh
    simp at this
    omega
  obtain ⟨a, t, ha⟩ := List.exists_cons_of_ne_nil hne'
  have hfu : KState.fu s x = (s.edge a).tail := by
    simp only [KState.fu, KState.fj, KState.faceJ]
    rw [ha]; rfl
  simp only [toMS, ← List.map_drop, ha, List.map_cons, List.headD_cons, hfu, recOf]


theorem sum_range_split4 (g : ℕ → Multiset Rec) (a b c : ℕ) :
    ∑ f ∈ Finset.range (a + b + 1 + c), g f =
      ∑ f ∈ Finset.range a, g f + ∑ i ∈ Finset.range b, g (a + i) + g (a + b) +
        ∑ i ∈ Finset.range c, g (a + b + 1 + i) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_add]

theorem toMS_stepFace {s : KState} (h : KState.Inv s) (x y : ℕ) :
    toMS (s.stepFace x y) = backFace x y (toMS s) := by
  have hUL0 := h.wf.ne
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hUL0
  have hlt : ∀ f ∈ s.UL ++ s.UR ++ s.LR ++ s.LL, f < s.E.length := h.wf.lt
  have hmap : ∀ l : List ℕ, (∀ f ∈ l, f < s.E.length) →
      l.map (recOf (s.stepFace x y)) = l.map (recOf s) :=
    fun l hl => List.map_congr_left fun f hf => recOf_face_old s x y (hl f hf)
  have hU := uOld_toMS hUL0 x
  have hT := actHead_toMS (s := s) hUL0
  have hftd : KState.ft s = (s.edge s.active).head := rfl
  have hfm : KState.fm s x = x - min (s.UL.length - 1) x := rfl
  have hfj : KState.fj s x = s.UL.length - 1 - min (s.UL.length - 1) x := rfl
  have hnR : ∀ i ∈ List.range (KState.fm s x), recOf (s.stepFace x y) (s.E.length + i) =
      (chn s.nv (KState.fm s x) (Sum.inl (KState.fu s x)) i,
        chn s.nv (KState.fm s x) (Sum.inl (KState.fu s x)) (i + 1)) := by
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [recOf_face_nR s x y hi']
    simp only [chn, hi', ite_true, Prod.mk.injEq, true_and]
    split_ifs <;> first | rfl | (exfalso; omega) | (simp only [Sum.inl.injEq]; omega)
  have hlam : recOf (s.stepFace x y) (s.E.length + KState.fm s x) =
      (chn s.nv (KState.fm s x) (Sum.inl (KState.fu s x)) 0,
        chn (s.nv + KState.fm s x) y (Sum.inl (KState.ft s)) 0) := by
    rw [recOf_face_lam]
    simp only [chn]
    split_ifs <;> simp
  have hmR : ∀ i ∈ List.range y, recOf (s.stepFace x y) (s.E.length + KState.fm s x + 1 + i) =
      (chn (s.nv + KState.fm s x) y (Sum.inl (KState.ft s)) i,
        chn (s.nv + KState.fm s x) y (Sum.inl (KState.ft s)) (i + 1)) := by
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [recOf_face_mR s x y hi']
    simp only [chn, hi', ite_true, Prod.mk.injEq, true_and]
    split_ifs <;> first | rfl | (exfalso; omega) | (simp only [Sum.inl.injEq]; omega)
  have hQ : presQ (s.stepFace x y) = presQ s +
      {(chn s.nv (KState.fm s x) (Sum.inl (KState.fu s x)) 0,
        chn (s.nv + KState.fm s x) y (Sum.inl (KState.ft s)) 0)} := by
    unfold presQ
    rw [KState.face_len, sum_range_split4]
    have hold' : ∀ f ∈ Finset.range s.E.length,
        (if ((s.stepFace x y).edge f).missing = false then
          ({recOf (s.stepFace x y) f} : Multiset Rec) else 0) =
        (if (s.edge f).missing = false then ({recOf s f} : Multiset Rec) else 0) := by
      intro f hf
      have hf' := Finset.mem_range.mp hf
      rw [recOf_face_old s x y hf', KState.face_old s x y hf']
    have hn0 : ∀ i ∈ Finset.range (KState.fm s x),
        (if ((s.stepFace x y).edge (s.E.length + i)).missing = false then
          ({recOf (s.stepFace x y) (s.E.length + i)} : Multiset Rec) else 0) = 0 := by
      intro i hi
      rw [KState.face_nR s x y (Finset.mem_range.mp hi)]
      simp
    have hm0 : ∀ i ∈ Finset.range y,
        (if ((s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i)).missing = false then
          ({recOf (s.stepFace x y) (s.E.length + KState.fm s x + 1 + i)} : Multiset Rec) else 0) = 0 := by
      intro i hi
      rw [KState.face_mR s x y (Finset.mem_range.mp hi)]
      simp
    rw [Finset.sum_congr rfl hold', Finset.sum_congr rfl hn0, Finset.sum_congr rfl hm0,
      KState.face_lam s x y, hlam]
    simp [KState.faceLam]
  unfold backFace faceData
  have hU2 : ((List.drop (s.fj x) (List.map (recOf s) s.UL)).headD dflt).1 = Sum.inl (s.fu x) := hU
  simp only [toMS, List.length_map, hU2, hT, ← hftd, ← hfm, ← hfj, ← List.map_take]
  rw [KState.stepFace_nv, KState.stepFace_UL, KState.stepFace_UR, KState.stepFace_LR,
    KState.stepFace_LL, hQ]
  simp only [MS.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append, hmap _ (fun f hf => hlt f (by simp [List.mem_of_mem_take hf])),
      List.map_cons, List.map_nil, hlam]
  · rw [List.map_append, hmap s.UR (fun f hf => hlt f (by simp [hf])), List.map_map]
    congr 1
    exact List.map_congr_left hmR
  · exact hmap s.LR (fun f hf => hlt f (by simp [hf]))
  · rw [List.map_append, hmap s.LL (fun f hf => hlt f (by simp [hf])), List.map_map]
    congr 1
    exact List.map_congr_left hnR

theorem toMS_step {s : KState} (h : KState.Inv s) (t : Step) :
    toMS (s.step t) = back t (toMS s) := by
  cases t with
  | east =>
    show toMS s.stepEast = backEast (toMS s)
    rcases hUR : s.UR with _ | ⟨e, UR'⟩
    · exact toMS_stepEast_nil h hUR
    · exact toMS_stepEast_cons h hUR
  | face x y => exact toMS_stepFace h x y

theorem toMS_foldl (w : List Step) : ∀ {s : KState}, KState.Inv s →
    toMS (w.foldl KState.step s) = backRun (toMS s) w := by
  induction w with
  | nil => intro s _; rfl
  | cons t w ih =>
    intro s h
    simp only [List.foldl_cons, backRun]
    rw [ih (h.step t), toMS_step h]

theorem toMS_runSteps (w : List Step) : toMS (runSteps w) = backRun initMS w := by
  rw [runSteps, toMS_foldl w KState.Inv.init, toMS_init]

/-- The id-free model of the reversed run is the orientation reversal of the id-free model. -/
theorem toMS_runSteps_rev (w : List Step) :
    Equiv' (toMS (runSteps (revW w))) (Rv (toMS (runSteps w))) := by
  rw [toMS_runSteps, toMS_runSteps]
  exact main_ms w

end BipolarUniversality.Section7.Reversal
