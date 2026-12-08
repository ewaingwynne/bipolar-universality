module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_swap

/-!
# Reversal, id-free model of the KMSW boundary process (packet S7-R, part 1)

An id-free model `MS` of the KMSW boundary process with two vertex-name supplies, the orientation
reversal `Rv`, back/front steps, relabelling equivalence `Sim`/`Equiv'`, and the invariants `Good`, `Names`.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann

/-- Vertex names: `inl i` for vertices created by back steps, `inr i` by front steps. -/
abbrev VN := ℕ ⊕ ℕ

/-- An edge record `(tail, head)`. -/
abbrev Rec := VN × VN

def dflt : Rec := (Sum.inl 0, Sum.inl 0)

/-- Id-free model of a KMSW state. -/
structure MS where
  cb : ℕ
  cf : ℕ
  UL : List Rec
  UR : List Rec
  LR : List Rec
  LL : List Rec
  Q : Multiset Rec

/-- A singleton multiset of records. -/
abbrev one (r : Rec) : Multiset Rec := {r}

/-- Head of the active edge. -/
def actHead (UL : List Rec) : VN := (UL.getLastD dflt).2

/-- The new record of an east step with empty `UR`. -/
def newRec (s : MS) : Rec := (actHead s.UL, Sum.inl s.cb)

def backEast (s : MS) : MS :=
  match s.UR with
  | r :: UR' => { s with UL := s.UL ++ [r], UR := UR', Q := s.Q + {r} }
  | [] =>
    let r : Rec := (actHead s.UL, Sum.inl s.cb)
    { s with cb := s.cb + 1, UL := s.UL ++ [r], LR := s.LR ++ [r], Q := s.Q + {r} }

/-- Data of a back face step, depending only on `UL` and `cb`. -/
structure FaceData where
  cb' : ℕ
  UL' : List Rec
  mR : List Rec
  nR : List Rec
  lam : Rec

/-- The chain of `m` new names ending in `u`: `i ↦ inl (cb + i)` for `i < m`, then `u`. -/
def chn (cb m : ℕ) (u : VN) (i : ℕ) : VN := if i < m then Sum.inl (cb + i) else u

def faceData (x y : ℕ) (UL : List Rec) (cb : ℕ) : FaceData :=
  let k := UL.length
  let sU := min (k - 1) x
  let m := x - sU
  let consumed := UL.drop (k - 1 - sU)
  let told := actHead UL
  let uOld := (consumed.headD dflt).1
  let lam : Rec := (chn cb m uOld 0, chn (cb + m) y told 0)
  { cb' := cb + m + y
    UL' := UL.take (k - 1 - sU) ++ [lam]
    mR := (List.range y).map fun j => (chn (cb + m) y told j, chn (cb + m) y told (j + 1))
    nR := (List.range m).map fun i => (chn cb m uOld i, chn cb m uOld (i + 1))
    lam := lam }

def backFace (x y : ℕ) (s : MS) : MS :=
  let d := faceData x y s.UL s.cb
  { s with cb := d.cb', UL := d.UL', UR := d.mR ++ s.UR, LL := d.nR ++ s.LL, Q := s.Q + {d.lam} }

def back : Step → MS → MS
  | .east => backEast
  | .face x y => backFace x y

def revRec (r : Rec) : Rec := (r.2.swap, r.1.swap)

theorem revRec_revRec (r : Rec) : revRec (revRec r) = r := by
  obtain ⟨a, b⟩ := r
  simp [revRec]

/-- Reversal of the orientation (and swap of the two vertex name supplies). -/
def Rv (s : MS) : MS where
  cb := s.cf
  cf := s.cb
  UL := s.LR.reverse.map revRec
  UR := s.LL.reverse.map revRec
  LR := s.UL.reverse.map revRec
  LL := s.UR.reverse.map revRec
  Q := s.Q.map revRec

theorem Rv_Rv (s : MS) : Rv (Rv s) = s := by
  cases s
  simp [Rv, List.map_map, Function.comp_def, revRec_revRec]

def front (t : Step) (s : MS) : MS := Rv (back t.swap (Rv s))


/-! ### The invariant `Good` -/

/-- Shape invariant of the boundary lists of a reachable state. -/
structure Good (s : MS) : Prop where
  ul : s.UL ≠ []
  lr : s.LR ≠ []
  src : ((s.LL ++ s.LR).headD dflt).1 = (s.UL.headD dflt).1
  snk : ((s.UL ++ s.UR).getLastD dflt).2 = (s.LR.getLastD dflt).2

theorem Good.init (a b : VN) : Good (⟨2, 0, [(a, b)], [], [(a, b)], [], ({(a, b)} : Multiset Rec)⟩ : MS) := by
  refine ⟨by simp, by simp, by simp, by simp⟩

theorem actHead_append_ne (UL : List Rec) (r : Rec) : actHead (UL ++ [r]) = r.2 := by
  simp [actHead]

theorem Good.backEast {s : MS} (h : Good s) : Good (backEast s) := by
  unfold Reversal.backEast
  rcases hUR : s.UR with _ | ⟨r, UR'⟩
  · simp only
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [hUR] at h4
    refine ⟨by simp, by simp, ?_, ?_⟩
    · cases hUL : s.UL with
      | nil => exact absurd hUL h1
      | cons a l => 
        cases hLR : s.LR with
        | nil => exact absurd hLR h2
        | cons b l' => simp_all
    · simp
  · simp only
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [hUR] at h4
    refine ⟨by simp, h2, ?_, ?_⟩
    · cases hUL : s.UL with
      | nil => exact absurd hUL h1
      | cons a l => simp_all
    · simpa using h4


theorem getLastD_append_of_ne (A B : List Rec) (d : Rec) (hB : B ≠ []) :
    (A ++ B).getLastD d = B.getLastD d := by
  have : B.getLast? ≠ none := by simpa [List.getLast?_eq_none_iff] using hB
  rcases hb : B.getLast? with _ | b
  · exact absurd hb this
  · simp [List.getLastD_eq_getLast?, List.getLast?_append, hb]

theorem getLastD_append_nil_left (B : List Rec) (d : Rec) : ([] ++ B).getLastD d = B.getLastD d := by
  simp

theorem faceData_UL_ne (x y : ℕ) (UL : List Rec) (cb : ℕ) :
    (faceData x y UL cb).UL' = UL.take (UL.length - 1 - min (UL.length - 1) x) ++ [(faceData x y UL cb).lam] := rfl

theorem faceData_src (x y : ℕ) {UL : List Rec} (cb : ℕ) (h : UL ≠ []) :
    ((faceData x y UL cb).nR = [] ∧
        (((faceData x y UL cb).UL').headD dflt).1 = (UL.headD dflt).1) ∨
      ((faceData x y UL cb).nR ≠ [] ∧
        (((faceData x y UL cb).nR).headD dflt).1 = (((faceData x y UL cb).UL').headD dflt).1) := by
  have hk : 1 ≤ UL.length := List.length_pos_iff.mpr h
  by_cases hx : x ≤ UL.length - 1
  · left
    have hs : min (UL.length - 1) x = x := min_eq_right hx
    unfold faceData
    simp only [hs, Nat.sub_self, List.range_zero, List.map_nil, true_and]
    by_cases h0 : UL.length - 1 - x = 0
    · simp [h0, chn]
    · obtain ⟨a, l, hUL⟩ := List.exists_cons_of_ne_nil h
      have : UL.length - 1 - x = (UL.length - 1 - x - 1) + 1 := by omega
      rw [this, hUL]
      simp
  · right
    have hs : min (UL.length - 1) x = UL.length - 1 := min_eq_left (by omega)
    unfold faceData
    simp only [hs, Nat.sub_self, List.take_zero, List.nil_append]
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x - (UL.length - 1) ≠ 0)
    rw [hm']
    simp [List.range_succ_eq_map, chn]


theorem faceData_snk (x y : ℕ) (UL : List Rec) (cb : ℕ) :
    ((faceData x y UL cb).mR = [] ∧ (faceData x y UL cb).lam.2 = actHead UL) ∨
      ((faceData x y UL cb).mR ≠ [] ∧ (((faceData x y UL cb).mR).getLastD dflt).2 = actHead UL) := by
  cases y with
  | zero => left; simp [faceData, chn]
  | succ y =>
    right
    simp [faceData, List.range_succ, chn]

theorem Good.backFace {s : MS} (h : Good s) (x y : ℕ) : Good (backFace x y s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsrc := faceData_src x y s.cb h1
  have hsnk := faceData_snk x y s.UL s.cb
  have hul : (faceData x y s.UL s.cb).UL' ≠ [] := by
    rw [faceData_UL_ne]; simp
  have hlast : ((faceData x y s.UL s.cb).UL').getLastD dflt = (faceData x y s.UL s.cb).lam := by
    rw [faceData_UL_ne]; simp
  unfold Reversal.backFace
  simp only
  refine ⟨hul, h2, ?_, ?_⟩
  · rcases hsrc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, List.nil_append, e2, h3]
    · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil e1
      rw [hl] at e2 ⊢
      simpa using e2
  · by_cases hUR : s.UR = []
    · rw [hUR] at h4 ⊢
      rcases hsnk with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1]
        simp only [List.append_nil, List.nil_append, hlast, e2]
        simpa [actHead] using h4
      · rw [List.append_nil, getLastD_append_of_ne _ _ _ e1, e2]
        simpa [actHead] using h4
    · rw [← List.append_assoc, getLastD_append_of_ne _ _ _ hUR]
      rw [getLastD_append_of_ne _ _ _ hUR] at h4
      exact h4


theorem Good.back {s : MS} (h : Good s) (t : Step) : Good (back t s) := by
  cases t with
  | east => exact Good.backEast h
  | face x y => exact Good.backFace h x y

theorem headD_rev_map (l : List Rec) (hl : l ≠ []) :
    (l.reverse.map revRec).headD dflt = revRec (l.getLastD dflt) := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
  · exact absurd h hl
  · subst h
    simp [List.concat_eq_append]

theorem getLastD_rev_map (l : List Rec) (hl : l ≠ []) :
    (l.reverse.map revRec).getLastD dflt = revRec (l.headD dflt) := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [List.getLastD_eq_getLast?, List.getLast?_append]

theorem Good.Rv {s : MS} (h : Good s) : Good (Rv s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hne1 : s.UL ++ s.UR ≠ [] := by simp [h1]
  have hne2 : s.LL ++ s.LR ≠ [] := by simp [h2]
  refine ⟨by simp [Reversal.Rv, h2], by simp [Reversal.Rv, h1], ?_, ?_⟩
  · have e1 : (Reversal.Rv s).LL ++ (Reversal.Rv s).LR = ((s.UL ++ s.UR).reverse).map revRec := by
      simp [Reversal.Rv]
    have e2 := headD_rev_map (s.UL ++ s.UR) hne1
    have e3 := headD_rev_map s.LR h2
    rw [e1, e2]
    show _ = ((s.LR.reverse.map revRec).headD dflt).1
    rw [e3]
    simp only [revRec]
    rw [h4]
  · have e1 : (Reversal.Rv s).UL ++ (Reversal.Rv s).UR = ((s.LL ++ s.LR).reverse).map revRec := by
      simp [Reversal.Rv]
    have e2 := getLastD_rev_map (s.LL ++ s.LR) hne2
    have e3 := getLastD_rev_map s.UL h1
    rw [e1, e2]
    show _ = ((s.UL.reverse.map revRec).getLastD dflt).2
    rw [e3]
    simp only [revRec]
    rw [h3]

theorem Good.front {s : MS} (h : Good s) (t : Step) : Good (front t s) :=
  (Good.back h.Rv t.swap).Rv


/-! ### Relabelling of vertex names -/

/-- Apply a renaming of vertices to a record. -/
def rl (ρ : VN ≃ VN) (r : Rec) : Rec := (ρ r.1, ρ r.2)

/-- `s'` is `s` with the vertex names renamed by `ρ` (compatibly with both name supplies). -/
structure Sim (ρ : VN ≃ VN) (s s' : MS) : Prop where
  cb : ∀ i, ρ (Sum.inl (s.cb + i)) = Sum.inl (s'.cb + i)
  cf : ∀ i, ρ (Sum.inr (s.cf + i)) = Sum.inr (s'.cf + i)
  UL : s'.UL = s.UL.map (rl ρ)
  UR : s'.UR = s.UR.map (rl ρ)
  LR : s'.LR = s.LR.map (rl ρ)
  LL : s'.LL = s.LL.map (rl ρ)
  Q : s'.Q = s.Q.map (rl ρ)

/-- Equality of states up to a compatible renaming of vertex names. -/
def Equiv' (s s' : MS) : Prop := ∃ ρ, Sim ρ s s'

theorem rl_refl : rl (Equiv.refl VN) = id := by funext r; rfl

theorem rl_trans (ρ ρ' : VN ≃ VN) : rl (ρ.trans ρ') = rl ρ' ∘ rl ρ := by funext r; rfl

theorem rl_symm_rl (ρ : VN ≃ VN) : rl ρ.symm ∘ rl ρ = id := by funext r; simp [rl]

theorem Sim.refl (s : MS) : Sim (Equiv.refl _) s s :=
  ⟨fun _ => rfl, fun _ => rfl, by simp [rl_refl], by simp [rl_refl], by simp [rl_refl],
    by simp [rl_refl], by simp [rl_refl]⟩

theorem Sim.symm {ρ : VN ≃ VN} {s s' : MS} (h : Sim ρ s s') : Sim ρ.symm s' s := by
  have key : ∀ (l : List Rec), (l.map (rl ρ)).map (rl ρ.symm) = l := by
    intro l; simp [List.map_map, Function.comp_def, rl]
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_eq, h.cb]
  · rw [Equiv.symm_apply_eq, h.cf]
  · rw [h.UL, key]
  · rw [h.UR, key]
  · rw [h.LR, key]
  · rw [h.LL, key]
  · rw [h.Q, Multiset.map_map, rl_symm_rl, Multiset.map_id]

theorem Sim.trans {ρ ρ' : VN ≃ VN} {s s' s'' : MS} (h : Sim ρ s s') (h' : Sim ρ' s' s'') :
    Sim (ρ.trans ρ') s s'' := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h.cb, h'.cb]
  · simp [h.cf, h'.cf]
  · rw [h'.UL, h.UL, List.map_map, rl_trans]
  · rw [h'.UR, h.UR, List.map_map, rl_trans]
  · rw [h'.LR, h.LR, List.map_map, rl_trans]
  · rw [h'.LL, h.LL, List.map_map, rl_trans]
  · rw [h'.Q, h.Q, Multiset.map_map, rl_trans]

theorem Equiv'.refl (s : MS) : Equiv' s s := ⟨_, Sim.refl s⟩
theorem Equiv'.symm {s s' : MS} (h : Equiv' s s') : Equiv' s' s := h.elim fun _ h => ⟨_, h.symm⟩
theorem Equiv'.trans {s s' s'' : MS} (h : Equiv' s s') (h' : Equiv' s' s'') : Equiv' s s'' :=
  h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.trans h'⟩


theorem actHead_map (ρ : VN ≃ VN) {UL : List Rec} (h : UL ≠ []) :
    actHead (UL.map (rl ρ)) = ρ (actHead UL) := by
  rcases List.eq_nil_or_concat UL with h' | ⟨L, b, rfl⟩
  · exact absurd h' h
  · simp [actHead, List.concat_eq_append, rl]

theorem chn_rl (ρ : VN ≃ VN) {cb cb' : ℕ} (h : ∀ j, ρ (Sum.inl (cb + j)) = Sum.inl (cb' + j))
    (m : ℕ) (u : VN) (i : ℕ) : ρ (chn cb m u i) = chn cb' m (ρ u) i := by
  unfold chn
  split_ifs
  · exact h i
  · rfl

theorem faceData_map (ρ : VN ≃ VN) {cb cb' : ℕ} (h : ∀ j, ρ (Sum.inl (cb + j)) = Sum.inl (cb' + j))
    (x y : ℕ) {UL : List Rec} (hUL : UL ≠ []) :
    (∀ i, ρ (Sum.inl ((faceData x y UL cb).cb' + i)) =
      Sum.inl ((faceData x y (UL.map (rl ρ)) cb').cb' + i)) ∧
    (faceData x y (UL.map (rl ρ)) cb').UL' = (faceData x y UL cb).UL'.map (rl ρ) ∧
    (faceData x y (UL.map (rl ρ)) cb').mR = (faceData x y UL cb).mR.map (rl ρ) ∧
    (faceData x y (UL.map (rl ρ)) cb').nR = (faceData x y UL cb).nR.map (rl ρ) ∧
    (faceData x y (UL.map (rl ρ)) cb').lam = rl ρ (faceData x y UL cb).lam := by
  have hlen : (UL.map (rl ρ)).length = UL.length := by simp
  have hk : 1 ≤ UL.length := List.length_pos_iff.mpr hUL
  have hdrop : ∃ a l, (UL.drop (UL.length - 1 - min (UL.length - 1) x)) = a :: l := by
    apply List.exists_cons_of_ne_nil
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  obtain ⟨a, l, hd⟩ := hdrop
  have huOld : ((((UL.map (rl ρ)).drop (UL.length - 1 - min (UL.length - 1) x)).headD dflt).1) =
      ρ (((UL.drop (UL.length - 1 - min (UL.length - 1) x)).headD dflt).1) := by
    rw [← List.map_drop, hd]; simp [rl]
  have hch1 : ∀ i, ρ (chn cb (x - min (UL.length - 1) x)
      (((UL.drop (UL.length - 1 - min (UL.length - 1) x)).headD dflt).1) i) =
      chn cb' (x - min (UL.length - 1) x) (((UL.map (rl ρ)).drop (UL.length - 1 - min (UL.length - 1) x)).headD dflt).1 i := by
    intro i; rw [huOld]; exact chn_rl ρ h _ _ i
  have hch2 : ∀ j, ρ (chn (cb + (x - min (UL.length - 1) x)) y (actHead UL) j) =
      chn (cb' + (x - min (UL.length - 1) x)) y (actHead (UL.map (rl ρ))) j := by
    intro j
    rw [actHead_map ρ hUL]
    apply chn_rl ρ
    intro i
    have := h ((x - min (UL.length - 1) x) + i)
    simpa [add_assoc] using this
  unfold faceData
  simp only [hlen]
  clear hd huOld hlen
  generalize x - min (UL.length - 1) x = m at *
  generalize UL.length - 1 - min (UL.length - 1) x = n at *
  generalize ((List.drop n UL).headD dflt).1 = u at *
  generalize (((List.drop n (List.map (rl ρ) UL))).headD dflt).1 = u' at *
  generalize actHead UL = t at *
  generalize actHead (List.map (rl ρ) UL) = t' at *
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have := h (m + y + i)
    simpa [add_assoc] using this
  · simp [← List.map_take, hch1 0, hch2 0, rl]
  · simp [List.map_map, Function.comp_def, hch2, rl]
  · simp [List.map_map, Function.comp_def, hch1, rl]
  · simp [hch1 0, hch2 0, rl]


theorem Sim.backEast {ρ : VN ≃ VN} {s s' : MS} (h : Sim ρ s s') (hUL : s.UL ≠ []) :
    Sim ρ (backEast s) (backEast s') := by
  unfold Reversal.backEast
  rcases hUR : s.UR with _ | ⟨r, UR'⟩
  · have hUR' : s'.UR = [] := by rw [h.UR, hUR]; rfl
    rw [hUR']
    have hr : rl ρ (actHead s.UL, Sum.inl s.cb) = (actHead s'.UL, Sum.inl s'.cb) := by
      have := h.cb 0
      simp only [add_zero] at this
      simp [rl, this, h.UL, actHead_map ρ hUL]
    refine ⟨fun i => ?_, h.cf, ?_, ?_, ?_, h.LL, ?_⟩
    · have := h.cb (1 + i); rwa [← add_assoc, ← add_assoc] at this
    · simp [h.UL, hr]
    · simp
    · simp [h.LR, hr]
    · simp [h.Q, hr]
  · have hUR' : s'.UR = rl ρ r :: UR'.map (rl ρ) := by rw [h.UR, hUR]; rfl
    rw [hUR']
    refine ⟨h.cb, h.cf, ?_, ?_, h.LR, h.LL, ?_⟩
    · simp [h.UL]
    · simp
    · simp [h.Q]

theorem Sim.backFace {ρ : VN ≃ VN} {s s' : MS} (h : Sim ρ s s') (hUL : s.UL ≠ []) (x y : ℕ) :
    Sim ρ (backFace x y s) (backFace x y s') := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := faceData_map ρ h.cb x y hUL
  unfold Reversal.backFace
  simp only
  rw [h.UL, c2, c3, c4, c5]
  refine ⟨c1, h.cf, rfl, ?_, h.LR, ?_, ?_⟩
  · simp [h.UR]
  · simp [h.LL]
  · simp [h.Q]

theorem Sim.back {ρ : VN ≃ VN} {s s' : MS} (h : Sim ρ s s') (hUL : s.UL ≠ []) (t : Step) :
    Sim ρ (back t s) (back t s') := by
  cases t with
  | east => exact Sim.backEast h hUL
  | face x y => exact Sim.backFace h hUL x y


/-- Conjugation of a renaming by the swap of the two name supplies. -/
def conjσ (ρ : VN ≃ VN) : VN ≃ VN := (Equiv.sumComm ℕ ℕ).trans (ρ.trans (Equiv.sumComm ℕ ℕ))

theorem conjσ_apply (ρ : VN ≃ VN) (v : VN) : conjσ ρ v = (ρ v.swap).swap := rfl

theorem revRec_rl (ρ : VN ≃ VN) (r : Rec) : revRec (rl ρ r) = rl (conjσ ρ) (revRec r) := by
  obtain ⟨a, b⟩ := r
  simp [revRec, rl, conjσ_apply]

theorem Sim.Rv {ρ : VN ≃ VN} {s s' : MS} (h : Sim ρ s s') : Sim (conjσ ρ) (Rv s) (Rv s') := by
  have key : ∀ l : List Rec, (l.map (rl ρ)).reverse.map revRec = (l.reverse.map revRec).map (rl (conjσ ρ)) := by
    intro l
    simp [List.map_reverse, List.map_map, Function.comp_def, revRec_rl]
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.cf i
    simp only [Reversal.Rv, conjσ_apply, Sum.swap_inl, this, Sum.swap_inr]
  · have := h.cb i
    simp only [Reversal.Rv, conjσ_apply, Sum.swap_inr, this, Sum.swap_inl]
  · simp only [Reversal.Rv, h.LR, key]
  · simp only [Reversal.Rv, h.LL, key]
  · simp only [Reversal.Rv, h.UL, key]
  · simp only [Reversal.Rv, h.UR, key]
  · simp only [Reversal.Rv, h.Q, Multiset.map_map]
    congr 1
    funext r
    exact revRec_rl ρ r


/-! ### Front steps: explicit forms -/

/-- Explicit form of the front east step (see `front_east_eq`). -/
def frontEastE (s : MS) : MS :=
  match s.LL.getLast? with
  | some r => { s with LR := r :: s.LR, LL := s.LL.dropLast, Q := s.Q + {r} }
  | none =>
    let r : Rec := (Sum.inr s.cf, (s.LR.headD dflt).1)
    { s with cf := s.cf + 1, UL := r :: s.UL, LR := r :: s.LR, Q := s.Q + {r} }

theorem backEast_nil {s : MS} (h : s.UR = []) :
    backEast s =
    { s with
      cb := s.cb + 1
      UL := s.UL ++ [newRec s]
      LR := s.LR ++ [newRec s]
      Q := s.Q + one (newRec s) } := by
  unfold Reversal.backEast newRec; rw [h]

theorem backEast_cons {s : MS} {r : Rec} {UR' : List Rec} (h : s.UR = r :: UR') :
    backEast s = { s with UL := s.UL ++ [r], UR := UR', Q := s.Q + {r} } := by
  unfold Reversal.backEast; rw [h]

theorem newRec_Rv {s : MS} (hLR : s.LR ≠ []) :
    newRec (Rv s) = ((s.LR.headD dflt).1.swap, Sum.inl s.cf) := by
  have e := getLastD_rev_map s.LR hLR
  refine Prod.ext ?_ rfl
  show ((s.LR.reverse.map revRec).getLastD dflt).2 = _
  rw [e]; simp [revRec]

theorem front_east_eq {s : MS} (hLR : s.LR ≠ []) : front .east s = frontEastE s := by
  unfold front
  show Rv (backEast (Rv s)) = _
  rcases List.eq_nil_or_concat s.LL with h | ⟨L, b, h⟩
  · have hUR : (Rv s).UR = [] := by simp [Reversal.Rv, h]
    rw [backEast_nil hUR, newRec_Rv hLR]
    unfold frontEastE
    rw [h]
    cases s
    simp [Reversal.Rv, revRec, List.map_map, Function.comp_def]
    simpa using h
  · have hUR : (Rv s).UR = revRec b :: L.reverse.map revRec := by simp [Reversal.Rv, h, List.concat_eq_append]
    rw [backEast_cons hUR]
    unfold frontEastE
    rw [h]
    cases s
    simp [Reversal.Rv, revRec, List.map_map, Function.comp_def, List.concat_eq_append]


/-! ### Commutation of back and front east steps -/

/-- The new record of a front east step with empty `LL`. -/
def newRecF (s : MS) : Rec := (Sum.inr s.cf, (s.LR.headD dflt).1)

theorem frontEastE_some {s : MS} {r : Rec} (hl : s.LL.getLast? = some r) :
    frontEastE s =
    { s with
      LR := r :: s.LR
      LL := s.LL.dropLast
      Q := s.Q + one r } := by
  unfold frontEastE; rw [hl]

theorem frontEastE_none {s : MS} (hl : s.LL.getLast? = none) :
    frontEastE s =
    { s with
      cf := s.cf + 1
      UL := newRecF s :: s.UL
      LR := newRecF s :: s.LR
      Q := s.Q + one (newRecF s) } := by
  unfold frontEastE newRecF; rw [hl]

theorem comm_ee {s : MS} (h : Good s) :
    backEast (frontEastE s) = frontEastE (backEast s) := by
  have hUL := h.ul
  have hLR := h.lr
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hUL
  obtain ⟨b, l', hl'⟩ := List.exists_cons_of_ne_nil hLR
  rcases hUR : s.UR with _ | ⟨r1, UR'⟩ <;> rcases hLL : s.LL.getLast? with _ | r2
  · rw [frontEastE_none hLL, backEast_nil (by simpa using hUR), backEast_nil hUR,
      frontEastE_none (by simpa using hLL)]
    cases s
    simp_all [newRec, newRecF, actHead, one]
    exact add_right_comm _ _ _
  · rw [frontEastE_some hLL, backEast_nil (by simpa using hUR), backEast_nil hUR,
      frontEastE_some (by simpa using hLL)]
    cases s
    simp_all [newRec, newRecF, actHead, one]
    exact add_right_comm _ _ _
  · rw [frontEastE_none hLL, backEast_cons (by simpa using hUR), backEast_cons hUR,
      frontEastE_none (by simpa using hLL)]
    cases s
    simp_all [newRec, newRecF, actHead, one]
    exact add_right_comm _ _ _
  · rw [frontEastE_some hLL, backEast_cons (by simpa using hUR), backEast_cons hUR,
      frontEastE_some (by simpa using hLL)]
    cases s
    simp_all [newRec, newRecF, actHead, one]
    exact add_right_comm _ _ _


/-! ### Commutation of back and front face steps -/

/-- Explicit form of the front face step (see `front_face_eq`). -/
def frontFaceE (x y : ℕ) (s : MS) : MS :=
  let d := faceData y x (s.LR.reverse.map revRec) s.cf
  { s with
    cf := d.cb'
    LR := d.UL'.reverse.map revRec
    UR := s.UR ++ d.nR.reverse.map revRec
    LL := s.LL ++ d.mR.reverse.map revRec
    Q := s.Q + one (revRec d.lam) }

theorem front_face_eq (x y : ℕ) (s : MS) : front (.face x y) s = frontFaceE x y s := by
  unfold front
  show Rv (backFace y x (Rv s)) = _
  unfold Reversal.backFace frontFaceE
  simp only [Reversal.Rv]
  simp [List.map_map, Function.comp_def, revRec_revRec, one, Multiset.map_map]

theorem comm_ff (x y x' y' : ℕ) (s : MS) :
    backFace x y (frontFaceE x' y' s) = frontFaceE x' y' (backFace x y s) := by
  unfold Reversal.backFace frontFaceE
  simp only [List.append_assoc, one]
  congr 1
  exact add_right_comm _ _ _


/-! ### Names are below the counters -/

/-- The name `v` has been allocated (is below the counters). -/
def NmLt (cb cf : ℕ) : VN → Prop
  | Sum.inl j => j < cb
  | Sum.inr j => j < cf

theorem NmLt.mono {cb cb' cf cf' : ℕ} (h1 : cb ≤ cb') (h2 : cf ≤ cf') {v : VN} (h : NmLt cb cf v) :
    NmLt cb' cf' v := by
  cases v <;> simp only [NmLt] at * <;> omega

/-- All names occurring in the lists and in `Q` are below the counters. -/
structure Names (s : MS) : Prop where
  ul : ∀ r ∈ s.UL, NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2
  ur : ∀ r ∈ s.UR, NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2
  lr : ∀ r ∈ s.LR, NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2
  ll : ∀ r ∈ s.LL, NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2
  q : ∀ r ∈ s.Q, NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2

theorem chn_ok {cb cb' cf m : ℕ} {u : VN} (hu : NmLt cb' cf u) (h : cb + m ≤ cb') (i : ℕ) :
    NmLt cb' cf (chn cb m u i) := by
  unfold chn
  split_ifs with hi
  · simp only [NmLt]; omega
  · exact hu

theorem Names.act {s : MS} (h : Names s) (hUL : s.UL ≠ []) : NmLt s.cb s.cf (actHead s.UL) := by
  have : s.UL.getLastD dflt ∈ s.UL := by
    rcases List.eq_nil_or_concat s.UL with h' | ⟨L, b, h'⟩
    · exact absurd h' hUL
    · rw [h']; simp [List.concat_eq_append]
  exact (h.ul _ this).2

theorem Names.init (a b : VN) (ha : NmLt 2 0 a) (hb : NmLt 2 0 b) :
    Names (⟨2, 0, [(a, b)], [], [(a, b)], [], ({(a, b)} : Multiset Rec)⟩ : MS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr <;> simp_all


theorem Names.backEast {s : MS} (h : Names s) (hUL : s.UL ≠ []) : Names (backEast s) := by
  unfold Reversal.backEast
  rcases hUR : s.UR with _ | ⟨r, UR'⟩
  · simp only
    have hr : NmLt (s.cb + 1) s.cf (actHead s.UL) ∧ NmLt (s.cb + 1) s.cf (Sum.inl s.cb) :=
      ⟨(h.act hUL).mono (by omega) le_rfl, by simp [NmLt]⟩
    have mono : ∀ r : Rec, (NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2) →
        (NmLt (s.cb + 1) s.cf r.1 ∧ NmLt (s.cb + 1) s.cf r.2) := fun r hr =>
      ⟨hr.1.mono (by omega) le_rfl, hr.2.mono (by omega) le_rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact mono r (h.ul r hr')
      · exact hr
    · intro r hr'; exact mono r (h.ur r (by rw [hUR]; exact hr'))
    · intro r hr'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact mono r (h.lr r hr')
      · exact hr
    · intro r hr'; exact mono r (h.ll r hr')
    · intro r hr'
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact mono r (h.q r hr')
      · exact hr
  · simp only
    have hr : NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2 := h.ur r (by rw [hUR]; simp)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r' hr'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact h.ul r' hr'
      · exact hr
    · intro r' hr'; exact h.ur r' (by rw [hUR]; exact List.mem_cons_of_mem _ hr')
    · intro r' hr'; exact h.lr r' hr'
    · intro r' hr'; exact h.ll r' hr'
    · intro r' hr'
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact h.q r' hr'
      · exact hr


theorem headD_mem_of_ne {l : List Rec} (h : l ≠ []) : l.headD dflt ∈ l := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h
  simp

theorem faceData_ok (x y : ℕ) {UL : List Rec} (cb cf : ℕ) (hUL : UL ≠ [])
    (hN : ∀ r ∈ UL, NmLt cb cf r.1 ∧ NmLt cb cf r.2) :
    ∀ r ∈ (faceData x y UL cb).UL' ++ (faceData x y UL cb).mR ++ (faceData x y UL cb).nR ++
      [(faceData x y UL cb).lam],
      NmLt (faceData x y UL cb).cb' cf r.1 ∧ NmLt (faceData x y UL cb).cb' cf r.2 := by
  have hk : 1 ≤ UL.length := List.length_pos_iff.mpr hUL
  have hdn : UL.drop (UL.length - 1 - min (UL.length - 1) x) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  have hu : NmLt cb cf ((UL.drop (UL.length - 1 - min (UL.length - 1) x)).headD dflt).1 :=
    (hN _ (List.mem_of_mem_drop (headD_mem_of_ne hdn))).1
  have ht : NmLt cb cf (actHead UL) := by
    have : UL.getLastD dflt ∈ UL := by
      rcases List.eq_nil_or_concat UL with h' | ⟨L, b, h'⟩
      · exact absurd h' hUL
      · rw [h']; simp [List.concat_eq_append]
    exact (hN _ this).2
  unfold faceData
  simp only
  generalize x - min (UL.length - 1) x = m at *
  generalize UL.length - 1 - min (UL.length - 1) x = n at *
  generalize ((List.drop n UL).headD dflt).1 = u at *
  generalize actHead UL = t at *
  have hu' : NmLt (cb + m + y) cf u := hu.mono (by omega) le_rfl
  have ht' : NmLt (cb + m + y) cf t := ht.mono (by omega) le_rfl
  have c1 := chn_ok (cb := cb) (cb' := cb + m + y) (cf := cf) (m := m) hu' (by omega)
  have c2 := chn_ok (cb := cb + m) (cb' := cb + m + y) (cf := cf) (m := y) ht' (by omega)
  intro r hr
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hr
  rcases hr with (((hr | rfl) | ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
  · exact ⟨(hN r (List.mem_of_mem_take hr)).1.mono (by omega) le_rfl,
      (hN r (List.mem_of_mem_take hr)).2.mono (by omega) le_rfl⟩
  · exact ⟨c1 0, c2 0⟩
  · exact ⟨c2 j, c2 (j + 1)⟩
  · exact ⟨c1 i, c1 (i + 1)⟩
  · exact ⟨c1 0, c2 0⟩


theorem faceData_cb_le (x y : ℕ) (UL : List Rec) (cb : ℕ) : cb ≤ (faceData x y UL cb).cb' := by
  unfold faceData; simp only; omega

theorem Names.backFace {s : MS} (h : Names s) (hUL : s.UL ≠ []) (x y : ℕ) :
    Names (backFace x y s) := by
  have hall := faceData_ok x y s.cb s.cf hUL h.ul
  have hle := faceData_cb_le x y s.UL s.cb
  have mono : ∀ r : Rec, (NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2) →
      (NmLt (faceData x y s.UL s.cb).cb' s.cf r.1 ∧ NmLt (faceData x y s.UL s.cb).cb' s.cf r.2) :=
    fun r hr => ⟨hr.1.mono hle le_rfl, hr.2.mono hle le_rfl⟩
  unfold Reversal.backFace
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; exact hall r (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hr)))
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · exact hall r (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hr)))
    · exact mono r (h.ur r hr)
  · intro r hr; exact mono r (h.lr r hr)
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · exact hall r (by simp only [List.mem_append]; exact Or.inl (Or.inr hr))
    · exact mono r (h.ll r hr)
  · intro r hr
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact mono r (h.q r hr)
    · exact hall _ (by simp)

theorem Names.back {s : MS} (h : Names s) (hUL : s.UL ≠ []) (t : Step) : Names (back t s) := by
  cases t with
  | east => exact Names.backEast h hUL
  | face x y => exact Names.backFace h hUL x y

theorem Names.Rv {s : MS} (h : Names s) : Names (Rv s) := by
  have sw : ∀ (v : VN), NmLt s.cb s.cf v → NmLt s.cf s.cb v.swap := by
    intro v hv; cases v <;> simpa [NmLt] using hv
  have rr : ∀ r : Rec, (NmLt s.cb s.cf r.1 ∧ NmLt s.cb s.cf r.2) →
      (NmLt s.cf s.cb (revRec r).1 ∧ NmLt s.cf s.cb (revRec r).2) :=
    fun r hr => ⟨sw _ hr.2, sw _ hr.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr
  · simp only [Reversal.Rv, List.mem_map, List.mem_reverse] at hr
    obtain ⟨r', hr', rfl⟩ := hr; exact rr r' (h.lr r' hr')
  · simp only [Reversal.Rv, List.mem_map, List.mem_reverse] at hr
    obtain ⟨r', hr', rfl⟩ := hr; exact rr r' (h.ll r' hr')
  · simp only [Reversal.Rv, List.mem_map, List.mem_reverse] at hr
    obtain ⟨r', hr', rfl⟩ := hr; exact rr r' (h.ul r' hr')
  · simp only [Reversal.Rv, List.mem_map, List.mem_reverse] at hr
    obtain ⟨r', hr', rfl⟩ := hr; exact rr r' (h.ur r' hr')
  · simp only [Reversal.Rv, Multiset.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr; exact rr r' (h.q r' hr')

end BipolarUniversality.Section7.Reversal
