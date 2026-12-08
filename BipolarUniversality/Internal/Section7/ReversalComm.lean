module

public import BipolarUniversality.Internal.Section7.ReversalModel

/-!
# Reversal, commutation of back and front steps and the main model theorem (packet S7-R, part 2)

Back steps commute with front steps up to renaming, and `backRun initMS (revW w)` is equivalent to
`Rv (backRun initMS w)`.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann

/-! ### Commutation of a back face step with a front east step -/

theorem Equiv'.of_eq {s s' : MS} (h : s = s') : Equiv' s s' := h ▸ Equiv'.refl s

theorem comm_fe_ll {s : MS} {r2 : Rec} (hl : s.LL.getLast? = some r2) (x y : ℕ) :
    backFace x y (frontEastE s) = frontEastE (backFace x y s) := by
  have hne : s.LL ≠ [] := by intro h0; simp [h0] at hl
  have hl2 : (backFace x y s).LL.getLast? = some r2 := by
    show ((faceData x y s.UL s.cb).nR ++ s.LL).getLast? = some r2
    simp [List.getLast?_append, hl]
  rw [frontEastE_some hl, frontEastE_some hl2]
  unfold Reversal.backFace
  simp only [List.dropLast_append_of_ne_nil hne, one]
  congr 1
  exact add_right_comm _ _ _


theorem actHead_cons {UL : List Rec} (r : Rec) (hUL : UL ≠ []) : actHead (r :: UL) = actHead UL := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hUL
  simp [actHead, List.getLastD_eq_getLast?, List.getLast?_cons_cons]

theorem faceData_cons_small (r : Rec) {UL : List Rec} (hUL : UL ≠ []) {x : ℕ}
    (hx : x + 1 ≤ UL.length) (y cb : ℕ) :
    (faceData x y (r :: UL) cb).cb' = (faceData x y UL cb).cb' ∧
    (faceData x y (r :: UL) cb).UL' = r :: (faceData x y UL cb).UL' ∧
    (faceData x y (r :: UL) cb).mR = (faceData x y UL cb).mR ∧
    (faceData x y (r :: UL) cb).nR = (faceData x y UL cb).nR ∧
    (faceData x y (r :: UL) cb).lam = (faceData x y UL cb).lam := by
  have hs1 : min (UL.length - 1) x = x := min_eq_right (by omega)
  have hs2 : min UL.length x = x := min_eq_right (by omega)
  obtain ⟨n, hn⟩ : ∃ n, UL.length - 1 - x = n := ⟨_, rfl⟩
  have e2 : UL.length - x = n + 1 := by omega
  have e3 : UL.length + 1 - 1 - x = n + 1 := by omega
  unfold faceData
  simp only [List.length_cons, Nat.add_sub_cancel, hs1, hs2, hn, e2, e3, Nat.sub_self,
    actHead_cons r hUL, List.drop_succ_cons, List.take_succ_cons]
  simp

theorem comm_fe_small {s : MS} (hl : s.LL.getLast? = none) (hUL : s.UL ≠ []) (x y : ℕ)
    (hx : x + 1 ≤ s.UL.length) :
    backFace x y (frontEastE s) = frontEastE (backFace x y s) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := faceData_cons_small (newRecF s) hUL hx y s.cb
  have hnR : (faceData x y s.UL s.cb).nR = [] := by
    unfold faceData
    have : x - min (s.UL.length - 1) x = 0 := by
      have : min (s.UL.length - 1) x = x := min_eq_right (by omega)
      omega
    simp only [this, List.range_zero, List.map_nil]
  have hl2 : (backFace x y s).LL.getLast? = none := by
    show ((faceData x y s.UL s.cb).nR ++ s.LL).getLast? = none
    simp [List.getLast?_append, hl, hnR]
  rw [frontEastE_none hl, frontEastE_none hl2]
  unfold Reversal.backFace
  simp only [c1, c2, c3, c4, c5, one]
  congr 1
  exact add_right_comm (s.Q) _ _


theorem faceData_big (UL : List Rec) (x y cb M : ℕ) (hx : UL.length - 1 ≤ x)
    (hM : M = x - (UL.length - 1)) :
    faceData x y UL cb =
    { cb' := cb + M + y
      UL' := [(chn cb M (UL.headD dflt).1 0, chn (cb + M) y (actHead UL) 0)]
      mR := (List.range y).map fun j => (chn (cb + M) y (actHead UL) j, chn (cb + M) y (actHead UL) (j + 1))
      nR := (List.range M).map fun i => (chn cb M (UL.headD dflt).1 i, chn cb M (UL.headD dflt).1 (i + 1))
      lam := (chn cb M (UL.headD dflt).1 0, chn (cb + M) y (actHead UL) 0) } := by
  subst hM
  unfold faceData
  simp only [min_eq_left hx, Nat.sub_self, List.drop_zero, List.take_zero, List.nil_append]


/-- The renaming of the exhaust case: the front name `inr f` becomes the back name `inl a`, back names
from `a` on are shifted up by one, front names above `f` are shifted down by one. -/
def bigRen (a f : ℕ) : VN ≃ VN where
  toFun v := match v with
    | Sum.inl j => if j < a then Sum.inl j else Sum.inl (j + 1)
    | Sum.inr j => if j < f then Sum.inr j else if j = f then Sum.inl a else Sum.inr (j - 1)
  invFun v := match v with
    | Sum.inl j => if j < a then Sum.inl j else if j = a then Sum.inr f else Sum.inl (j - 1)
    | Sum.inr j => if j < f then Sum.inr j else Sum.inr (j + 1)
  left_inv v := by
    rcases v with j | j
    · by_cases h : j < a
      · simp [h]
      · simp [h, show ¬ j + 1 < a by omega, show j + 1 ≠ a by omega]
    · by_cases h : j < f
      · simp [h]
      · by_cases h' : j = f
        · subst h'; simp
        · simp [h, h', show ¬ j - 1 < f by omega, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  right_inv v := by
    rcases v with j | j
    · by_cases h : j < a
      · simp [h]
      · by_cases h' : j = a
        · subst h'; simp
        · simp [h, h', show ¬ j - 1 < a by omega, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    · by_cases h : j < f
      · simp [h]
      · simp [h, show ¬ j + 1 < f by omega, show j + 1 ≠ f by omega]

theorem bigRen_inl_lt {a f j : ℕ} (h : j < a) : bigRen a f (Sum.inl j) = Sum.inl j := by
  simp [bigRen, h]

theorem bigRen_inl_ge {a f j : ℕ} (h : a ≤ j) : bigRen a f (Sum.inl j) = Sum.inl (j + 1) := by
  simp [bigRen, Nat.not_lt.mpr h]

theorem bigRen_inr_lt {a f j : ℕ} (h : j < f) : bigRen a f (Sum.inr j) = Sum.inr j := by
  simp [bigRen, h]

theorem bigRen_inr_eq {a f : ℕ} : bigRen a f (Sum.inr f) = Sum.inl a := by
  simp [bigRen]

theorem bigRen_inr_gt {a f j : ℕ} (h : f < j) : bigRen a f (Sum.inr j) = Sum.inr (j - 1) := by
  simp [bigRen, Nat.not_lt.mpr h.le, Nat.ne_of_gt h]


theorem bigRen_fix {a f c : ℕ} (hc : c ≤ a) {v : VN} (hv : NmLt c f v) : bigRen a f v = v := by
  rcases v with j | j
  · exact bigRen_inl_lt (by simp only [NmLt] at hv; omega)
  · exact bigRen_inr_lt hv

theorem rl_fix {a f c : ℕ} (hc : c ≤ a) {r : Rec} (hr : NmLt c f r.1 ∧ NmLt c f r.2) :
    rl (bigRen a f) r = r := by
  obtain ⟨p, q⟩ := r
  simp only [rl, bigRen_fix hc hr.1, bigRen_fix hc hr.2]

theorem map_rl_fix {a f c : ℕ} (hc : c ≤ a) {l : List Rec}
    (hl : ∀ r ∈ l, NmLt c f r.1 ∧ NmLt c f r.2) : l.map (rl (bigRen a f)) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun r hr => rl_fix hc (hl r hr)

theorem chn1_ren (c m1 f : ℕ) (u : VN) (i : ℕ) (hi : i ≤ m1) :
    bigRen (c + m1) f (chn c m1 (Sum.inr f) i) = chn c (m1 + 1) u i := by
  unfold chn
  by_cases h : i < m1
  · simp [h, show i < m1 + 1 by omega, bigRen_inl_lt (show c + i < c + m1 by omega)]
  · have : i = m1 := by omega
    subst this
    simp [bigRen_inr_eq]

theorem chn2_ren (c m1 y f : ℕ) (t : VN) (hc : NmLt c f t) (j : ℕ) :
    bigRen (c + m1) f (chn (c + m1) y t j) = chn (c + m1 + 1) y t j := by
  unfold chn
  by_cases h : j < y
  · simp only [h, if_true]
    rw [bigRen_inl_ge (show c + m1 ≤ c + m1 + j by omega)]
    simp [add_assoc, add_comm, add_left_comm]
  · simp only [h, ite_false]
    exact bigRen_fix (by omega) hc


theorem comm_fe_big {s : MS} (hG : Good s) (hN : Names s) (hl : s.LL.getLast? = none) (x y : ℕ)
    (hx : s.UL.length ≤ x) :
    Sim (bigRen (s.cb + (x - s.UL.length)) s.cf) (backFace x y (frontEastE s))
      (frontEastE (backFace x y s)) := by
  have hUL := hG.ul
  have hk : 1 ≤ s.UL.length := List.length_pos_iff.mpr hUL
  have hLL : s.LL = [] := by simpa using hl
  set m1 := x - s.UL.length with hm1
  set c := s.cb with hc
  set f := s.cf with hf
  set t := actHead s.UL with ht
  set u := (s.UL.headD dflt).1 with hu
  have hNt : NmLt c f t := hN.act hUL
  have hNu : NmLt c f u := (hN.ul _ (headD_mem_of_ne hUL)).1
  have hLRu : (s.LR.headD dflt).1 = u := by
    have := hG.src
    rw [hLL, List.nil_append] at this
    exact this
  have d1 := faceData_big (newRecF s :: s.UL) x y c m1 (by simp; omega)
    (by simp only [List.length_cons, Nat.add_sub_cancel]; exact hm1)
  simp only [List.headD_cons, actHead_cons _ hUL, ← ht] at d1
  have d2 := faceData_big s.UL x y c (m1 + 1) (by omega) (by omega)
  rw [← ht, ← hu] at d2
  have hl2 : (backFace x y s).LL.getLast? =
      some (chn c (m1 + 1) u m1, chn c (m1 + 1) u (m1 + 1)) := by
    show ((faceData x y s.UL s.cb).nR ++ s.LL).getLast? = _
    rw [d2, hLL]
    simp [List.range_succ]
  rw [frontEastE_none hl, frontEastE_some hl2]
  unfold Reversal.backFace
  simp only [← hc, ← hf, d1, d2]
  have rF1 : (newRecF s).1 = Sum.inr f := rfl
  have rF2 : (newRecF s).2 = u := hLRu
  have hfixL : ∀ l : List Rec, (∀ r ∈ l, NmLt c f r.1 ∧ NmLt c f r.2) →
      l.map (rl (bigRen (c + m1) f)) = l := fun l hl => map_rl_fix (by omega) hl
  have e1 : ∀ i, i ≤ m1 → bigRen (c + m1) f (chn c m1 (Sum.inr f) i) = chn c (m1 + 1) u i :=
    fun i hi => chn1_ren c m1 f u i hi
  have e2 : ∀ j, bigRen (c + m1) f (chn (c + m1) y t j) = chn (c + (m1 + 1)) y t j := by
    intro j; rw [chn2_ren c m1 y f t hNt j, add_assoc]
  have hlam : rl (bigRen (c + m1) f) (chn c m1 (Sum.inr f) 0, chn (c + m1) y t 0) =
      (chn c (m1 + 1) u 0, chn (c + (m1 + 1)) y t 0) := by
    simp only [rl, e1 0 (Nat.zero_le _), e2]
  have hr2 : (chn c (m1 + 1) u m1, chn c (m1 + 1) u (m1 + 1)) = (Sum.inl (c + m1), u) := by
    simp [chn]
  have hrF : rl (bigRen (c + m1) f) (newRecF s) = (chn c (m1 + 1) u m1, chn c (m1 + 1) u (m1 + 1)) := by
    rw [hr2]
    simp only [rl, rF1, rF2, bigRen_inr_eq]
    rw [bigRen_fix (by omega) hNu]
  simp only [rF1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show bigRen (c + m1) f (Sum.inl (c + m1 + y + i)) = Sum.inl (c + (m1 + 1) + y + i)
    rw [bigRen_inl_ge (by omega)]
    congr 1; omega
  · intro i
    show bigRen (c + m1) f (Sum.inr (f + 1 + i)) = Sum.inr (f + i)
    rw [bigRen_inr_gt (by omega)]
    congr 1; omega
  · dsimp only
    simp only [List.map_cons, List.map_nil, hlam]
  · dsimp only
    rw [List.map_append, hfixL _ (fun r hr => hN.ur r hr), List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [rl, e2]
  · dsimp only
    simp only [List.map_cons, hrF, hfixL _ (fun r hr => hN.lr r hr)]
  · dsimp only
    rw [hLL]
    simp only [List.append_nil, List.range_succ, List.map_append, List.map_nil, List.map_cons,
      List.dropLast_concat, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' : i < m1 := List.mem_range.mp hi
    simp only [Function.comp, rl, e1 i hi'.le, e1 (i + 1) hi']
  · dsimp only
    have hq : s.Q.map (rl (bigRen (c + m1) f)) = s.Q := by
      conv_rhs => rw [← Multiset.map_id s.Q]
      exact Multiset.map_congr rfl fun r hr => rl_fix (by omega) (hN.q r hr)
    simp only [Multiset.map_add, hq, one, Multiset.map_singleton, hlam]
    have := hrF
    rw [this]
    exact add_right_comm _ _ _


theorem Equiv'.Rv {s s' : MS} (h : Equiv' s s') : Equiv' (Rv s) (Rv s') :=
  h.elim fun _ h => ⟨_, h.Rv⟩

theorem Step.swap_swap' (t : Step) : t.swap.swap = t := by cases t <;> rfl

theorem comm_fe {s : MS} (hG : Good s) (hN : Names s) (x y : ℕ) :
    Equiv' (backFace x y (frontEastE s)) (frontEastE (backFace x y s)) := by
  rcases hl : s.LL.getLast? with _ | r2
  · by_cases hx : x + 1 ≤ s.UL.length
    · exact Equiv'.of_eq (comm_fe_small hl hG.ul x y hx)
    · exact ⟨_, comm_fe_big hG hN hl x y (by omega)⟩
  · exact Equiv'.of_eq (comm_fe_ll hl x y)

theorem S_ee {s : MS} (hG : Good s) :
    Equiv' (back .east (front .east s)) (front .east (back .east s)) := by
  have hLR := hG.lr
  have hLR' : (back .east s).LR ≠ [] := (hG.back .east).lr
  rw [front_east_eq hLR, front_east_eq hLR']
  exact Equiv'.of_eq (comm_ee hG)

theorem S_fe {s : MS} (hG : Good s) (hN : Names s) (x y : ℕ) :
    Equiv' (back (.face x y) (front .east s)) (front .east (back (.face x y) s)) := by
  have hLR := hG.lr
  have hLR' : (back (.face x y) s).LR ≠ [] := (hG.back (.face x y)).lr
  rw [front_east_eq hLR, front_east_eq hLR']
  exact comm_fe hG hN x y

theorem S_ff {s : MS} (x y x' y' : ℕ) :
    Equiv' (back (.face x y) (front (.face x' y') s)) (front (.face x' y') (back (.face x y) s)) := by
  rw [front_face_eq, front_face_eq]
  exact Equiv'.of_eq (comm_ff x y x' y' s)

theorem comm_of_sym {s : MS} (t a : Step)
    (h : Equiv' (back a.swap (front t.swap (Rv s))) (front t.swap (back a.swap (Rv s)))) :
    Equiv' (back t (front a s)) (front a (back t s)) := by
  have h1 := h.Rv
  have e1 : Rv (back a.swap (front t.swap (Rv s))) = front a (back t s) := by
    unfold front
    rw [Step.swap_swap', Rv_Rv]
  have e2 : Rv (front t.swap (back a.swap (Rv s))) = back t (front a s) := by
    unfold front
    rw [Step.swap_swap', Rv_Rv]
  rw [e1, e2] at h1
  exact h1.symm

theorem S_ef {s : MS} (hG : Good s) (hN : Names s) (x' y' : ℕ) :
    Equiv' (back .east (front (.face x' y') s)) (front (.face x' y') (back .east s)) := by
  apply comm_of_sym
  exact S_fe hG.Rv hN.Rv y' x'

/-- Back steps commute with front steps, up to a renaming of vertices. -/
theorem comm_back_front {s : MS} (hG : Good s) (hN : Names s) (t a : Step) :
    Equiv' (back t (front a s)) (front a (back t s)) := by
  cases t with
  | east =>
    cases a with
    | east => exact S_ee hG
    | face x' y' => exact S_ef hG hN x' y'
  | face x y =>
    cases a with
    | east => exact S_fe hG hN x y
    | face x' y' => exact S_ff x y x' y'


/-! ### The base case: one step from the initial state -/

/-- The initial state `m_0`. -/
def initMS : MS := ⟨2, 0, [(Sum.inl 0, Sum.inl 1)], [], [(Sum.inl 0, Sum.inl 1)], [],
  ({(Sum.inl 0, Sum.inl 1)} : Multiset Rec)⟩

theorem Good.initMS : Good initMS := Good.init _ _

theorem Names.initMS : Names initMS := Names.init _ _ (by simp [NmLt]) (by simp [NmLt])

def baseFun (x y : ℕ) : VN → VN
  | Sum.inl j => if j = 0 then (if x = 0 then Sum.inl 0 else Sum.inl 2)
      else if j = 1 then (if y = 0 then Sum.inl 1 else Sum.inl (2 + x))
      else Sum.inl (j + (x + y))
  | Sum.inr j => if j < y then (if j = 0 then Sum.inl 1 else Sum.inl (2 + x + y - j))
      else if j < x + y then (if j = y then Sum.inl 0 else Sum.inl (2 + (x + y) - j))
      else Sum.inr (j - (x + y))

theorem baseFun_inj (x y : ℕ) : Function.Injective (baseFun x y) := by
  intro a b h
  rcases a with j | j <;> rcases b with k | k <;> simp only [baseFun] at h <;>
    split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega

theorem baseFun_surj (x y : ℕ) : Function.Surjective (baseFun x y) := by
  intro v
  rcases v with k | i
  · by_cases hk0 : k = 0
    · subst hk0
      by_cases hx : x = 0
      · exact ⟨Sum.inl 0, by simp [baseFun, hx]⟩
      · exact ⟨Sum.inr y, by simp [baseFun, hx]⟩
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hy : y = 0
      · exact ⟨Sum.inl 1, by simp [baseFun, hy]⟩
      · exact ⟨Sum.inr 0, by simp [baseFun, Nat.pos_of_ne_zero hy]⟩
    by_cases hk2 : k = 2
    · subst hk2
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · exact ⟨Sum.inl 2, by simp [baseFun, hx, hy]⟩
        · exact ⟨Sum.inl 1, by simp [baseFun, hx, hy]⟩
      · exact ⟨Sum.inl 0, by simp [baseFun, hx]⟩
    by_cases ha : k < 2 + x
    · refine ⟨Sum.inr (2 + (x + y) - k), ?_⟩
      simp only [baseFun]
      split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)
    by_cases hb : k = 2 + x
    · by_cases hy : y = 0
      · refine ⟨Sum.inl 2, ?_⟩
        simp only [baseFun]
        split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)
      · refine ⟨Sum.inl 1, ?_⟩
        simp only [baseFun]
        split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)
    by_cases hc : k < 2 + (x + y)
    · refine ⟨Sum.inr (2 + (x + y) - k), ?_⟩
      simp only [baseFun]
      split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)
    · refine ⟨Sum.inl (k - (x + y)), ?_⟩
      simp only [baseFun]
      split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)
  · refine ⟨Sum.inr (i + (x + y)), ?_⟩
    simp only [baseFun]
    split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inl.injEq, Sum.inr.injEq]; omega)

/-- The renaming of the base case (face step from the initial state). -/
noncomputable def baseRen (x y : ℕ) : VN ≃ VN := Equiv.ofBijective (baseFun x y) ⟨baseFun_inj x y, baseFun_surj x y⟩


theorem base_east : Equiv' (back .east initMS) (front .east initMS) := by
  have hLR : initMS.LR ≠ [] := by simp [initMS]
  rw [front_east_eq hLR, frontEastE_none (by simp [initMS])]
  show Equiv' (backEast initMS) _
  rw [backEast_nil (by simp [initMS])]
  refine ⟨(bigRen 0 0).symm, Sim.symm ?_⟩
  have h0 : bigRen 0 0 (Sum.inl 0) = Sum.inl 1 := bigRen_inl_ge (by omega)
  have h1 : bigRen 0 0 (Sum.inl 1) = Sum.inl 2 := bigRen_inl_ge (by omega)
  have h2 : bigRen 0 0 (Sum.inr 0) = Sum.inl 0 := bigRen_inr_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show bigRen 0 0 (Sum.inl (2 + i)) = Sum.inl (3 + i)
    rw [bigRen_inl_ge (by omega)]
    congr 1; omega
  · intro i
    show bigRen 0 0 (Sum.inr (1 + i)) = Sum.inr (0 + i)
    rw [bigRen_inr_gt (by omega)]
    congr 1; omega
  · simp [initMS, newRecF, newRec, actHead, rl, h0, h1, h2]
  · simp [initMS]
  · simp [initMS, newRecF, newRec, actHead, rl, h0, h1, h2]
  · simp [initMS]
  · simp [initMS, newRecF, newRec, actHead, rl, h0, h1, h2, one]
    exact Multiset.cons_swap _ _ 0


theorem rev_map_range {α : Type*} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).reverse = (List.range n).map (fun k => g (n - 1 - k)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_reverse]

theorem baseRen_apply (x y : ℕ) (v : VN) : baseRen x y v = baseFun x y v := rfl

theorem base_face (x y : ℕ) : Equiv' (back (.face x y) initMS) (front (.face x y) initMS) := by
  rw [front_face_eq]
  show Equiv' (backFace x y initMS) (frontFaceE x y initMS)
  have dB := faceData_big initMS.UL x y initMS.cb x (by simp [initMS]) (by simp [initMS])
  have dF := faceData_big (initMS.LR.reverse.map revRec) y x initMS.cf y (by simp [initMS])
    (by simp [initMS])
  unfold Reversal.backFace frontFaceE
  simp only [dB, dF]
  simp [initMS, actHead, revRec]
  refine ⟨(baseRen x y).symm, Sim.symm ?_⟩
  have hr0 : rl (baseRen x y) (Sum.inl 0, Sum.inl 1) =
      (chn 2 x (Sum.inl 0) 0, chn (2 + x) y (Sum.inl 1) 0) := by
    simp only [rl, baseRen_apply, baseFun, chn]
    split_ifs <;> first | (exfalso; omega) | simp_all
  have hr1 : rl (baseRen x y) (Sum.swap (chn y x (Sum.inr 0) 0), Sum.swap (chn 0 y (Sum.inr 1) 0)) =
      (Sum.inl 0, Sum.inl 1) := by
    simp only [rl, baseRen_apply, baseFun, chn]
    split_ifs <;> first | (exfalso; omega) | simp_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show baseFun x y (Sum.inl (2 + i)) = Sum.inl (2 + x + y + i)
    simp only [baseFun]
    split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq]; omega)
  · intro i
    show baseFun x y (Sum.inr (y + x + i)) = Sum.inr (0 + i)
    simp only [baseFun]
    split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inr.injEq]; omega)
  · simp only [List.map_cons, List.map_nil, hr0]
  · simp only [rev_map_range, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk' : k < y := List.mem_range.mp hk
    simp only [Function.comp, rl, revRec, baseRen_apply, baseFun, chn, Sum.swap_inl, Sum.swap_inr]
    split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; omega) | (simp only [Sum.swap, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; trace_state; done))
  · simp only [List.map_cons, List.map_nil, hr1]
  · simp only [rev_map_range, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk' : k < x := List.mem_range.mp hk
    simp only [Function.comp, rl, revRec, baseRen_apply, baseFun, chn, Sum.swap_inl, Sum.swap_inr]
    split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; omega) | (simp only [Sum.swap, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> first | (exfalso; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; omega) | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true]; trace_state; done))
  · simp only [Multiset.map_cons, one, Multiset.map_singleton, hr0, hr1]
    exact Multiset.cons_swap _ _ _

/-! ### Runs and the main commutation -/

/-- Run a list of back steps. -/
def backRun (s : MS) : List Step → MS
  | [] => s
  | t :: w => backRun (back t s) w

theorem backRun_append (s : MS) (u v : List Step) :
    backRun s (u ++ v) = backRun (backRun s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons t u ih => exact ih _

theorem Good.backRun {s : MS} (h : Good s) (w : List Step) : Good (backRun s w) := by
  induction w generalizing s with
  | nil => exact h
  | cons t w ih => exact ih (h.back t)

theorem Names.backRun {s : MS} (hG : Good s) (hN : Names s) (w : List Step) :
    Names (backRun s w) := by
  induction w generalizing s with
  | nil => exact hN
  | cons t w ih => exact ih (hG.back t) (hN.back hG.ul t)

theorem Equiv'.back {s s' : MS} (hG : Good s) (h : Equiv' s s') (t : Step) :
    Equiv' (back t s) (back t s') :=
  h.elim fun _ h => ⟨_, h.back hG.ul t⟩

theorem Equiv'.backRun {s s' : MS} (hG : Good s) (h : Equiv' s s') (w : List Step) :
    Equiv' (backRun s w) (backRun s' w) := by
  induction w generalizing s s' with
  | nil => exact h
  | cons t w ih => exact ih (hG.back t) (h.back hG t)

theorem Equiv'.front {s s' : MS} (hG : Good s) (h : Equiv' s s') (a : Step) :
    Equiv' (front a s) (front a s') :=
  ((h.Rv).back hG.Rv a.swap).Rv

/-- Lemma B: a front step can be pulled out of a run of back steps. -/
theorem lemmaB {s : MS} (hG : Good s) (hN : Names s) (a : Step) (v : List Step) :
    Equiv' (backRun (front a s) v) (front a (backRun s v)) := by
  induction v generalizing s with
  | nil => exact Equiv'.refl _
  | cons t v ih =>
    have h1 : Equiv' (back t (front a s)) (front a (back t s)) := comm_back_front hG hN t a
    exact (Equiv'.backRun ((hG.front a).back t) h1 v).trans (ih (hG.back t) (hN.back hG.ul t))

theorem base_step (a : Step) : Equiv' (back a initMS) (front a initMS) := by
  cases a with
  | east => exact base_east
  | face x y => exact base_face x y

/-- Renaming from `initMS` to `Rv initMS`. -/
def initRen : VN ≃ VN where
  toFun
    | Sum.inl i => if i = 0 then Sum.inr 1 else if i = 1 then Sum.inr 0 else Sum.inl (i - 2)
    | Sum.inr i => Sum.inr (i + 2)
  invFun
    | Sum.inl i => Sum.inl (i + 2)
    | Sum.inr i => if i = 0 then Sum.inl 1 else if i = 1 then Sum.inl 0 else Sum.inr (i - 2)
  left_inv := by
    rintro (i | i)
    · simp only
      split_ifs <;> first | (exfalso; omega) | (simp <;> omega)
    · simp
  right_inv := by
    rintro (i | i)
    · simp
    · simp only
      split_ifs <;> first | (exfalso; omega) | (simp <;> omega)

theorem initMS_Rv : Equiv' initMS (Rv initMS) := by
  refine ⟨initRen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [initMS, Rv, initRen]
    omega
  · intro i
    simp [initMS, Rv, initRen]
    omega
  · simp [initMS, Rv, initRen, rl, revRec]
  · simp [initMS, Rv]
  · simp [initMS, Rv, initRen, rl, revRec]
  · simp [initMS, Rv]
  · simp [initMS, Rv, initRen, rl, revRec]

/-- The reversed-and-swapped step sequence. -/
def revW (w : List Step) : List Step := (w.map Step.swap).reverse

theorem front_swap_Rv (t : Step) (X : MS) : front t.swap (Rv X) = Rv (back t X) := by
  unfold front
  rw [Step.swap_swap', Rv_Rv]

/-- Main commutation at the level of the id-free model. -/
theorem main_ms (w : List Step) :
    Equiv' (backRun initMS (revW w)) (Rv (backRun initMS w)) := by
  induction w using List.reverseRecOn with
  | nil => simpa [revW, backRun] using initMS_Rv
  | append_singleton w t ih =>
    have e : revW (w ++ [t]) = t.swap :: revW w := by simp [revW]
    rw [e, backRun_append]
    have h1 := Equiv'.backRun (Good.initMS.back t.swap) (base_step t.swap) (revW w)
    have h2 := lemmaB Good.initMS Names.initMS t.swap (revW w)
    have h3 := Equiv'.front (Good.initMS.backRun (revW w)) ih t.swap
    rw [front_swap_Rv] at h3
    exact (h1.trans h2).trans h3


end BipolarUniversality.Section7.Reversal
