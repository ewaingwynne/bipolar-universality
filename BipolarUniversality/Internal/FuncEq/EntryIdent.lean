/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryHalf

/-!
# Entry vertices are the vertices `x'_{j+1+s}` of `M_{τ,∞}` (packet P3, part 4)

Stage level.  `urV m_τ = L ++ urV m_{τ-1}` with `|L| = j` (`urV_stepFace`); along the east steps of the
shifted walk, `urV` is popped one vertex at a time (`urV_east_stack`), hence
`λ^-_{τ + η'_q} = (urV m_τ)[q - 1]` for `1 ≤ q ≤ |UR(m_τ)| + 1` (`endId_eta_eq_urV`), i.e. the old
upper-right vertices `u_s = (urV m_{τ-1})[s]`, `0 ≤ s ≤ ℓ = |UR(m_{τ-1})|`, are the vertices
`x'_{j+1+s}` (`entry_eq_xprime`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk

/-- A face step `(-x, y)` puts `y` new vertices below the old upper-right path. -/
theorem urV_stepFace {s : KState} (h : KState.Inv s) (x y : ℕ) :
    ∃ L : List ℕ, L.length = y ∧ KState.urV (s.stepFace x y) = L ++ KState.urV s := by
  have hold : ∀ f ∈ s.UR, ((s.stepFace x y).edge f).head = (s.edge f).head := fun f hf => by
    rw [KState.face_old s x y (h.wf.lt f (by simp [hf]))]
  have hU : KState.urV (s.stepFace x y) =
      ((s.stepFace x y).edge (s.E.length + KState.fm s x)).head ::
        ((List.range y).map (fun i => ((s.stepFace x y).edge (s.E.length + KState.fm s x + 1 + i)).head)
          ++ s.UR.map (fun f => (s.edge f).head)) := by
    unfold KState.urV
    rw [KState.active_stepFace, KState.stepFace_UR, List.map_append, List.map_map]
    congr 2
    exact List.map_congr_left hold
  have hft : (s.edge s.active).head = KState.ft s := rfl
  have hhd : ((s.stepFace x y).edge (s.E.length + KState.fm s x)).head =
      if 0 < y then s.nv + KState.fm s x else KState.ft s := by
    rw [KState.face_lam]; simp [KState.faceLam]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · refine ⟨[], rfl, ?_⟩
    rw [hU, hhd]
    simp [KState.urV, hft]
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    refine ⟨((s.stepFace x (y' + 1)).edge (s.E.length + KState.fm s x)).head ::
      (List.range y').map (fun i => ((s.stepFace x (y' + 1)).edge
        (s.E.length + KState.fm s x + 1 + i)).head), by simp, ?_⟩
    rw [hU, List.range_succ, List.map_append]
    have hlast : ((s.stepFace x (y' + 1)).edge (s.E.length + KState.fm s x + 1 + y')).head =
        KState.ft s := by
      rw [KState.face_mR s x (y' + 1) (by omega)]; simp
    simp only [List.map_cons, List.map_nil, hlast, KState.urV, hft, List.cons_append,
      List.append_assoc, List.nil_append]

section East

theorem urV_stepEast_cons {s : KState} (h : KState.Inv s) {e : ℕ} {u : List ℕ}
    (hUR : s.UR = e :: u) : KState.urV s.stepEast = (KState.urV s).tail := by
  obtain ⟨-, -, hU', -, -, -, -⟩ := KState.stepEast_cons_fields s e u hUR
  obtain ⟨hed, -⟩ := KState.stepEast_cons_edge h.wf hUR
  have hact : s.stepEast.active = e := KState.active_stepEast_cons hUR
  have hmap : u.map (fun f => (s.stepEast.edge f).head) = u.map (fun f => (s.edge f).head) :=
    List.map_congr_left fun f _ => (hed f).2
  simp only [KState.urV, hact, hU', (hed e).2, hmap, hUR, List.map_cons, List.tail_cons]

/-- `urV` is determined by `UR` and `LR` along a stretch where both are unchanged. -/
theorem urV_eq_of_stack (ζ : ℕ → Step) {a b : ℕ} (hab : a ≤ b)
    (hUR : (stageN ζ b).UR = (stageN ζ a).UR) (hLR : (stageN ζ b).LR = (stageN ζ a).LR) :
    KState.urV (stageN ζ b) = KState.urV (stageN ζ a) := by
  have hIa := inv_stageN ζ a
  have hIb := inv_stageN ζ b
  have hper : ∀ f ∈ (stageN ζ a).UR ∪ (stageN ζ a).LR,
      ((stageN ζ b).edge f).tail = ((stageN ζ a).edge f).tail ∧
        ((stageN ζ b).edge f).head = ((stageN ζ a).edge f).head := fun f hf =>
    stage_end_persist ζ hab (hIa.wf.lt f (by
      rcases List.mem_union_iff.mp hf with hf | hf <;> simp [hf]))
  have hmap : (stageN ζ b).UR.map (fun f => ((stageN ζ b).edge f).head) =
      (stageN ζ a).UR.map (fun f => ((stageN ζ a).edge f).head) := by
    rw [hUR]
    exact List.map_congr_left fun f hf => (hper f (List.mem_union_iff.mpr (Or.inl hf))).2
  unfold KState.urV
  rw [hmap]
  congr 1
  cases hU : (stageN ζ a).UR with
  | nil =>
    have hU' : (stageN ζ b).UR = [] := by rw [hUR, hU]
    have hs1 := sink_stageN ζ b
    have hs2 := sink_stageN ζ a
    unfold sinkV at hs1 hs2
    rw [hU'] at hs1; rw [hU] at hs2
    simp only [List.getLast?_nil, Option.map_none, Option.getD_none] at hs1 hs2
    rw [hs1, hs2]
    unfold lrV
    rw [hLR]
    exact congrArg (fun o => o.getD 0) (getLast_head_congr
      (l := (stageN ζ a).LR) (g := fun f => ((stageN ζ b).edge f).head)
      (g' := fun f => ((stageN ζ a).edge f).head) fun f hf =>
        (hper f (List.mem_union_iff.mpr (Or.inr hf))).2)
  | cons e u =>
    have hU' : (stageN ζ b).UR = e :: u := by rw [hUR, hU]
    rw [← active_head_of_ur hIb hU', ← active_head_of_ur hIa hU]
    exact (hper e (List.mem_union_iff.mpr (Or.inl (by simp [hU])))).1

variable {ζ : ℕ → Step}

/-- The shifted-walk `R` hits level `-q` at the time `a + eta' q` of the walk `ζ`. -/
theorem Rw2_eta (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (a q : ℕ) :
    Rw2 ζ (a + eta (shiftN a ζ) q) = Rw2 ζ a - q ∧
      ∀ t, a ≤ t → t < a + eta (shiftN a ζ) q → Rw2 ζ a - q < Rw2 ζ t := by
  have hR' := hR_shiftN hR a
  have h1 := eta_eq hR' q
  obtain ⟨-, h2⟩ := eta_spec hR' q
  rw [Rw2_shiftN] at h1
  refine ⟨by omega, fun t hat hta => ?_⟩
  have := h2 (t - a) (by omega)
  rw [Rw2_shiftN, show a + (t - a) = t by omega] at this
  omega

/-- One east step pops the upper-right path: the stack discipline between `E_q` and `E_{q+1}`. -/
theorem eta_stack_step (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (a q : ℕ) :
    a + eta (shiftN a ζ) q < a + eta (shiftN a ζ) (q + 1) ∧
    ζ (a + eta (shiftN a ζ) (q + 1) - 1) = Step.east ∧
    (stageN ζ (a + eta (shiftN a ζ) (q + 1) - 1)).UR = (stageN ζ (a + eta (shiftN a ζ) q)).UR ∧
    (stageN ζ (a + eta (shiftN a ζ) (q + 1) - 1)).LR = (stageN ζ (a + eta (shiftN a ζ) q)).LR := by
  obtain ⟨hq1, hq2⟩ := Rw2_eta hR a q
  obtain ⟨hr1, hr2⟩ := Rw2_eta hR a (q + 1)
  set i := a + eta (shiftN a ζ) q with hi
  set T := a + eta (shiftN a ζ) (q + 1) with hT
  have hia : a ≤ i := by omega
  have hiT : i < T := by
    by_contra hcon
    have hTi : T ≤ i := by omega
    rcases Nat.eq_or_lt_of_le hTi with h | h
    · rw [h] at hr1; push_cast at hq1 hr1; omega
    · have := hq2 T (by omega) h
      push_cast at this hr1; omega
  have hRT1 : Rw2 ζ (T - 1) = Rw2 ζ a - q := by
    have h1 := hr2 (T - 1) (by omega) (by omega)
    have h2 := Rw2_step_ge ζ (T - 1)
    rw [show T - 1 + 1 = T by omega] at h2
    push_cast at h1 h2 hr1
    omega
  have hzT : ζ (T - 1) = Step.east := by
    apply Rw2_step_eq_east
    rw [show T - 1 + 1 = T by omega]
    push_cast at hr1 hRT1
    omega
  refine ⟨hiT, hzT, ?_⟩
  have hle : ∀ m, i ≤ m → m ≤ i + (T - 1 - i) → Rw2 ζ i ≤ Rw2 ζ m := by
    intro m h1 h2
    have := hr2 m (by omega) (by omega)
    push_cast at this hq1
    omega
  obtain ⟨Y, hY, hlen, hLR⟩ := ur_stack ζ i (T - 1 - i) hle
  rw [show i + (T - 1 - i) = T - 1 by omega] at hY hlen hLR
  have hY0 : Y = [] := by
    rw [hRT1, hq1] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  rw [hY0, List.nil_append] at hY
  exact ⟨hY, hLR⟩

/-- Along the east steps of the shifted walk, `UR` and `urV` of the stage are popped one at a time. -/
theorem urV_eta_stack (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (a : ℕ) :
    ∀ q, q ≤ (stageN ζ a).UR.length →
      (stageN ζ (a + eta (shiftN a ζ) q)).UR = (stageN ζ a).UR.drop q ∧
      KState.urV (stageN ζ (a + eta (shiftN a ζ) q)) = (KState.urV (stageN ζ a)).drop q := by
  intro q
  induction q with
  | zero =>
    intro _
    have h0 : eta (shiftN a ζ) 0 = 0 := eta_zero _
    simp [h0]
  | succ q ih =>
    intro hq
    obtain ⟨hU, hV⟩ := ih (by omega)
    obtain ⟨hlt, hz, hUR, hLR⟩ := eta_stack_step hR a q
    set T := a + eta (shiftN a ζ) (q + 1) with hT
    have hne : (stageN ζ (a + eta (shiftN a ζ) q)).UR ≠ [] := by
      rw [hU]; intro h; have := List.length_eq_zero_iff.mpr h; simp at this; omega
    obtain ⟨e, u, hU'⟩ := List.exists_cons_of_ne_nil hne
    have hU2 : (stageN ζ (T - 1)).UR = e :: u := by rw [hUR]; exact hU'
    have hs : stageN ζ T = (stageN ζ (T - 1)).stepEast := by
      have h1 : T = (T - 1) + 1 := by omega
      conv_lhs => rw [h1, stageN_succ413, hz]
      rfl
    have hIT := inv_stageN ζ (T - 1)
    refine ⟨?_, ?_⟩
    · rw [hs, (KState.stepEast_cons_fields _ e u hU2).2.2.1]
      have h := hU'.symm.trans hU
      rw [← List.tail_drop, ← h]
      rfl
    · rw [hs, urV_stepEast_cons hIT hU2,
        urV_eq_of_stack ζ (show a + eta (shiftN a ζ) q ≤ T - 1 by omega) hUR hLR, hV]
      simp [List.tail_drop]

/-- `λ^-_{a + η'_{q+1}} = (urV m_a)[q]` for `q ≤ |UR(m_a)|` (vertex ids of `M_{0,∞}`; `η'` the hitting
times of the walk shifted by `a`). -/
theorem urV_getElem?_eq_endId_eta (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (a q : ℕ)
    (hq : q ≤ (stageN ζ a).UR.length) :
    (KState.urV (stageN ζ a))[q]? = some (endId ζ (a + eta (shiftN a ζ) (q + 1)) false) := by
  obtain ⟨hlt, hz, hUR, hLR⟩ := eta_stack_step hR a q
  obtain ⟨-, hV⟩ := urV_eta_stack hR a q hq
  set T := a + eta (shiftN a ζ) (q + 1) with hT
  have hs : stageN ζ T = (stageN ζ (T - 1)).stepEast := by
    have h1 : T = (T - 1) + 1 := by omega
    conv_lhs => rw [h1, stageN_succ413, hz]
    rfl
  have h2 : endId ζ T false = (KState.urV (stageN ζ (T - 1))).headD 0 := by
    have h3 : endId ζ T false = ((stageN ζ T).edge (stageN ζ T).active).tail := by
      simp [endId]
    rw [h3, hs, east_active_tail (inv_stageN ζ (T - 1))]
    simp [KState.urV]
  rw [h2, urV_eq_of_stack ζ (show a + eta (shiftN a ζ) q ≤ T - 1 by omega) hUR hLR, hV]
  have hlen : q < (KState.urV (stageN ζ a)).length := by
    simp only [KState.urV, List.length_cons, List.length_map]; omega
  rw [List.getElem?_eq_getElem hlen]
  have : ((KState.urV (stageN ζ a)).drop q).headD 0 = (KState.urV (stageN ζ a))[q] := by
    rw [List.headD_eq_head?_getD, List.head?_drop]; simp [hlen]
  rw [this]

section Succ

variable {i j n : ℕ} (hz : ζ n = Step.face i j)

include hz in
/-- **Entry vertices are the `x'_{j+1+s}`.**  The old upper-right path vertex `u_s = (urV m_{τ-1})[s]`,
`0 ≤ s ≤ ℓ = |UR(m_{τ-1})|`, is the tail of `λ_{τ + η'_{j+1+s}}`, where `η'_m` are the hitting times of
the walk shifted by `τ = n + 1` (so `u_s = x'_{j+1+s}` as vertices of `M_{τ,∞}`).  No `E`-hypotheses
beyond the face step at `n` are used. -/
theorem entry_getElem?_eq_endId (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) {s : ℕ}
    (hs : s ≤ (stageN ζ n).UR.length) :
    (KState.urV (stageN ζ n))[s]? =
      some (endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false) := by
  obtain ⟨L, hL, hurV⟩ := urV_stepFace (inv_stageN ζ n) i j
  rw [← stageN_face hz] at hurV
  have hUR : (stageN ζ (n + 1)).UR.length = j + (stageN ζ n).UR.length := by
    rw [stageN_face hz, KState.stepFace_UR]; simp
  have h := urV_getElem?_eq_endId_eta hR (n + 1) (j + s) (by omega)
  rw [hurV, List.getElem?_append_right (by omega), hL, show j + s - j = s by omega] at h
  rw [h, show j + s + 1 = j + 1 + s by omega]

end Succ

end East


end BipolarUniversality.FuncEq
end
