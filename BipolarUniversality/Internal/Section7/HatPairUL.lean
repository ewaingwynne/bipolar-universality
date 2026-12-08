module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairDef
public import BipolarBusemann.Internal.Quadrant.StructureBdy
public import BipolarBusemann.Internal.Quadrant.StructureCutStage
public import BipolarBusemann.Internal.Quadrant.StructureCutBack
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Internal.Section4.QBusCut
public import BipolarBusemann.Internal.KMSW.QExtraFace

/-!
# Section 7: the marked vertex `ẑ` on the upper-left boundary of `M̂(r)` (Lemma 7.4, step (b))

For a good quadrant walk (`QbGood ζ`: `L̂ ≥ 0` and infinitely many cut times) and a time `k` with
`ζ k = east`, let `m = min_{j ≥ k+1} L̂(j)`.  Then `zHatIdx ζ (stageN ζ k) = m` (`zHatIdx_eq`): the vertices of
the upper-left boundary of `stageN ζ k` that lie on the left boundary of the quadrant map are exactly those of
index `≤ m`.  Vertices of index `i > m` leave the upper boundary for ever (`not_onUpper_face`,
`not_onUpper_forward`: `OnUpper` is the set of vertices on `UL` or the upper-right chain, which is closed
under steps up to fresh vertices).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7
open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4

theorem UL_succ_getElem {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k t : ℕ)
    (ht : (t : ℤ) < (ZwalkN ζ (k + 1)).1) :
    (stageN ζ (k + 1)).UL[t]? = (stageN ζ k).UL[t]? := by
  have hlen := (lengths_nonneg hL k).2
  have hsucc := ZwalkN_succ ζ k
  show ((stageN ζ k).step (ζ k)).UL[t]? = _
  cases hz : ζ k with
  | east =>
    have hv : (Step.east).vec = (1, -1) := rfl
    rw [hz, hv] at hsucc
    have hsucc1 := congrArg Prod.fst hsucc
    simp only [Prod.fst_add] at hsucc1
    show (stageN ζ k).stepEast.UL[t]? = _
    cases hUR : (stageN ζ k).UR with
    | nil =>
      rw [(KState.stepEast_nil_fields _ hUR).2.1, List.getElem?_append_left (by omega)]
    | cons e UR' =>
      rw [(KState.stepEast_cons_fields _ e UR' hUR).2.1, List.getElem?_append_left (by omega)]
  | face x y =>
    show ((stageN ζ k).stepFace x y).UL[t]? = _
    rw [KState.stepFace_UL]
    have hv : (Step.face x y).vec = (-(x : ℤ), (y : ℤ)) := rfl
    rw [hz, hv] at hsucc
    have hsucc1 := congrArg Prod.fst hsucc
    simp only [Prod.fst_add] at hsucc1
    have hnn := hL (k + 1)
    have hj : KState.fj (stageN ζ k) x = ((ZwalkN ζ k).1 - x).toNat := by
      unfold KState.fj KState.faceJ
      omega
    rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take]
    split_ifs with hc
    · rfl
    · omega


theorem UL_range_eq {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {k n' : ℕ} (hkn : k ≤ n') {t : ℕ}
    (h : ∀ j, k < j → j ≤ n' → (t : ℤ) < (ZwalkN ζ j).1) :
    (stageN ζ n').UL[t]? = (stageN ζ k).UL[t]? := by
  induction n', hkn using Nat.le_induction with
  | base => rfl
  | succ n' hkn ih =>
    rw [UL_succ_getElem hL n' t (h (n' + 1) (by omega) le_rfl)]
    exact ih fun j h1 h2 => h j h1 (by omega)

theorem ulVtx_eq_of_UL {ζ : ℕ → Step} {n n' : ℕ} (hnn : n ≤ n') {i : ℕ} (hi : 1 ≤ i)
    (h : (stageN ζ n').UL[i - 1]? = (stageN ζ n).UL[i - 1]?) :
    ulVtx (stageN ζ n') i = ulVtx (stageN ζ n) i := by
  have hi0 : i ≠ 0 := by omega
  unfold ulVtx
  simp only [hi0, ite_false]
  rw [h]
  cases hc : (stageN ζ n).UL[i - 1]? with
  | none => rfl
  | some e =>
    have hmem : e ∈ (stageN ζ n).UL := List.mem_of_getElem? hc
    have hlt : e < (stageN ζ n).E.length := (inv_stageN ζ n).wf.lt e (by simp [hmem])
    obtain ⟨-, -, h3, -⟩ := stageN_edge_old ζ hnn hlt
    simp [h3]

theorem ulVtx_eq_tail {ζ : ℕ → Step} (n : ℕ) {a e : ℕ} (he : (stageN ζ n).UL[a]? = some e) :
    ulVtx (stageN ζ n) a = some ((stageN ζ n).edge e).tail := by
  unfold ulVtx
  by_cases ha : a = 0
  · subst ha; simp [he]
  · simp only [ha, ite_false]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb : b < (stageN ζ n).UL.length := by
      have := (List.getElem?_eq_some_iff.mp he).1; omega
    have hb' : (stageN ζ n).UL[b]? = some (stageN ζ n).UL[b] := List.getElem?_eq_getElem hb
    simp only [Nat.add_sub_cancel, hb', Option.map_some]
    rw [(qinv_stageN ζ n).ulchain b _ e hb' he]

theorem ulVtx_inj {ζ : ℕ → Step} (n : ℕ) {a b e e' : ℕ} (he : (stageN ζ n).UL[a]? = some e)
    (he' : (stageN ζ n).UL[b]? = some e') {v : ℕ} (h1 : ulVtx (stageN ζ n) a = some v)
    (h2 : ulVtx (stageN ζ n) b = some v) : a = b := by
  rw [ulVtx_eq_tail n he] at h1
  rw [ulVtx_eq_tail n he'] at h2
  have hS := inv_stageN ζ n
  have hq := qinv_stageN ζ n
  exact tails_inj (KState.good_stageN ζ n).acyc (stageN ζ n).UL
    (fun f hf => ⟨hS.wf.lt f (by simp [hf]), hS.wf.ul f hf⟩) hq.ulchain he he'
    ((Option.some.inj h1).trans (Option.some.inj h2).symm)


theorem not_onUpper_face {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {j x y : ℕ}
    (hz : ζ j = Step.face x y) {i v : ℕ} (hi1 : 1 ≤ i) (hiL : (i : ℤ) ≤ (ZwalkN ζ j).1)
    (hlow : (ZwalkN ζ (j + 1)).1 < i) (hv : ulVtx (stageN ζ j) i = some v) :
    ¬ OnUpper (stageN ζ (j + 1)) v := by
  have hS := inv_stageN ζ j
  have hlen := (lengths_nonneg hL j).2
  have hsucc := ZwalkN_succ ζ j
  have hvec : (Step.face x y).vec = (-(x : ℤ), (y : ℤ)) := rfl
  rw [hz, hvec] at hsucc
  have hsucc1 := congrArg Prod.fst hsucc
  simp only [Prod.fst_add] at hsucc1
  have hnn := hL (j + 1)
  have hstep : stageN ζ (j + 1) = (stageN ζ j).stepFace x y := stageN_succ_eq_stepFace hz
  set S := stageN ζ j with hSdef
  have hfj : KState.fj S x = ((ZwalkN ζ j).1 - x).toNat := by
    unfold KState.fj KState.faceJ
    omega
  have hfm : KState.fm S x = 0 := by
    unfold KState.fm KState.faceM
    omega
  have hfjlt : KState.fj S x < i := by omega
  -- the entry at index `i`
  have hiUL : i < S.UL.length := by omega
  have hEi : S.UL[i]? = some S.UL[i] := List.getElem?_eq_getElem hiUL
  set ei := S.UL[i] with hei
  have hvt : v = (S.edge ei).tail := by
    have := ulVtx_eq_tail j hEi
    rw [this] at hv
    exact (Option.some.inj hv).symm
  have heiM : ei ∈ S.UL := List.getElem_mem hiUL
  have heiLt : ei < S.E.length := hS.wf.lt ei (by simp [heiM])
  have hvlt : v < S.nv := by
    rw [hvt, KState.edge_of_lt S heiLt]
    exact (hS.wf.vlt _ (List.getElem_mem _)).1
  have hvur : v ∉ KState.urV S := by
    rw [hvt]
    exact hS.snk_pres ei heiLt (hS.wf.ul ei heiM)
  have hjl : ∀ a, a < i → a < S.UL.length → ∀ e, S.UL[a]? = some e → ulVtx S a ≠ some v := by
    intro a hai _ e he hav
    have := ulVtx_inj j he hEi hav hv
    omega
  rw [hstep]
  rintro (⟨f, hf, hfv⟩ | hfv)
  · rw [KState.stepFace_UL] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨a, haf, rfl⟩ := List.getElem_of_mem hf
      have haf2 : a < KState.fj S x ∧ a < S.UL.length := by simpa [List.length_take] using haf
      have haf' := haf2.1
      have haUL := haf2.2
      have hget : (S.UL.take (KState.fj S x))[a] = S.UL[a] := List.getElem_take ..
      rw [hget] at hfv
      have hfold : (S.stepFace x y).edge S.UL[a] = S.edge S.UL[a] :=
        KState.face_old S x y (hS.wf.lt _ (by simp [List.getElem_mem haUL]))
      rw [hfold] at hfv
      have hea : S.UL[a]? = some S.UL[a] := List.getElem?_eq_getElem haUL
      rcases hfv with h | h
      · exact hjl a (by omega) haUL _ hea (by rw [ulVtx_eq_tail j hea, h])
      · have ha1 : a + 1 < S.UL.length := by omega
        have hea1 : S.UL[a + 1]? = some S.UL[a + 1] := List.getElem?_eq_getElem ha1
        refine hjl (a + 1) (by omega) ha1 _ hea1 ?_
        unfold ulVtx
        simp [hea, h]
    · have hf' : f = S.E.length + KState.fm S x := by simpa using hf
      subst hf'
      rw [KState.face_lam] at hfv
      unfold KState.faceLam at hfv
      rcases hfv with h | h
      · rw [hfm] at h
        simp only [lt_irrefl, ite_false] at h
        -- tail of the new edge is the tail of `UL[fj]`
        have hfjUL : KState.fj S x < S.UL.length := by omega
        have hefj : S.UL[KState.fj S x]? = some S.UL[KState.fj S x] := List.getElem?_eq_getElem hfjUL
        refine hjl (KState.fj S x) hfjlt hfjUL _ hefj ?_
        rw [ulVtx_eq_tail j hefj, ← h]
        unfold KState.fu
        rw [List.drop_eq_getElem_cons hfjUL]
        rfl
      · rw [hfm] at h
        by_cases hy : 0 < y
        · simp only [hy, ite_true] at h; omega
        · simp only [hy, ite_false] at h
          apply hvur
          rw [← h]
          simp [KState.ft, KState.urV]
  · rw [KState.urV_stepFace hS] at hfv
    rcases List.mem_append.mp hfv with h | h
    · obtain ⟨a, -, ha⟩ := List.mem_map.mp h
      omega
    · exact hvur h


theorem not_onUpper_forward {ζ : ℕ → Step} {j v : ℕ} (hv : v < (stageN ζ j).nv)
    (h : ¬ OnUpper (stageN ζ j) v) :
    ∀ n, j ≤ n → ¬ OnUpper (stageN ζ n) v := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have hvn : v < (stageN ζ n).nv := lt_of_lt_of_le hv (nv_stageN_mono ζ hn)
    intro hon
    have hS := inv_stageN ζ n
    cases hz : ζ n with
    | east =>
      rw [stageN_succ_eq_stepEast hz] at hon
      cases hUR : (stageN ζ n).UR with
      | nil =>
        rcases OnUpper.stepEast_nil hS hUR hon with h1 | h1
        · exact ih h1
        · omega
      | cons e UR' => exact ih (OnUpper.stepEast_cons hS hUR hon)
    | face x y =>
      rw [stageN_succ_eq_stepFace hz] at hon
      rcases OnUpper.stepFace hS x y hon with h1 | h1
      · exact ih h1
      · omega


theorem qbGood_infinite {ζ : ℕ → Step} (hg : QbGood ζ) :
    {n : ℕ | 1 ≤ n ∧ ζ ∈ quadA n ∧ ζ ∈ quadB n}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m => qCutTime ζ (m + 1))
    (fun a b h => by simpa using hg.2.1.injective h) (fun m => hg.2.2 m)

theorem ulVtx_zero {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (n : ℕ) :
    ulVtx (stageN ζ n) 0 = some 0 := by
  have hS := inv_stageN ζ n
  have hne : 0 < (stageN ζ n).UL.length := List.length_pos_iff.mpr hS.wf.ne
  have he : (stageN ζ n).UL[0]? = some (stageN ζ n).UL[0] := List.getElem?_eq_getElem hne
  have := (hS.L0 0 _ he).mpr ⟨rfl, LL_nil hL n⟩
  simp [ulVtx, he, this]

theorem zHatIdx_eq {ζ : ℕ → Step} (hg : QbGood ζ) {k m n1 : ℕ} (hk : ζ k = Step.east)
    (hm : ∀ j, k + 1 ≤ j → (m : ℤ) ≤ (ZwalkN ζ j).1) (hn1 : k + 1 ≤ n1)
    (hn1m : (ZwalkN ζ n1).1 = m) : zHatIdx ζ (stageN ζ k) = m := by
  have hL := hg.1
  have hinf := qbGood_infinite hg
  have hsucc := ZwalkN_succ ζ k
  have hvec : (Step.east).vec = (1, -1) := rfl
  rw [hk, hvec] at hsucc
  have hsucc1 := congrArg Prod.fst hsucc
  simp only [Prod.fst_add] at hsucc1
  have hlenk := (lengths_nonneg hL k).2
  have hBn1 : ζ ∈ quadB n1 := fun j hj => by rw [hn1m]; exact hm j (by omega)
  have hmem : m ∈ {i : ℕ | ∃ v, ulVtx (stageN ζ k) i = some v ∧ ∃ m', leftBdyVtx ζ m' = some v} := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact ⟨0, ulVtx_zero hL k, 0, leftBdy_zero ζ⟩
    · obtain ⟨e, he, -, -, -, -, -, hhead, -, -⟩ :=
        leftBdy_stage hL hBn1 (t := m - 1) (by omega)
      have hUL : (stageN ζ n1).UL[m - 1]? = (stageN ζ k).UL[m - 1]? :=
        UL_range_eq hL (by omega) (fun j hj1 _ => by have := hm j (by omega); omega)
      have hu := ulVtx_eq_of_UL (n := k) (n' := n1) (by omega) (i := m) hpos hUL
      refine ⟨((stageN ζ n1).edge e).head, ?_, m, ?_⟩
      · rw [← hu]
        unfold ulVtx
        simp [show m ≠ 0 by omega, he]
      · rw [show m = m - 1 + 1 by omega, hhead]
  have hub : ∀ i ∈ {i : ℕ | ∃ v, ulVtx (stageN ζ k) i = some v ∧ ∃ m', leftBdyVtx ζ m' = some v},
      i ≤ m := by
    rintro i ⟨v, hv, m', hm'⟩
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hi1 : 1 ≤ i := by omega
    have hiUL : i - 1 < (stageN ζ k).UL.length := by
      unfold ulVtx at hv
      simp only [show i ≠ 0 by omega, ite_false] at hv
      cases hc : (stageN ζ k).UL[i - 1]? with
      | none => simp [hc] at hv
      | some e => exact (List.getElem?_eq_some_iff.mp hc).1
    have hiL1 : (i : ℤ) ≤ (ZwalkN ζ (k + 1)).1 := by omega
    -- first time after `k` the walk goes below `i`
    have hex : ∃ j, k + 1 ≤ j ∧ (ZwalkN ζ j).1 < i := ⟨n1, hn1, by omega⟩
    classical
    obtain ⟨tstar, hts, hmin⟩ : ∃ t, (k + 1 ≤ t ∧ (ZwalkN ζ t).1 < i) ∧
        ∀ j, j < t → ¬ (k + 1 ≤ j ∧ (ZwalkN ζ j).1 < i) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    obtain ⟨j0, hj0⟩ : ∃ j0, tstar = j0 + 1 := ⟨tstar - 1, by
      have : tstar ≠ k + 1 := by
        intro h; rw [h] at hts; omega
      have := hts.1; omega⟩
    have hj0k : k + 1 ≤ j0 := by
      have : tstar ≠ k + 1 := by
        intro h; rw [h] at hts; omega
      have := hts.1; omega
    have hLj0 : (i : ℤ) ≤ (ZwalkN ζ j0).1 := by
      have := not_lt.mp (not_and.mp (hmin j0 (by omega)) hj0k); omega
    have hLt : (ZwalkN ζ (j0 + 1)).1 < i := by rw [← hj0]; exact hts.2
    -- the step `j0 → j0+1` is a face step
    obtain ⟨x, y, hz⟩ : ∃ x y, ζ j0 = Step.face x y := by
      cases hz : ζ j0 with
      | east =>
        exfalso
        have h2 := ZwalkN_succ ζ j0
        rw [hz, hvec] at h2
        have h3 := congrArg Prod.fst h2
        simp only [Prod.fst_add] at h3
        omega
      | face x y => exact ⟨x, y, rfl⟩
    -- the vertex is still at index `i` at time `j0`
    have hUL' : (stageN ζ j0).UL[i - 1]? = (stageN ζ k).UL[i - 1]? := by
      refine UL_range_eq hL (by omega) (fun j hj1 hj2 => ?_)
      have := not_lt.mp (not_and.mp (hmin j (by omega)) (by omega))
      omega
    have hv' : ulVtx (stageN ζ j0) i = some v := by
      rw [ulVtx_eq_of_UL (n := k) (n' := j0) (by omega) hi1 hUL']; exact hv
    have hno := not_onUpper_face hL hz hi1 hLj0 hLt hv'
    -- `v` is a created vertex
    have hvlt : v < (stageN ζ k).nv := by
      unfold ulVtx at hv
      simp only [show i ≠ 0 by omega, ite_false] at hv
      cases hc : (stageN ζ k).UL[i - 1]? with
      | none => simp [hc] at hv
      | some e =>
        have hmemUL : e ∈ (stageN ζ k).UL := List.mem_of_getElem? hc
        have hlt' : e < (stageN ζ k).E.length := (inv_stageN ζ k).wf.lt e (by simp [hmemUL])
        rw [hc] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        rw [← hv, KState.edge_of_lt _ hlt']
        exact ((inv_stageN ζ k).wf.vlt _ (List.getElem_mem _)).2
    have hvlt' : v < (stageN ζ (j0 + 1)).nv :=
      lt_of_lt_of_le hvlt (nv_stageN_mono ζ (by omega))
    have hfwd := not_onUpper_forward hvlt' hno
    -- a late stage with `B` and large `L` contains `v` on its upper boundary
    obtain ⟨n2, hB2, hK2⟩ := exists_stage_L_ge hL hinf
      (m' + 1 + ∑ j ∈ Finset.range (j0 + 2), ((ZwalkN ζ j).1).toNat)
    have hn2 : j0 + 1 ≤ n2 := by
      by_contra hlt2
      have hle : ((ZwalkN ζ n2).1).toNat ≤ ∑ j ∈ Finset.range (j0 + 2), ((ZwalkN ζ j).1).toNat :=
        Finset.single_le_sum (f := fun j => ((ZwalkN ζ j).1).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have := hL n2
      omega
    obtain ⟨e, he, -, -, hlt3, hmiss3, hleft, -⟩ := leftBdy_stage hL hB2 (t := m') (by omega)
    have : v = ((stageN ζ n2).edge e).tail := by
      rw [hm'] at hleft; exact Option.some.inj hleft
    exact hfwd n2 hn2 (Or.inl ⟨e, List.mem_of_getElem? he, Or.inl this.symm⟩)
  show sSup _ = m
  exact le_antisymm (csSup_le ⟨m, hmem⟩ hub) (le_csSup ⟨m, hub⟩ hmem)

end BipolarUniversality.Section7

end
