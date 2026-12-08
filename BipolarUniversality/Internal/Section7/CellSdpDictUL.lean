module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpDictStep

/-!
# The upper-left dictionary of the SDP upper bound: survival of the cell edges (packet S7-G2)

Let `v` be an old vertex (a vertex of the cell `M_{0,n}`), not on the upper-right list, which is the tail of
the `p`-th upper-left edge `e0` of the cell.  Follow the stages `n + s`: the edge stays at index `p` of `UL`
until the first future arrow whose tail is `v`; before that, either the index `p` survives the step, or `v` has
been removed from the tails of `UL` for ever (and then never is the tail of a future arrow).
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

theorem sdpDict_tails_inj (ζ : ℕ → Step) (N : ℕ) {i i' a a' : ℕ} (ha : (stageN ζ N).UL[i]? = some a)
    (ha' : (stageN ζ N).UL[i']? = some a')
    (h : ((stageN ζ N).edge a).tail = ((stageN ζ N).edge a').tail) : i = i' :=
  tails_inj (KState.good_stageN ζ N).acyc (stageN ζ N).UL
    (fun f hf => ⟨(inv_stageN ζ N).wf.lt f (by simp [hf]), (inv_stageN ζ N).wf.ul f hf⟩)
    (qinv_stageN ζ N).ulchain ha ha' h

/-- One step: the index `p` of `UL` survives, or `v` disappears from the tails of `UL`, or the step is the
face step whose new arrow has tail `v` and consumes `UL` down to the index `p`. -/
theorem sdpDict_step_surv (ζ : ℕ → Step) (n v p e0 : ℕ) (hv : v < (stageN ζ n).nv)
    (hvur : v ∉ KState.urV (stageN ζ n)) {N : ℕ} (hN : n ≤ N)
    (he0 : (stageN ζ N).UL[p]? = some e0) (hpv : ((stageN ζ N).edge e0).tail = v) :
    ((stageN ζ (N + 1)).UL[p]? = some e0 ∧ endId ζ (N + 1) false ≠ v) ∨
    ((∀ f ∈ (stageN ζ (N + 1)).UL, ((stageN ζ (N + 1)).edge f).tail ≠ v) ∧ endId ζ (N + 1) false ≠ v) ∨
    (∃ x y, ζ N = Step.face x y ∧ KState.fm (stageN ζ N) x = 0 ∧ KState.fj (stageN ζ N) x = p ∧
      endId ζ (N + 1) false = v) := by
  have hA := inv_stageN ζ N
  have hnvN : v < (stageN ζ N).nv := lt_of_lt_of_le hv (nv_stageN_mono ζ hN)
  have hft : KState.ft (stageN ζ N) ≠ v := by
    intro h
    apply hvur
    apply sdpDict_urV_stageN ζ hN _ hv
    rw [← h]; simp [KState.urV, KState.ft]
  have hpl : p < (stageN ζ N).UL.length := (List.getElem?_eq_some_iff.1 he0).1
  have hendid : endId ζ (N + 1) false =
      ((stageN ζ (N + 1)).edge (stageN ζ (N + 1)).active).tail := endId_false_eq' ζ (N + 1)
  cases hz : ζ N with
  | east =>
    have hS : stageN ζ (N + 1) = (stageN ζ N).step Step.east := by rw [KState.stageN_succ, hz]
    obtain ⟨e', hUL, hact, htail, hold, -⟩ := sdpDict_east_data hA
    left
    refine ⟨?_, ?_⟩
    · rw [hS, hUL, List.getElem?_append_left hpl]; exact he0
    · rw [hendid, hS, hact, htail]; exact hft
  | face x y =>
    have hS : stageN ζ (N + 1) = (stageN ζ N).step (Step.face x y) := by rw [KState.stageN_succ, hz]
    obtain ⟨hUL, hact, htail, hold, -⟩ := sdpDict_face_data (A := stageN ζ N) x y
    have hfjl : KState.fj (stageN ζ N) x < (stageN ζ N).UL.length :=
      KState.faceJ_lt x (by omega)
    have hef : (stageN ζ N).UL[KState.fj (stageN ζ N) x]? =
        some ((stageN ζ N).UL[KState.fj (stageN ζ N) x]) := List.getElem?_eq_getElem hfjl
    have hfu : KState.fu (stageN ζ N) x =
        ((stageN ζ N).edge ((stageN ζ N).UL[KState.fj (stageN ζ N) x])).tail := by
      unfold KState.fu
      rw [List.drop_eq_getElem_cons hfjl]
      rfl
    have hlamtail : endId ζ (N + 1) false =
        (if 0 < KState.fm (stageN ζ N) x then (stageN ζ N).nv else KState.fu (stageN ζ N) x) := by
      rw [hendid, hS, hact, htail]
    by_cases hpf : p < KState.fj (stageN ζ N) x
    · left
      refine ⟨?_, ?_⟩
      · rw [hS, hUL, List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take]
        simp [hpf, he0]
      · rw [hlamtail]
        split_ifs with hm
        · omega
        · rw [hfu]
          intro h
          have := sdpDict_tails_inj ζ N hef he0 (h.trans hpv.symm)
          omega
    · by_cases h3 : p = KState.fj (stageN ζ N) x ∧ KState.fm (stageN ζ N) x = 0
      · right; right
        refine ⟨x, y, rfl, h3.2, h3.1.symm, ?_⟩
        have hm0 : ¬ 0 < KState.fm (stageN ζ N) x := by omega
        rw [hlamtail]
        simp only [hm0, ↓reduceIte, hfu]
        have hee : (stageN ζ N).UL[KState.fj (stageN ζ N) x] = e0 := by
          have h1 : (stageN ζ N).UL[KState.fj (stageN ζ N) x]? = some e0 := by
            rw [← h3.1]; exact he0
          exact Option.some.inj (hef.symm.trans h1)
        rw [hee]; exact hpv
      · right; left
        have hnotv : endId ζ (N + 1) false ≠ v := by
          rw [hlamtail]
          split_ifs with hm
          · omega
          · rw [hfu]
            intro h
            have := sdpDict_tails_inj ζ N hef he0 (h.trans hpv.symm)
            exact h3 ⟨this.symm, by omega⟩
        refine ⟨?_, hnotv⟩
        intro f hf hfv
        rw [hS, hUL] at hf
        rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
          rw [List.getElem?_take] at hi
          have hi' : i < KState.fj (stageN ζ N) x := by
            by_contra hc; simp [hc] at hi
          simp only [hi', ↓reduceIte] at hi
          have hflt : f < (stageN ζ N).E.length := by
            have := (inv_stageN ζ N).wf.lt f (by simp [List.mem_of_getElem? hi])
            exact this
          rw [hS, hold f hflt] at hfv
          have := sdpDict_tails_inj ζ N hi he0 (hfv.trans hpv.symm)
          omega
        · have hf2 : f = (stageN ζ N).E.length + KState.fm (stageN ζ N) x := by simpa using hf
          rw [hS, hf2, htail] at hfv
          apply hnotv
          rw [hlamtail]; exact hfv

/-- One step when no `UL` edge has tail `v`: still none, and the new arrow does not have tail `v`. -/
theorem sdpDict_step_removed (ζ : ℕ → Step) (n v : ℕ) (hv : v < (stageN ζ n).nv)
    (hvur : v ∉ KState.urV (stageN ζ n)) {N : ℕ} (hN : n ≤ N)
    (hrem : ∀ f ∈ (stageN ζ N).UL, ((stageN ζ N).edge f).tail ≠ v) :
    (∀ f ∈ (stageN ζ (N + 1)).UL, ((stageN ζ (N + 1)).edge f).tail ≠ v) ∧
      endId ζ (N + 1) false ≠ v := by
  have hA := inv_stageN ζ N
  have hnvN : v < (stageN ζ N).nv := lt_of_lt_of_le hv (nv_stageN_mono ζ hN)
  have hft : KState.ft (stageN ζ N) ≠ v := by
    intro h
    apply hvur
    apply sdpDict_urV_stageN ζ hN _ hv
    rw [← h]; simp [KState.urV, KState.ft]
  have hendid : endId ζ (N + 1) false =
      ((stageN ζ (N + 1)).edge (stageN ζ (N + 1)).active).tail := endId_false_eq' ζ (N + 1)
  have hlt : ∀ f ∈ (stageN ζ N).UL, f < (stageN ζ N).E.length :=
    fun f hf => hA.wf.lt f (by simp [hf])
  cases hz : ζ N with
  | east =>
    have hS : stageN ζ (N + 1) = (stageN ζ N).step Step.east := by rw [KState.stageN_succ, hz]
    obtain ⟨e', hUL, hact, htail, hold, -⟩ := sdpDict_east_data hA
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hS, hUL] at hf
      rcases List.mem_append.1 hf with hf | hf
      · rw [hS, hold f (hlt f hf)]; exact hrem f hf
      · have : f = e' := by simpa using hf
        rw [hS, this, htail]; exact hft
    · rw [hendid, hS, hact, htail]; exact hft
  | face x y =>
    have hS : stageN ζ (N + 1) = (stageN ζ N).step (Step.face x y) := by rw [KState.stageN_succ, hz]
    obtain ⟨hUL, hact, htail, hold, -⟩ := sdpDict_face_data (A := stageN ζ N) x y
    have hfjl : KState.fj (stageN ζ N) x < (stageN ζ N).UL.length :=
      KState.faceJ_lt x (List.length_pos_iff.2 hA.wf.ne)
    have hfmem : (stageN ζ N).UL[KState.fj (stageN ζ N) x] ∈ (stageN ζ N).UL := List.getElem_mem hfjl
    have hfu : KState.fu (stageN ζ N) x =
        ((stageN ζ N).edge ((stageN ζ N).UL[KState.fj (stageN ζ N) x])).tail := by
      unfold KState.fu
      rw [List.drop_eq_getElem_cons hfjl]
      rfl
    have hlamne : (if 0 < KState.fm (stageN ζ N) x then (stageN ζ N).nv else KState.fu (stageN ζ N) x) ≠ v := by
      split_ifs with hm
      · omega
      · rw [hfu]; exact hrem _ hfmem
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hS, hUL] at hf
      rcases List.mem_append.1 hf with hf | hf
      · have hf' := List.mem_of_mem_take hf
        rw [hS, hold f (hlt f hf')]; exact hrem f hf'
      · have : f = (stageN ζ N).E.length + KState.fm (stageN ζ N) x := by simpa using hf
        rw [hS, this, htail]; exact hlamne
    · rw [hendid, hS, hact, htail]; exact hlamne

/-- Once no `UL` edge has tail `v`, no later arrow has tail `v`. -/
theorem sdpDict_removed_forever (ζ : ℕ → Step) (n v : ℕ) (hv : v < (stageN ζ n).nv)
    (hvur : v ∉ KState.urV (stageN ζ n)) {N : ℕ} (hN : n ≤ N)
    (hrem : ∀ f ∈ (stageN ζ N).UL, ((stageN ζ N).edge f).tail ≠ v) :
    ∀ T : ℕ, endId ζ (N + T + 1) false ≠ v := by
  have key : ∀ T : ℕ, ∀ f ∈ (stageN ζ (N + T)).UL, ((stageN ζ (N + T)).edge f).tail ≠ v := by
    intro T
    induction T with
    | zero => exact hrem
    | succ T ih => exact (sdpDict_step_removed ζ n v hv hvur (by omega) ih).1
  intro T
  exact (sdpDict_step_removed ζ n v hv hvur (by omega) (key T)).2


theorem sdpDict_surv (ζ : ℕ → Step) (n v p e0 t' : ℕ) (hv : v < (stageN ζ n).nv)
    (hvur : v ∉ KState.urV (stageN ζ n)) (he0 : (stageN ζ n).UL[p]? = some e0)
    (hpv : ((stageN ζ n).edge e0).tail = v) (hmin : endId ζ (n + t') false = v)
    (hfirst : ∀ i, 0 < i → i < t' → endId ζ (n + i) false ≠ v) :
    ∀ s, s < t' → (stageN ζ (n + s)).UL[p]? = some e0 := by
  have hlt : e0 < (stageN ζ n).E.length :=
    (inv_stageN ζ n).wf.lt e0 (by simp [List.mem_of_getElem? he0])
  intro s
  induction s with
  | zero => intro _; simpa using he0
  | succ s ih =>
    intro hs
    have hsurv := ih (by omega)
    have htail : ((stageN ζ (n + s)).edge e0).tail = v := by
      rw [(stageN_edge_old ζ (Nat.le_add_right n s) hlt).2.1]; exact hpv
    rcases sdpDict_step_surv ζ n v p e0 hv hvur (Nat.le_add_right n s) hsurv htail with
      ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨x, y, -, -, -, h3⟩
    · exact h1
    · exfalso
      have := sdpDict_removed_forever ζ n v hv hvur (N := n + s + 1) (by omega) h2 (t' - s - 2)
      apply this
      rw [← hmin]; congr 1; omega
    · exact absurd h3 (hfirst (s + 1) (by omega) hs)

theorem sdpDict_ul_record (ζ : ℕ → Step) (n v p e0 t' : ℕ) (hv : v < (stageN ζ n).nv)
    (hvur : v ∉ KState.urV (stageN ζ n)) (he0 : (stageN ζ n).UL[p]? = some e0)
    (hpL : p + 1 < (stageN ζ n).UL.length)
    (hpv : ((stageN ζ n).edge e0).tail = v) (ht' : 0 < t') (hmin : endId ζ (n + t') false = v)
    (hfirst : ∀ i, 0 < i → i < t' → endId ζ (n + i) false ≠ v) :
    (∀ i, i < t' → Lw1 ζ (n + t') < Lw1 ζ (n + i)) ∧ walkMin (Lw1 ζ) n ≤ Lw1 ζ (n + t') := by
  have hsurv := sdpDict_surv ζ n v p e0 t' hv hvur he0 hpv hmin hfirst
  have hlt : e0 < (stageN ζ n).E.length :=
    (inv_stageN ζ n).wf.lt e0 (by simp [List.mem_of_getElem? he0])
  obtain ⟨N, hNdef⟩ : ∃ N, N = n + (t' - 1) := ⟨_, rfl⟩
  have hN1 : N + 1 = n + t' := by omega
  have hsN := hsurv (t' - 1) (by omega)
  rw [← hNdef] at hsN
  have htailN : ((stageN ζ N).edge e0).tail = v := by
    rw [hNdef, (stageN_edge_old ζ (Nat.le_add_right n (t' - 1)) hlt).2.1]; exact hpv
  obtain ⟨x, y, hz, hfm, hfj, -⟩ : ∃ x y, ζ N = Step.face x y ∧ KState.fm (stageN ζ N) x = 0 ∧
      KState.fj (stageN ζ N) x = p ∧ endId ζ (N + 1) false = v := by
    rcases sdpDict_step_surv ζ n v p e0 hv hvur (by omega : n ≤ N) hsN htailN with
      ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact absurd (by rw [hN1]; exact hmin) h
    · exact absurd (by rw [hN1]; exact hmin) h
    · exact h
  -- the lengths of `UL`
  have hfinal : (stageN ζ (n + t')).UL.length = p + 1 := by
    have hS : stageN ζ (N + 1) = (stageN ζ N).step (Step.face x y) := by rw [KState.stageN_succ, hz]
    obtain ⟨hUL, -⟩ := sdpDict_face_data (A := stageN ζ N) x y
    rw [← hN1, hS, hUL]
    have hpl : p < (stageN ζ N).UL.length := (List.getElem?_eq_some_iff.1 hsN).1
    simp only [List.length_append, List.length_take, List.length_singleton, hfj]
    omega
  have hlenQ : ∀ i, ((stageN ζ (n + i)).UL.length : ℤ) =
      Lw1 ζ (n + i) - walkMin (Lw1 ζ) (n + i) + 1 := fun i => UL_length_eq ζ (n + i)
  -- all earlier stages have `UL` of length at least `p + 2`
  have hbig : ∀ i, i < t' → p + 2 ≤ (stageN ζ (n + i)).UL.length := by
    intro i hi
    have hsi := hsurv i hi
    have hpl : p < (stageN ζ (n + i)).UL.length := (List.getElem?_eq_some_iff.1 hsi).1
    by_contra hc
    have hlen : (stageN ζ (n + i)).UL.length = p + 1 := by omega
    have hlast : (stageN ζ (n + i)).active = e0 := by
      apply active_eq
      rw [List.getLast?_eq_getElem?, hlen]
      simpa using hsi
    have htl : ((stageN ζ (n + i)).edge e0).tail = v := by
      rw [(stageN_edge_old ζ (Nat.le_add_right n i) hlt).2.1]; exact hpv
    have hend : endId ζ (n + i) false = v := by
      rw [endId_false_eq', hlast]; exact htl
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.add_zero] at hlen
      omega
    · exact hfirst i hi0 hi hend
  have hwmono : ∀ a b : ℕ, a ≤ b → walkMin (Lw1 ζ) b ≤ walkMin (Lw1 ζ) a := by
    intro a b hab
    obtain ⟨j, hj, hjeq⟩ := walkMin_attained (Lw1 ζ) a
    rw [hjeq]
    exact BipolarUniversality.Section7.walkMin_le (Lw1 ζ) (le_trans hj hab)
  have hF := hlenQ t'
  rw [hfinal] at hF
  refine ⟨fun i hi => ?_, ?_⟩
  · have h1 := hlenQ i
    have h2 := hbig i hi
    have h3 := hwmono (n + i) (n + t') (by omega)
    omega
  · -- the range: `Lw1 (n + t') ≥ walkMin n`
    have hxk : (Lw1 ζ (n + t')) = Lw1 ζ N - x := by
      have := bdy_ZwalkN_succ ζ N
      rw [hN1, hz] at this
      simp only [Lw1, this, Step.vec, Prod.fst_add]
      ring
    have hlenN := hlenQ (t' - 1)
    rw [← hNdef] at hlenN
    have hxle : x + 1 ≤ (stageN ζ N).UL.length := by
      unfold KState.fm KState.faceM at hfm
      have hpl : p < (stageN ζ N).UL.length := (List.getElem?_eq_some_iff.1 hsN).1
      omega
    obtain ⟨j, hj, hjeq⟩ := walkMin_attained (Lw1 ζ) N
    have hnN : n ≤ N := by omega
    have hWN : walkMin (Lw1 ζ) N ≤ Lw1 ζ (n + t') := by
      rw [hxk]; omega
    by_cases hjn : j ≤ n
    · have := BipolarUniversality.Section7.walkMin_le (Lw1 ζ) hjn
      have h2 : walkMin (Lw1 ζ) N = Lw1 ζ j := hjeq
      omega
    · exfalso
      have hrec : Lw1 ζ (n + t') < Lw1 ζ (n + (j - n)) := by
        have h1 := hlenQ (j - n)
        have h2 := hbig (j - n) (by omega)
        have h3 := hwmono (n + (j - n)) (n + t') (by omega)
        have h4 : n + (j - n) = j := by omega
        rw [h4] at h1 h2 h3 ⊢
        omega
      have h4 : n + (j - n) = j := by omega
      rw [h4] at hrec
      omega

end BipolarUniversality.Section7
