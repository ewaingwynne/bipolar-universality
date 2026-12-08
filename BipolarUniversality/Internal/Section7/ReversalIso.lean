module

public import BipolarUniversality.Internal.Section7.ReversalBridge
public import BipolarUniversality.Frozen.Defs.StageVtx
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge

/-!
# Reversal, the vertex, boundary and arrow correspondence (packet S7-R, part 4)

`RevIso s s'` says that `s'` is the arrow-reversed copy of `s`. `revIso_runSteps` shows it for
`s = runSteps l`, `s' = runSteps (revW l)`.
-/

@[expose] public section

namespace BipolarUniversality.Section7.Reversal

open BipolarBusemann

/-- The vertex name `u` occurs in a record of the list. -/
def occ (u : VN) (L : List Rec) : Prop := ∃ r ∈ L, r.1 = u ∨ r.2 = u

theorem occ_map_rl (ρ : VN ≃ VN) (u : VN) (L : List Rec) :
    occ (ρ u) (L.map (rl ρ)) ↔ occ u L := by
  simp only [occ, List.mem_map, rl, exists_exists_and_eq_and, EmbeddingLike.apply_eq_iff_eq]

theorem occ_rev_map (u : VN) (L : List Rec) :
    occ u.swap (L.reverse.map revRec) ↔ occ u L := by
  simp only [occ, List.mem_map, List.mem_reverse, exists_exists_and_eq_and, revRec]
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact ⟨r, hr, Or.inr ((Sum.swap_leftInverse.injective (by simpa using h)))⟩
    · exact ⟨r, hr, Or.inl ((Sum.swap_leftInverse.injective (by simpa using h)))⟩
  · rintro ⟨r, hr, h | h⟩
    · exact ⟨r, hr, Or.inr (by simp [h])⟩
    · exact ⟨r, hr, Or.inl (by simp [h])⟩

theorem occ_append (u : VN) (A B : List Rec) : occ u (A ++ B) ↔ occ u A ∨ occ u B := by
  simp only [occ, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, Or.inl hr, h⟩
    · exact ⟨r, Or.inr hr, h⟩

/-- From a relabelling of `toMS s'` to `Rv (toMS s)` we get a bijection of the vertex sets. -/
theorem exists_vtx_equiv {nv nv' : ℕ} {ρ : VN ≃ VN}
    (hcb : ∀ i, ρ (Sum.inl (nv' + i)) = Sum.inl i)
    (hcf : ∀ i, ρ (Sum.inr i) = Sum.inr (nv + i)) :
    ∃ g : {j : ℕ // j < nv'} ≃ {k : ℕ // k < nv}, ∀ j, ρ (Sum.inl j.1) = Sum.inr (g j).1 := by
  have hA : ∀ j < nv', ∃ k < nv, ρ (Sum.inl j) = Sum.inr k := by
    intro j hj
    rcases hρ : ρ (Sum.inl j) with i | m
    · exfalso
      have h1 := hcb i
      rw [← hρ] at h1
      have := ρ.injective h1
      simp only [Sum.inl.injEq] at this
      omega
    · refine ⟨m, ?_, rfl⟩
      by_contra hm
      obtain ⟨i, rfl⟩ : ∃ i, m = nv + i := ⟨m - nv, by omega⟩
      have h1 := hcf i
      rw [← hρ] at h1
      have := ρ.injective h1
      simp at this
  have hB : ∀ k < nv, ∃ j < nv', ρ (Sum.inl j) = Sum.inr k := by
    intro k hk
    rcases hu : ρ.symm (Sum.inr k) with j | i
    · refine ⟨j, ?_, by rw [← hu]; simp⟩
      by_contra hj
      obtain ⟨i, rfl⟩ : ∃ i, j = nv' + i := ⟨j - nv', by omega⟩
      have h1 := hcb i
      rw [← hu, Equiv.apply_symm_apply] at h1
      simp at h1
    · exfalso
      have h1 := hcf i
      have h2 : ρ (Sum.inr i) = Sum.inr k := by rw [← hu]; simp
      rw [h1] at h2
      simp only [Sum.inr.injEq] at h2
      omega
  choose! f hf1 hf2 using hA
  choose! f' hf1' hf2' using hB
  refine ⟨⟨fun j => ⟨f j.1 , hf1 j.1 j.2⟩, fun k => ⟨f' k.1, hf1' k.1 k.2⟩, ?_, ?_⟩, fun j => hf2 j.1 j.2⟩
  · intro j
    apply Subtype.ext
    have := hf2 j.1 j.2
    have h3 := hf2' (f j.1) (hf1 j.1 j.2)
    simp only
    exact Sum.inl.inj (ρ.injective (h3.trans this.symm))
  · intro k
    apply Subtype.ext
    have h3 := hf2' k.1 k.2
    have h4 := hf2 (f' k.1) (hf1' k.1 k.2)
    simp only
    rw [h3] at h4
    exact (Sum.inr.inj h4).symm

theorem count_presQ (s : KState) (x y : ℕ) :
    Multiset.count (Sum.inl x, Sum.inl y) (presQ s) =
      Nat.card {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
        (s.edge e).tail = x ∧ (s.edge e).head = y} := by
  unfold presQ
  rw [Multiset.count_sum']
  have h1 : ∀ e ∈ Finset.range s.E.length,
      Multiset.count ((Sum.inl x, Sum.inl y) : Rec)
        (if (s.edge e).missing = false then ({recOf s e} : Multiset Rec) else 0) =
      if ((s.edge e).missing = false ∧ (s.edge e).tail = x ∧ (s.edge e).head = y) then 1 else 0 := by
    intro e _
    by_cases hm : (s.edge e).missing = false
    · simp only [hm, ite_true, Multiset.count_singleton, recOf, true_and]
      by_cases h : (s.edge e).tail = x ∧ (s.edge e).head = y
      · simp [h]
      · rw [if_neg, if_neg h]
        intro h'
        apply h
        simpa [Prod.mk.injEq] using h'.symm
    · simp [hm]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have : Nat.card {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
        (s.edge e).tail = x ∧ (s.edge e).head = y} =
      Nat.card {e : ℕ // e ∈ (Finset.range s.E.length).filter
        (fun e => (s.edge e).missing = false ∧ (s.edge e).tail = x ∧ (s.edge e).head = y)} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro e
    simp
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp

theorem mem_presQ (s : KState) (r : Rec) :
    r ∈ presQ s ↔ ∃ e < s.E.length, (s.edge e).missing = false ∧ recOf s e = r := by
  unfold presQ
  rw [Multiset.mem_sum]
  constructor
  · rintro ⟨e, he, hr⟩
    by_cases hm : (s.edge e).missing = false
    · simp only [hm, ite_true, Multiset.mem_singleton] at hr
      exact ⟨e, Finset.mem_range.mp he, hm, hr.symm⟩
    · simp [hm] at hr
  · rintro ⟨e, he, hm, rfl⟩
    exact ⟨e, Finset.mem_range.mpr he, by simp [hm]⟩

theorem revRec_injective : Function.Injective revRec := by
  intro a b h
  have := congrArg revRec h
  rwa [revRec_revRec, revRec_revRec] at this

theorem Qout_transfer {Q Q' : Multiset Rec} {ρ : VN ≃ VN} {j k : ℕ}
    (hQ : Q.map revRec = Q'.map (rl ρ)) (hj : ρ (Sum.inl j) = Sum.inr k) :
    (∃ r ∈ Q, r.1 = Sum.inl k) ↔ ∃ r' ∈ Q', r'.2 = Sum.inl j := by
  constructor
  · rintro ⟨r, hr, h1⟩
    have : revRec r ∈ Q'.map (rl ρ) := by
      rw [← hQ]; exact Multiset.mem_map_of_mem _ hr
    obtain ⟨r', hr', he⟩ := Multiset.mem_map.mp this
    refine ⟨r', hr', ?_⟩
    have h2 : ρ r'.2 = Sum.inr k := by
      have := congrArg Prod.snd he
      simp only [rl, revRec, h1] at this
      simpa using this
    apply ρ.injective
    rw [h2, hj]
  · rintro ⟨r', hr', h1⟩
    have : rl ρ r' ∈ Q.map revRec := by
      rw [hQ]; exact Multiset.mem_map_of_mem _ hr'
    obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp this
    refine ⟨r, hr, ?_⟩
    have h2 := congrArg Prod.snd he
    simp only [rl, revRec, h1, hj] at h2
    have h3 : r.1.swap = Sum.inr k := h2
    rcases hr1 : r.1 with a | a
    · rw [hr1] at h3; simpa using h3
    · rw [hr1] at h3; simp at h3

theorem Qin_transfer {Q Q' : Multiset Rec} {ρ : VN ≃ VN} {j k : ℕ}
    (hQ : Q.map revRec = Q'.map (rl ρ)) (hj : ρ (Sum.inl j) = Sum.inr k) :
    (∃ r ∈ Q, r.2 = Sum.inl k) ↔ ∃ r' ∈ Q', r'.1 = Sum.inl j := by
  constructor
  · rintro ⟨r, hr, h1⟩
    have : revRec r ∈ Q'.map (rl ρ) := by
      rw [← hQ]; exact Multiset.mem_map_of_mem _ hr
    obtain ⟨r', hr', he⟩ := Multiset.mem_map.mp this
    refine ⟨r', hr', ?_⟩
    have h2 : ρ r'.1 = Sum.inr k := by
      have := congrArg Prod.fst he
      simp only [rl, revRec, h1] at this
      simpa using this
    apply ρ.injective
    rw [h2, hj]
  · rintro ⟨r', hr', h1⟩
    have : rl ρ r' ∈ Q.map revRec := by
      rw [hQ]; exact Multiset.mem_map_of_mem _ hr'
    obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp this
    refine ⟨r, hr, ?_⟩
    have h2 := congrArg Prod.fst he
    simp only [rl, revRec, h1, hj] at h2
    have h3 : r.2.swap = Sum.inr k := h2
    rcases hr1 : r.2 with a | a
    · rw [hr1] at h3; simpa using h3
    · rw [hr1] at h3; simp at h3

theorem count_transfer {Q Q' : Multiset Rec} {ρ : VN ≃ VN} {i j x y : ℕ}
    (hQ : Q.map revRec = Q'.map (rl ρ)) (hi : ρ (Sum.inl i) = Sum.inr x)
    (hj : ρ (Sum.inl j) = Sum.inr y) :
    Multiset.count ((Sum.inl x, Sum.inl y) : Rec) Q = Multiset.count ((Sum.inl j, Sum.inl i) : Rec) Q' := by
  have h1 := Multiset.count_map_eq_count' revRec Q revRec_injective ((Sum.inl x, Sum.inl y) : Rec)
  have h2 := Multiset.count_map_eq_count' (rl ρ) Q' (fun a b h => by
    simp only [rl, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2) ((Sum.inl j, Sum.inl i) : Rec)
  rw [← h1, hQ]
  have : revRec ((Sum.inl x, Sum.inl y) : Rec) = rl ρ ((Sum.inl j, Sum.inl i) : Rec) := by
    simp [revRec, rl, hi, hj]
  rw [this, h2]

instance finite_hom (s : KState) (x y : StageVtx s) : Finite (x ⟶ y) :=
  Finite.of_injective (fun a : x ⟶ y => (⟨a.1, a.2.1⟩ : Fin s.E.length))
    (fun a b h => Subtype.ext (by simpa using congrArg Fin.val h))

theorem backEast_LR_head {s : MS} {r : Rec} (h : s.LR.head? = some r) :
    (backEast s).LR.head? = some r := by
  unfold backEast
  rcases hUR : s.UR with _ | ⟨a, UR'⟩
  · obtain ⟨b, t, hb⟩ : ∃ b t, s.LR = b :: t := by
      cases hl : s.LR with
      | nil => simp [hl] at h
      | cons b t => exact ⟨b, t, rfl⟩
    simp [hb] at h ⊢
    exact h
  · simpa using h

theorem back_LR_head {s : MS} {r : Rec} (h : s.LR.head? = some r) (t : Step) :
    (back t s).LR.head? = some r := by
  cases t with
  | east => exact backEast_LR_head h
  | face x y => simpa [back, backFace] using h

theorem backRun_LR_head {r : Rec} (l : List Step) : ∀ {s : MS}, s.LR.head? = some r →
    (backRun s l).LR.head? = some r := by
  induction l with
  | nil => intro s h; exact h
  | cons t l ih => intro s h; exact ih (back_LR_head h t)

theorem toMS_LR_head (l : List Step) :
    (toMS (runSteps l)).LR.head? = some ((Sum.inl 0, Sum.inl 1) : Rec) := by
  rw [toMS_runSteps]
  exact backRun_LR_head l (by simp [initMS])

theorem occ_transfer {L L' : List Rec} {ρ : VN ≃ VN} {j k : ℕ}
    (hj : ρ (Sum.inl j) = Sum.inr k) (hL : L.reverse.map revRec = L'.map (rl ρ)) :
    occ (Sum.inl k) L ↔ occ (Sum.inl j) L' := by
  rw [← occ_rev_map (Sum.inl k) L, hL]
  show occ (Sum.inr k) _ ↔ _
  rw [← hj, occ_map_rl]

theorem isLower_iff_occ (s : KState) (k : ℕ) :
    IsLowerBdyVtx s k ↔ occ (Sum.inl k) ((toMS s).LL ++ (toMS s).LR) := by
  simp only [IsLowerBdyVtx, occ, toMS, ← List.map_append, List.mem_map, recOf,
    exists_exists_and_eq_and, Sum.inl.injEq]

theorem isUpper_iff_occ (s : KState) (k : ℕ) :
    IsUpperBdyVtx s k ↔ occ (Sum.inl k) ((toMS s).UL ++ (toMS s).UR) := by
  simp only [IsUpperBdyVtx, occ, toMS, ← List.map_append, List.mem_map, recOf,
    exists_exists_and_eq_and, Sum.inl.injEq]

theorem hasOut_iff_presQ (s : KState) (k : ℕ) :
    HasOutEdge s k ↔ ∃ r ∈ presQ s, r.1 = Sum.inl k := by
  simp only [HasOutEdge, mem_presQ]
  constructor
  · rintro ⟨e, he, hm, ht⟩
    exact ⟨recOf s e, ⟨e, he, hm, rfl⟩, by simp [recOf, ht]⟩
  · rintro ⟨r, ⟨e, he, hm, rfl⟩, h⟩
    exact ⟨e, he, hm, by simpa [recOf] using h⟩

theorem hasIn_iff_presQ (s : KState) (k : ℕ) :
    HasInEdge s k ↔ ∃ r ∈ presQ s, r.2 = Sum.inl k := by
  simp only [HasInEdge, mem_presQ]
  constructor
  · rintro ⟨e, he, hm, ht⟩
    exact ⟨recOf s e, ⟨e, he, hm, rfl⟩, by simp [recOf, ht]⟩
  · rintro ⟨r, ⟨e, he, hm, rfl⟩, h⟩
    exact ⟨e, he, hm, by simpa [recOf] using h⟩

theorem getLast?_active {s : KState} (h : KState.Inv s) : s.UL.getLast? = some s.active := by
  have hne := h.wf.ne
  unfold KState.active
  rcases hl : s.UL.getLast? with _ | a
  · exact absurd (List.getLast?_eq_none_iff.mp hl) hne
  · rfl

/-- The root edge of the reversed run is the reversal of the active edge, and conversely. -/
theorem root_rels {s s' : KState} (hI : KState.Inv s) (hI' : KState.Inv s') {ρ : VN ≃ VN}
    (h : Sim ρ (toMS s') (Rv (toMS s)))
    (hLR : (toMS s).LR.head? = some ((Sum.inl 0, Sum.inl 1) : Rec))
    (hLR' : (toMS s').LR.head? = some ((Sum.inl 0, Sum.inl 1) : Rec)) :
    (ρ (Sum.inl 0) = Sum.inr (s.edge s.active).head ∧ ρ (Sum.inl 1) = Sum.inr (s.edge s.active).tail) ∧
    (ρ (Sum.inl (s'.edge s'.active).tail) = Sum.inr 1 ∧
      ρ (Sum.inl (s'.edge s'.active).head) = Sum.inr 0) := by
  constructor
  · have h1 := congrArg List.head? h.LR
    have e1 : (Rv (toMS s)).LR.head? = some (revRec (recOf s s.active)) := by
      simp only [Rv, toMS, List.head?_map, ← List.map_reverse]
      rw [List.head?_reverse, getLast?_active hI]
      rfl
    have e2 : (List.map (rl ρ) (toMS s').LR).head? = some (rl ρ ((Sum.inl 0, Sum.inl 1) : Rec)) := by
      rw [List.head?_map, hLR']; rfl
    rw [e1, e2] at h1
    have h2 := Option.some.inj h1
    simp only [rl, revRec, recOf, Prod.mk.injEq] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  · have h1 := congrArg List.getLast? h.UL
    have e1 : (Rv (toMS s)).UL.getLast? = some (revRec ((Sum.inl 0, Sum.inl 1) : Rec)) := by
      simp only [Rv, List.getLast?_map, List.getLast?_reverse, hLR]
      rfl
    have e2 : (List.map (rl ρ) (toMS s').UL).getLast? = some (rl ρ (recOf s' s'.active)) := by
      simp only [toMS, List.getLast?_map, getLast?_active hI']
      rfl
    rw [e1, e2] at h1
    have h2 := Option.some.inj h1
    simp only [rl, revRec, recOf, Prod.mk.injEq] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩

/-- `s'` is the arrow-reversed copy of `s`: a bijection of the vertex sets reversing all arrows (with
multiplicity), exchanging the lower and upper boundary vertices and the vertices with outgoing and
incoming present edges, and matching the root edges. -/
structure RevIso (s s' : KState) where
  /-- The bijection of the vertex sets. -/
  e : StageVtx s ≃ StageVtx s'
  /-- Arrows are reversed, with multiplicity. -/
  hom : ∀ x y : StageVtx s, Nonempty (Quiver.Hom x y ≃ Quiver.Hom (e y) (e x))
  lower : ∀ v : StageVtx s, IsLowerBdyVtx s v.1 ↔ IsUpperBdyVtx s' (e v).1
  upper : ∀ v : StageVtx s, IsUpperBdyVtx s v.1 ↔ IsLowerBdyVtx s' (e v).1
  hasOut : ∀ v : StageVtx s, HasOutEdge s v.1 ↔ HasInEdge s' (e v).1
  hasIn : ∀ v : StageVtx s, HasInEdge s v.1 ↔ HasOutEdge s' (e v).1
  root_head : ∀ v : StageVtx s, v.1 = (s.edge s.active).head → (e v).1 = 0
  root_tail : ∀ v : StageVtx s, v.1 = (s.edge s.active).tail → (e v).1 = 1
  root'_head : ∀ v : StageVtx s, v.1 = 0 → (e v).1 = (s'.edge s'.active).head
  root'_tail : ∀ v : StageVtx s, v.1 = 1 → (e v).1 = (s'.edge s'.active).tail

theorem revIso_runSteps (l : List Step) : Nonempty (RevIso (runSteps l) (runSteps (revW l))) := by
  set s := runSteps l with hs
  set s' := runSteps (revW l) with hs'
  obtain ⟨ρ, h⟩ := toMS_runSteps_rev l
  have hcb : ∀ i, ρ (Sum.inl (s'.nv + i)) = Sum.inl i := by
    intro i; simpa [toMS, Rv] using h.cb i
  have hcf : ∀ i, ρ (Sum.inr i) = Sum.inr (s.nv + i) := by
    intro i; simpa [toMS, Rv] using h.cf i
  obtain ⟨g, hg⟩ := exists_vtx_equiv hcb hcf
  let e : StageVtx s ≃ StageVtx s' := g.symm
  have he : ∀ v : StageVtx s, ρ (Sum.inl (e v).1) = Sum.inr v.1 := by
    intro v
    have := hg (g.symm v)
    have e1 : (g (g.symm v)).1 = v.1 := congrArg Subtype.val (g.apply_symm_apply v)
    rw [e1] at this
    exact this
  have hQ : (toMS s).Q.map revRec = (toMS s').Q.map (rl ρ) := by
    have := h.Q
    simpa [Rv] using this
  refine ⟨⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y
    have hc : Nat.card (Quiver.Hom x y) = Nat.card (Quiver.Hom (e y) (e x)) := by
      have h1 : Nat.card (Quiver.Hom x y) =
          Multiset.count ((Sum.inl x.1, Sum.inl y.1) : Rec) (presQ s) := (count_presQ s x.1 y.1).symm
      have h2 : Nat.card (Quiver.Hom (e y) (e x)) =
          Multiset.count ((Sum.inl (e y).1, Sum.inl (e x).1) : Rec) (presQ s') :=
        (count_presQ s' _ _).symm
      rw [h1, h2]
      exact count_transfer hQ (he x) (he y)
    exact Finite.card_eq.mp hc
  · intro v
    rw [isLower_iff_occ, isUpper_iff_occ]
    apply occ_transfer (he v)
    simp only [List.reverse_append, List.map_append]
    exact congrArg₂ (· ++ ·) h.UL h.UR
  · intro v
    rw [isLower_iff_occ, isUpper_iff_occ]
    apply occ_transfer (he v)
    simp only [List.reverse_append, List.map_append]
    exact congrArg₂ (· ++ ·) h.LL h.LR
  · intro v
    rw [hasOut_iff_presQ, hasIn_iff_presQ]
    exact Qout_transfer hQ (he v)
  · intro v
    rw [hasOut_iff_presQ, hasIn_iff_presQ]
    exact Qin_transfer hQ (he v)
  · intro v hv
    have := (root_rels (KState.inv_runSteps l) (KState.inv_runSteps (revW l)) h (toMS_LR_head l) (toMS_LR_head (revW l))).1.1
    apply Sum.inl.inj (ρ.injective _)
    rw [he v, this, hv]
  · intro v hv
    have := (root_rels (KState.inv_runSteps l) (KState.inv_runSteps (revW l)) h (toMS_LR_head l) (toMS_LR_head (revW l))).1.2
    apply Sum.inl.inj (ρ.injective _)
    rw [he v, this, hv]
  · intro v hv
    have := (root_rels (KState.inv_runSteps l) (KState.inv_runSteps (revW l)) h (toMS_LR_head l) (toMS_LR_head (revW l))).2.2
    apply Sum.inl.inj (ρ.injective _)
    rw [he v, this, hv]
  · intro v hv
    have := (root_rels (KState.inv_runSteps l) (KState.inv_runSteps (revW l)) h (toMS_LR_head l) (toMS_LR_head (revW l))).2.1
    apply Sum.inl.inj (ρ.injective _)
    rw [he v, this, hv]

end BipolarUniversality.Section7.Reversal
