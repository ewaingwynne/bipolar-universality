module

public import Mathlib
public import BipolarUniversality.Internal.Section7.PlanarSepAbs
public import BipolarBusemann.Internal.Quadrant.QInv

/-!
# Planar separation along the upper boundary of a KMSW state: the one-step invariant (packet S7-P)

For a KMSW state `s`, `upV s` is the list of vertices of the upper boundary `UL ++ UR`, read from the source
(`tailsV s` = the tails of the `UL` edges, then the terminal vertex `ft s` of the active edge, then the heads
of the `UR` edges).  `PAdj s` is the (symmetric) adjacency relation of present edges.  `SepInv s` says that
`upV s` has no repetition, consists of vertices of `s`, and has the separation property `Sep (PAdj s) (upV s)`.

`SepInv` holds for `KState.init` and is preserved by `stepEast` and `stepFace` (`SepInv.step`): each step adds
one present edge between two consecutive vertices of the new boundary list, and replaces a block of the list by a
block of new isolated vertices (`sep_transfer`, `sep_addEdge`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7.PlanarSep

open BipolarBusemann BipolarBusemann.KState

/-- The tails of the upper-left edges. -/
def tailsV (s : KState) : List ℕ := s.UL.map fun e => (s.edge e).tail

/-- The vertices of the upper boundary `UL ++ UR`, from the source. -/
def upV (s : KState) : List ℕ :=
  tailsV s ++ [KState.ft s] ++ s.UR.map fun e => (s.edge e).head

/-- Adjacency of present edges of a state (symmetric). -/
def PAdj (s : KState) (u v : ℕ) : Prop :=
  ∃ e, e < s.E.length ∧ (s.edge e).missing = false ∧
    ((s.edge e).tail = u ∧ (s.edge e).head = v ∨ (s.edge e).tail = v ∧ (s.edge e).head = u)

/-- The one-step invariant: no repetition, vertices of the state, and the separation property. -/
structure SepInv (s : KState) : Prop where
  nodup : (upV s).Nodup
  lt : ∀ v ∈ upV s, v < s.nv
  sep : Sep (PAdj s) (upV s)

theorem PAdj.symm {s : KState} {u v : ℕ} (h : PAdj s u v) : PAdj s v u := by
  obtain ⟨e, he, hm, h | h⟩ := h
  · exact ⟨e, he, hm, Or.inr h⟩
  · exact ⟨e, he, hm, Or.inl h⟩

theorem PAdj.lt {s : KState} (hw : WfP s) {u v : ℕ} (h : PAdj s u v) : u < s.nv ∧ v < s.nv := by
  obtain ⟨e, he, -, h | h⟩ := h
  · have := hw.edge_lt he
    omega
  · have := hw.edge_lt he
    omega

theorem getElem?_pair (X Y : List ℕ) (a b : ℕ) :
    (X ++ a :: b :: Y)[X.length]? = some a ∧ (X ++ a :: b :: Y)[X.length + 1]? = some b := by
  constructor
  · rw [List.getElem?_append_right (le_refl _)]; simp
  · rw [List.getElem?_append_right (by omega)]
    simp

/-- The core step lemma: the new boundary list is obtained from the old one by replacing a block `M` by a
block `V` of fresh (isolated) vertices, and the new relation by adding one edge between two consecutive
vertices of the new list. -/
theorem SepInv.of_insert {s s' : KState} (hw : WfP s) (hs : SepInv s) {A M V B X Y : List ℕ} {lt lh : ℕ}
    (hL : upV s = A ++ M ++ B) (hL' : upV s' = A ++ V ++ B) (hX : upV s' = X ++ lt :: lh :: Y)
    (hVn : V.Nodup) (hVge : ∀ v ∈ V, s.nv ≤ v) (hVlt : ∀ v ∈ V, v < s'.nv) (hnv : s.nv ≤ s'.nv)
    (hadj : ∀ u v, PAdj s' u v → PAdj s u v ∨ (u = lt ∧ v = lh) ∨ (u = lh ∧ v = lt)) :
    SepInv s' := by
  have hnd : (upV s').Nodup := by
    rw [hL']
    refine nodup_ins (M := M) (hL ▸ hs.nodup) hVn fun v hv w hw' => ?_
    have := hs.lt w (by rw [hL]; exact hw')
    have := hVge v hv
    omega
  have hiso : ∀ v ∈ V, ∀ w, ¬ PAdj s v w := fun v hv w h => by
    have := (h.lt hw).1
    have := hVge v hv
    omega
  have hsym : ∀ u v, PAdj s u v → PAdj s v u := fun _ _ h => h.symm
  have h1 : Sep (PAdj s) (upV s') := sep_transfer hsym hL hL' hnd hiso hs.sep
  have h2 := sep_addEdge (x := lt) (y := lh) (t := X.length) hsym
    (Or.inl (by rw [hX]; exact getElem?_pair X Y lt lh)) h1
  refine ⟨hnd, fun v hv => ?_, Sep.mono (fun u v h => hadj u v h) h2⟩
  rw [hL'] at hv
  simp only [List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · have := hs.lt v (by rw [hL]; simp [hv])
    omega
  · exact hVlt v hv
  · have := hs.lt v (by rw [hL]; simp [hv])
    omega

theorem SepInv.init : SepInv KState.init := by
  have hup : upV KState.init = [0, 1] := by
    simp [upV, tailsV, KState.init, KState.ft, KState.active, KState.edge]
  refine ⟨by rw [hup]; decide, fun v hv => by rw [hup] at hv; simp [KState.init] at hv ⊢; omega, ?_⟩
  intro K1 K2 _ _ _ hcr
  obtain ⟨i, l, j, k, hij, hjl, _, q1, q2, u, w, _, hq2, _⟩ := hcr
  rw [hup] at hq2
  have := (List.getElem?_eq_some_iff.1 hq2).1
  simp at this
  omega

theorem SepInv.east_cons {s : KState} (h : KState.Inv s) (hs : SepInv s) {e : ℕ} {UR' : List ℕ}
    (hUR : s.UR = e :: UR') : SepInv s.stepEast := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_cons_fields s e UR' hUR
  have ed : ∀ f, (s.stepEast.edge f).tail = (s.edge f).tail ∧
      (s.stepEast.edge f).head = (s.edge f).head := by
    intro f
    rw [KState.edge_of_E_eq s s.stepEast hE f]
    by_cases h1 : e = f
    · subst h1; split_ifs <;> simp
    · simp [h1]
  have hact : s.stepEast.active = e := by simp [KState.active, hUL]
  have hft : KState.ft s.stepEast = (s.edge e).head := by simp [KState.ft, hact, (ed e).2]
  have hfirst := BipolarBusemann.Internal.Quadrant.Inv.ur_first h hUR
  have hup' : upV s.stepEast = tailsV s ++ (s.edge e).tail :: (s.edge e).head ::
      UR'.map (fun g => (s.edge g).head) := by
    simp [upV, tailsV, hUL, hUR', hft, (ed _).1, (ed _).2]
  have hup : upV s = upV s.stepEast := by
    rw [hup']
    simp [upV, hUR, KState.ft, hfirst]
  refine SepInv.of_insert (A := upV s) (M := []) (V := []) (B := []) (X := tailsV s)
    (Y := UR'.map (fun g => (s.edge g).head)) (lt := (s.edge e).tail) (lh := (s.edge e).head)
    h.wf hs (by simp) (by simp [← hup]) hup' List.nodup_nil (by simp) (by simp) (by omega) ?_
  rintro u v ⟨f, hf, hm, hx⟩
  have hlen : s.stepEast.E.length = s.E.length := by rw [hE]; simp
  rw [hlen] at hf
  rw [KState.edge_of_E_eq s s.stepEast hE f] at hm hx
  by_cases h1 : e = f
  · subst h1
    right
    simp [hf] at hx
    rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2.symm, h3.symm⟩
    · exact Or.inr ⟨h3.symm, h2.symm⟩
  · simp [h1] at hm hx
    exact Or.inl ⟨f, hf, hm, hx⟩

theorem SepInv.east_nil {s : KState} (h : KState.Inv s) (hs : SepInv s) (hUR : s.UR = []) :
    SepInv s.stepEast := by
  obtain ⟨hE, hUL, hUR', hLR, hLL, hnv, hfa⟩ := KState.stepEast_nil_fields s hUR
  have hw := h.wf
  have old : ∀ f, f < s.E.length → s.stepEast.edge f = s.edge f := by
    intro f hf
    rw [KState.edge_def, hE, List.getElem?_append_left hf, ← KState.edge_def]
  have new : s.stepEast.edge s.E.length = ⟨(s.edge s.active).head, s.nv, false⟩ := by
    rw [KState.edge_def, hE, List.getElem?_append_right (le_refl _)]
    simp
  have hact : s.stepEast.active = s.E.length := by simp [KState.active, hUL]
  have hft : KState.ft s.stepEast = s.nv := by simp [KState.ft, hact, new]
  have hULlt : ∀ g ∈ s.UL, g < s.E.length := fun g hg => hw.lt g (by simp [hg])
  have htails : tailsV s.stepEast = tailsV s ++ [KState.ft s] := by
    simp only [tailsV, hUL, List.map_append, List.map_cons, List.map_nil, new]
    congr 1
    · exact List.map_congr_left fun g hg => by rw [old g (hULlt g hg)]
  have hup' : upV s.stepEast = (tailsV s ++ [KState.ft s] ++ []) ++ [s.nv] ++ [] := by
    simp [upV, htails, hft, hUR']
  have hup : upV s = (tailsV s ++ [KState.ft s] ++ []) ++ [] ++ [] := by simp [upV, hUR]
  refine SepInv.of_insert (A := tailsV s ++ [KState.ft s] ++ []) (M := []) (V := [s.nv]) (B := [])
    (X := tailsV s) (Y := []) (lt := KState.ft s) (lh := s.nv) hw hs hup hup'
    (by simp [hup']) (List.nodup_singleton _) (by simp) (by simp [hnv]) (by omega) ?_
  rintro u v ⟨f, hf, hm, hx⟩
  have hlen : s.stepEast.E.length = s.E.length + 1 := by rw [hE]; simp
  rw [hlen] at hf
  by_cases h1 : f < s.E.length
  · rw [old f h1] at hm hx
    exact Or.inl ⟨f, h1, hm, hx⟩
  · have hf' : f = s.E.length := by omega
    subst hf'
    right
    rw [new] at hx
    simp only at hx
    rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2.symm, h3.symm⟩
    · exact Or.inr ⟨h3.symm, h2.symm⟩

end BipolarUniversality.Section7.PlanarSep

end
