module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.StageVtx
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.IsLRHeadVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Internal.Infinite.EmbRun
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.KMSW.Lengths
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarBusemann.Internal.KMSW.GeoEast
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# Boundary vertex lists of the cell `M_{0,n}` (packet S7-Z1)

For a reachable KMSW state `s` (in particular `s = stageN ζ n = stage ξ 0 n`) the four boundary chains
`UL, UR, LR, LL` of Definition 2.2 form the boundary cycle `a_0 --UL--> t_1 --UR--> t_2` and
`a_0 --LL--> b --LR--> t_2` (`KState.Geo.ex`).  The vertex lists of the two boundary paths are

* `lowerBdyVtxList s` (`a_0`, the heads of `LL`, then the heads of `LR`; `ssV s` is its `LL` part),
* `upperBdyVtxList s = a_0 :: (UL ++ UR) heads`,
* `lrHeadVtxList s = LR heads`.

API.

* `mem_lowerBdyVtxList_iff`, `mem_upperBdyVtxList_iff`, `mem_lrHeadVtxList_iff`: membership is exactly
  the frozen predicates `IsLowerBdyVtx`, `IsUpperBdyVtx`, `IsLRHeadVtx` (for `Good s`).
* `length_lowerBdyVtxList`, `length_upperBdyVtxList`: `|LL| + |LR| + 1` and `|UL| + |UR| + 1`.
* `IsLowerBdyVtx.lt_nv`, `IsUpperBdyVtx.lt_nv`, `IsLRHeadVtx.lt_nv`: boundary vertices are vertices of the
  cell (`< s.nv`), so they promote to `StageVtx s`.
* `root_tail_eq_zero`, `isLowerBdyVtx_root`: `x_0 = tail (edge 0)` is vertex `0` and lies on the lower boundary.
* `not_hasInEdge_of_mem_ssV`, `not_hasOutEdge_of_mem_urV`: Lemma 2.7 (4).
* `stageN_boundary_lengths`, `stageN_boundary_length_le`: Lemma 2.7 (1) in walk form and the bounds
  `|LL| ≤ K₁`, `|LR| ≤ K₂ + 1`, `|UL| ≤ 2K₁ + 1`, `|UR| ≤ 2K₂` when `|L_j| ≤ K₁`, `|R_j| ≤ K₂` for `j ≤ n`
  (the "`σ ≤ 2 max|Z| + 1`" bound).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann

section Lists

/-- The vertex `a_0`: the initial vertex of the upper-left boundary chain. -/
def srcVtx (s : KState) : ℕ := (s.edge (s.UL.headD 0)).tail

/-- Vertices of the lower boundary path, from `a_0` along `LL` and then `LR`. -/
def lowerBdyVtxList (s : KState) : List ℕ :=
  srcVtx s :: (s.LL.map (fun e => (s.edge e).head) ++ s.LR.map (fun e => (s.edge e).head))

/-- Vertices of the upper boundary path, from `a_0` along `UL` and then `UR`. -/
def upperBdyVtxList (s : KState) : List ℕ :=
  srcVtx s :: (s.UL ++ s.UR).map (fun e => (s.edge e).head)

/-- Heads of the lower-right boundary chain `LR` (vertices to the right of the root edge). -/
def lrHeadVtxList (s : KState) : List ℕ := s.LR.map (fun e => (s.edge e).head)

theorem ssV_eq (s : KState) :
    KState.ssV s = srcVtx s :: s.LL.map (fun e => (s.edge e).head) := rfl

theorem length_lowerBdyVtxList (s : KState) :
    (lowerBdyVtxList s).length = s.LL.length + s.LR.length + 1 := by
  simp [lowerBdyVtxList]

theorem length_upperBdyVtxList (s : KState) :
    (upperBdyVtxList s).length = s.UL.length + s.UR.length + 1 := by
  simp [upperBdyVtxList]

theorem mem_lrHeadVtxList_iff (s : KState) (v : ℕ) : v ∈ lrHeadVtxList s ↔ IsLRHeadVtx s v := by
  simp [lrHeadVtxList, IsLRHeadVtx]

theorem mem_lowerBdyVtxList_def (s : KState) (v : ℕ) :
    v ∈ lowerBdyVtxList s ↔
      v = srcVtx s ∨ (∃ e ∈ s.LL, (s.edge e).head = v) ∨ ∃ e ∈ s.LR, (s.edge e).head = v := by
  simp only [lowerBdyVtxList, List.mem_cons, List.mem_append, List.mem_map]

theorem mem_upperBdyVtxList_def (s : KState) (v : ℕ) :
    v ∈ upperBdyVtxList s ↔
      v = srcVtx s ∨ (∃ e ∈ s.UL, (s.edge e).head = v) ∨ ∃ e ∈ s.UR, (s.edge e).head = v := by
  simp only [upperBdyVtxList, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨e, he | he, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e, he, h⟩)
    · exact Or.inr (Or.inr ⟨e, he, h⟩)
  · rintro (h | ⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inl he, h⟩
    · exact Or.inr ⟨e, Or.inr he, h⟩

/-- Vertices of a forward chain `a --l--> b`. -/
theorem FW_mem {s : KState} :
    ∀ {a b : ℕ} {l : List ℕ}, s.FW a l b →
      ∀ e ∈ l, (s.edge e).tail = a ∨ ∃ e' ∈ l, (s.edge e').head = (s.edge e).tail := by
  intro a b l
  induction l generalizing a with
  | nil => intro _ e he; simp at he
  | cons d l ih =>
    intro h e he
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 he with rfl | he'
    · exact Or.inl h1
    · rcases ih h2 e he' with h3 | ⟨e', he'', h3⟩
      · exact Or.inr ⟨d, List.mem_cons_self, h3.symm⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he'', h3⟩

theorem FW_end_mem {s : KState} :
    ∀ {a b : ℕ} {l : List ℕ}, s.FW a l b → b = a ∨ ∃ e ∈ l, (s.edge e).head = b := by
  intro a b l
  induction l generalizing a with
  | nil => intro h; exact Or.inl (KState.FW_nil_iff.1 h).symm
  | cons d l ih =>
    intro h
    rw [KState.FW_cons_iff] at h
    rcases ih h.2 with h3 | ⟨e, he, h3⟩
    · exact Or.inr ⟨d, List.mem_cons_self, h3.symm⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h3⟩

/-- Under `Geo`, the boundary cycle data with `a_0 = srcVtx s`. -/
theorem geo_data {s : KState} (hg : KState.Geo s) (hne : s.UL ≠ []) :
    ∃ t1 t2 b, s.FW (srcVtx s) s.UL t1 ∧ s.FW t1 s.UR t2 ∧ s.FW (srcVtx s) s.LL b ∧
      s.FW b s.LR t2 := by
  obtain ⟨a0, t1, t2, b, h1, h2, h3, h4⟩ := hg.ex
  have : srcVtx s = a0 := by
    unfold srcVtx
    cases hUL : s.UL with
    | nil => exact absurd hUL hne
    | cons d l =>
      rw [hUL, KState.FW_cons_iff] at h1
      simpa using h1.1
  rw [this]
  exact ⟨t1, t2, b, h1, h2, h3, h4⟩

variable {s : KState}

theorem mem_lowerBdyVtxList_iff (hg : KState.Good s) (v : ℕ) :
    v ∈ lowerBdyVtxList s ↔ IsLowerBdyVtx s v := by
  obtain ⟨t1, t2, b, h1, h2, h3, h4⟩ := geo_data hg.geo hg.inv.wf.ne
  have hlr : s.LR ≠ [] := hg.inv.lrne
  rw [mem_lowerBdyVtxList_def]
  -- `b` is `a_0` or the head of an `LL` edge
  have hb := FW_end_mem h3
  constructor
  · rintro (rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · -- the vertex `a_0`
      cases hLL : s.LL with
      | nil =>
        rw [hLL] at h3
        have hb0 := KState.FW_nil_iff.1 h3
        cases hLR : s.LR with
        | nil => exact absurd hLR hlr
        | cons d l =>
          rw [hLR, KState.FW_cons_iff] at h4
          exact ⟨d, by simp [hLR], Or.inl (by rw [h4.1]; exact hb0.symm)⟩
      | cons d l =>
        rw [hLL, KState.FW_cons_iff] at h3
        exact ⟨d, by simp [hLL], Or.inl h3.1⟩
    · exact ⟨e, by simp [he], Or.inr rfl⟩
    · exact ⟨e, by simp [he], Or.inr rfl⟩
  · rintro ⟨e, he, hv⟩
    simp only [List.mem_append] at he
    rcases he with he | he
    · rcases hv with rfl | rfl
      · rcases FW_mem h3 e he with h | ⟨e', he', h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨e', he', h⟩)
      · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · rcases hv with rfl | rfl
      · rcases FW_mem h4 e he with h | ⟨e', he', h⟩
        · rcases hb with hb | ⟨e'', he'', hb⟩
          · exact Or.inl (h.trans hb)
          · exact Or.inr (Or.inl ⟨e'', he'', hb.trans h.symm⟩)
        · exact Or.inr (Or.inr ⟨e', he', h⟩)
      · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

theorem mem_upperBdyVtxList_iff (hg : KState.Good s) (v : ℕ) :
    v ∈ upperBdyVtxList s ↔ IsUpperBdyVtx s v := by
  obtain ⟨t1, t2, b, h1, h2, h3, h4⟩ := geo_data hg.geo hg.inv.wf.ne
  have ht1 := FW_end_mem h1
  rw [mem_upperBdyVtxList_def]
  constructor
  · rintro (rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · -- the vertex `a_0`
      cases hUL : s.UL with
      | nil => exact absurd hUL hg.inv.wf.ne
      | cons d l =>
        rw [hUL, KState.FW_cons_iff] at h1
        exact ⟨d, by simp [hUL], Or.inl h1.1⟩
    · exact ⟨e, by simp [he], Or.inr rfl⟩
    · exact ⟨e, by simp [he], Or.inr rfl⟩
  · rintro ⟨e, he, hv⟩
    simp only [List.mem_append] at he
    rcases he with he | he
    · rcases hv with rfl | rfl
      · rcases FW_mem h1 e he with h | ⟨e', he', h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨e', he', h⟩)
      · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · rcases hv with rfl | rfl
      · rcases FW_mem h2 e he with h | ⟨e', he', h⟩
        · rcases ht1 with hb | ⟨e'', he'', hb⟩
          · exact Or.inl (h.trans hb)
          · exact Or.inr (Or.inl ⟨e'', he'', hb.trans h.symm⟩)
        · exact Or.inr (Or.inr ⟨e', he', h⟩)
      · exact Or.inr (Or.inr ⟨e, he, rfl⟩)

theorem IsLowerBdyVtx.lt_nv (hg : KState.Good s) {v : ℕ} (h : IsLowerBdyVtx s v) : v < s.nv := by
  obtain ⟨e, he, hv⟩ := h
  have hl : e < s.E.length := hg.inv.wf.lt e (by
    simp only [List.mem_append] at he ⊢
    rcases he with he | he
    · exact Or.inr he
    · exact Or.inl (Or.inr he))
  have := hg.inv.wf.edge_lt hl
  rcases hv with rfl | rfl
  · exact this.1
  · exact this.2

theorem IsUpperBdyVtx.lt_nv (hg : KState.Good s) {v : ℕ} (h : IsUpperBdyVtx s v) : v < s.nv := by
  obtain ⟨e, he, hv⟩ := h
  have hl : e < s.E.length := hg.inv.wf.lt e (by
    simp only [List.mem_append] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl (Or.inl he))
    · exact Or.inl (Or.inl (Or.inr he)))
  have := hg.inv.wf.edge_lt hl
  rcases hv with rfl | rfl
  · exact this.1
  · exact this.2

theorem IsLRHeadVtx.lt_nv (hg : KState.Good s) {v : ℕ} (h : IsLRHeadVtx s v) : v < s.nv := by
  obtain ⟨e, he, rfl⟩ := h
  have hl : e < s.E.length := hg.inv.wf.lt e (by simp [he])
  exact (hg.inv.wf.edge_lt hl).2

/-- Lemma 2.7 (4): vertices of the lower-left chain `ssV` have no incoming present edge. -/
theorem not_hasInEdge_of_mem_ssV (hg : KState.Good s) {v : ℕ} (hv : v ∈ KState.ssV s) :
    ¬ HasInEdge s v := by
  rintro ⟨e, he, hm, rfl⟩
  exact hg.inv.src_pres e he hm hv

/-- Lemma 2.7 (4): vertices of the upper-right chain `urV` have no outgoing present edge. -/
theorem not_hasOutEdge_of_mem_urV (hg : KState.Good s) {v : ℕ} (hv : v ∈ KState.urV s) :
    ¬ HasOutEdge s v := by
  rintro ⟨e, he, hm, rfl⟩
  exact hg.inv.snk_pres e he hm hv

end Lists

section Root

variable (ζ : ℕ → Step) (n : ℕ)

theorem edge_zero_stageN : (stageN ζ n).edge 0 = ⟨0, 1, false⟩ := by
  have h0 : 0 < (stageN ζ 0).E.length := by simp [stageN, KState.init]
  obtain ⟨hl, ht, hh, hp⟩ := Internal.Quadrant.stageN_edge_old ζ (Nat.zero_le n) h0
  have e0 : (stageN ζ 0).edge 0 = ⟨0, 1, false⟩ := by simp [stageN, KState.init, KState.edge]
  have hm : ((stageN ζ n).edge 0).missing = false := hp (by rw [e0])
  rcases hE : (stageN ζ n).edge 0 with ⟨t, h, m⟩
  rw [hE] at ht hh hm
  simp only [e0] at ht hh
  simp only at ht hh hm
  rw [ht, hh, hm]

/-- `x_0 = tail (edge 0)` is the vertex `0` of every cell. -/
theorem root_tail_eq_zero : ((stageN ζ n).edge 0).tail = 0 := by rw [edge_zero_stageN]

theorem root_head_eq_one : ((stageN ζ n).edge 0).head = 1 := by rw [edge_zero_stageN]

theorem root_present : ((stageN ζ n).edge 0).missing = false := by rw [edge_zero_stageN]

/-- The root `x_0 = tail (edge 0)` lies on the lower boundary of the cell. -/
theorem isLowerBdyVtx_root : IsLowerBdyVtx (stageN ζ n) ((stageN ζ n).edge 0).tail := by
  have hg := KState.good_stageN ζ n
  rw [root_tail_eq_zero, ← mem_lowerBdyVtxList_iff hg, mem_lowerBdyVtxList_def]
  have h0 := hg.inv.zero_ss
  rw [ssV_eq, List.mem_cons, List.mem_map] at h0
  rcases h0 with h0 | ⟨e, he, h0⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨e, he, h0⟩)

end Root

section Lengths

variable (ζ : ℕ → Step) (n : ℕ)

/-- Lemma 2.7 (1) for `stageN ζ n`, in terms of the walk `ZwalkN ζ`. -/
theorem stageN_boundary_lengths :
    (((stageN ζ n).LL.length : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).1)) ∧
    (((stageN ζ n).LR.length : ℤ) = - (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2) + 1) ∧
    (((stageN ζ n).UL.length : ℤ) = (ZwalkN ζ n).1 -
      (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).1) + 1) ∧
    (((stageN ζ n).UR.length : ℤ) = (ZwalkN ζ n).2 -
      (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2)) := by
  have key := lemma_2_7_lengths_list ((List.range n).map ζ)
  have hlen : ((List.range n).map ζ).length = n := by simp
  rw [hlen] at key
  rw [stageN_eq_runSteps]
  have hL : ∀ j ≤ n, Lw ((List.range n).map ζ) j = (ZwalkN ζ j).1 := fun j hj => by
    unfold Lw; rw [partSum_range ζ n j hj]
  have hR : ∀ j ≤ n, Rw ((List.range n).map ζ) j = (ZwalkN ζ j).2 := fun j hj => by
    unfold Rw; rw [partSum_range ζ n j hj]
  have mL : walkMin (Lw ((List.range n).map ζ)) n =
      (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).1) := by
    unfold walkMin
    exact Finset.inf'_congr _ rfl fun j hj => hL j (by simpa [Nat.lt_succ_iff] using hj)
  have mR : walkMin (Rw ((List.range n).map ζ)) n =
      (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2) := by
    unfold walkMin
    exact Finset.inf'_congr _ rfl fun j hj => hR j (by simpa [Nat.lt_succ_iff] using hj)
  rw [mL, mR, hL n le_rfl, hR n le_rfl] at key
  exact key

/-- The boundary-length bound: if `|L_j| ≤ K₁` and `|R_j| ≤ K₂` for `j ≤ n`, then `|LL| ≤ K₁`,
`|LR| ≤ K₂ + 1`, `|UL| ≤ 2 K₁ + 1`, `|UR| ≤ 2 K₂`. -/
theorem stageN_boundary_length_le {K₁ K₂ : ℕ}
    (hL : ∀ j ≤ n, |(ZwalkN ζ j).1| ≤ K₁) (hR : ∀ j ≤ n, |(ZwalkN ζ j).2| ≤ K₂) :
    (stageN ζ n).LL.length ≤ K₁ ∧ (stageN ζ n).LR.length ≤ K₂ + 1 ∧
      (stageN ζ n).UL.length ≤ 2 * K₁ + 1 ∧ (stageN ζ n).UR.length ≤ 2 * K₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := stageN_boundary_lengths ζ n
  have mL : ∀ j ≤ n, -(K₁ : ℤ) ≤ (ZwalkN ζ j).1 ∧ (ZwalkN ζ j).1 ≤ K₁ := fun j hj =>
    abs_le.1 (hL j hj)
  have mR : ∀ j ≤ n, -(K₂ : ℤ) ≤ (ZwalkN ζ j).2 ∧ (ZwalkN ζ j).2 ≤ K₂ := fun j hj =>
    abs_le.1 (hR j hj)
  have iL : -(K₁ : ℤ) ≤ (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).1) :=
    (Finset.le_inf'_iff _ _).2 fun j hj => (mL j (by simpa [Nat.lt_succ_iff] using hj)).1
  have iR : -(K₂ : ℤ) ≤ (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2) :=
    (Finset.le_inf'_iff _ _).2 fun j hj => (mR j (by simpa [Nat.lt_succ_iff] using hj)).1
  have nL := mL n le_rfl
  have nR := mR n le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Lengths

end BipolarUniversality.Section7
