module

public import Mathlib
public import BipolarUniversality.Internal.Section7.PlanarSepFace
public import BipolarUniversality.Internal.Section7.HatPairDef
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist

/-!
# Planar separation on the upper-left boundary of a stage (packet S7-P, for Lemma 7.8)

`paper.txt:L4946-5017`, last paragraph of the proof of Lemma 7.8 (after [BG25, Lemma 7.13]): "the vertices
`x0, y', ẑ'(r), ẑ(r), y, x_r` are ordered along the left boundary of `M̂(r)`.  By planarity, any two paths in
`M̂(r)` from `x0` to `y` and from `y'` to `x_r` must have a vertex in common."

For every stage `stageN ζ k`, with `ulVtx s i` the `i`-th vertex of the upper-left boundary, a directed path from
`ulVtx s 0` to `ulVtx s b` and a directed path from `ulVtx s a` to the last vertex `ulVtx s |UL|`, `a ≤ b`,
share a vertex (`planarSep_path`); consequently the shortest directed distances satisfy
`sdp (ulVtx 0) (ulVtx |UL|) ≤ sdp (ulVtx 0) (ulVtx b) + sdp (ulVtx a) (ulVtx |UL|)` (`planarSep_sdp_le`).

The proof is the invariant `SepInv` of `PlanarSepStep.lean`, `PlanarSepFace.lean` (one KMSW step at a time),
transported to quiver paths.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7.PlanarSep

open BipolarBusemann BipolarBusemann.KState BipolarUniversality

theorem SepInv.step {s : KState} (h : KState.Inv s) (hs : SepInv s) (t : Step) : SepInv (s.step t) := by
  cases t with
  | east =>
    show SepInv s.stepEast
    cases hUR : s.UR with
    | nil => exact SepInv.east_nil h hs hUR
    | cons e UR' => exact SepInv.east_cons h hs hUR
  | face x y => exact SepInv.face h hs x y

/-- Every stage of the one-sided KMSW construction satisfies `SepInv`. -/
theorem sepInv_stageN (ζ : ℕ → Step) (k : ℕ) : SepInv (stageN ζ k) := by
  induction k with
  | zero => exact SepInv.init
  | succ k ih => exact SepInv.step (inv_stageN ζ k) ih (ζ k)

/-- Along the upper-left boundary the boundary-list vertices are the `ulVtx` of the state. -/
theorem ulVtx_eq_upV {s : KState} (h : KState.Inv s)
    (hq : BipolarBusemann.Internal.Quadrant.QInv s) {i : ℕ} (hi : i ≤ s.UL.length) :
    ulVtx s i = (upV s)[i]? := by
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr h.wf.ne
  have hlen : (tailsV s).length = s.UL.length := by simp [tailsV]
  unfold ulVtx upV
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [List.getElem?_append_left (by simp [hlen] <;> omega),
      List.getElem?_append_left (by simp [hlen] <;> omega)]
    simp [tailsV]
  · simp only [hi0, ↓reduceIte]
    rcases Nat.lt_or_ge i s.UL.length with hlt | hge
    · rw [List.getElem?_append_left (by simp [hlen] <;> omega), List.getElem?_append_left (by simp [hlen] <;> omega)]
      simp only [tailsV, List.getElem?_map]
      obtain ⟨a, ha⟩ : ∃ a, s.UL[i - 1]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b, hb⟩ : ∃ b, s.UL[i]? = some b := ⟨_, List.getElem?_eq_getElem hlt⟩
      have := hq.ulchain (i - 1) a b ha (by rwa [show i - 1 + 1 = i by omega])
      rw [ha, hb]
      simpa using this
    · have hieq : i = s.UL.length := le_antisymm hi hge
      subst hieq
      rw [List.getElem?_append_left (by simp [hlen] <;> omega), List.getElem?_append_right (by simp [hlen])]
      simp [hlen, KState.ft, KState.active, List.getLast?_eq_getElem?]
      refine ⟨s.UL[s.UL.length - 1], List.getElem?_eq_getElem (by omega), ?_⟩
      rw [List.getElem?_eq_getElem (by omega)]
      rfl

/-- The set of vertex ids on a quiver path of the stage. -/
def pathSet {s : KState} {a b : StageVtx s} (P : Quiver.Path a b) : Set ℕ :=
  {v | ∃ w ∈ P.vertices, w.1 = v}

theorem end_mem_vertices {V : Type*} [Quiver V] {a b : V} (P : Quiver.Path a b) : b ∈ P.vertices := by
  cases P with
  | nil => simp
  | cons p e => simp [Quiver.Path.vertices_cons]

theorem pathSet_reach {s : KState} {a : StageVtx s} {K : Set ℕ} :
    ∀ {b : StageVtx s} (P : Quiver.Path a b), (∀ w ∈ P.vertices, w.1 ∈ K) →
      ∀ w ∈ P.vertices, Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ PAdj s u v) a.1 w.1 := by
  intro b P
  induction P with
  | nil =>
    intro _ w hw
    simp only [Quiver.Path.vertices_nil, List.mem_singleton] at hw
    subst hw; exact Relation.ReflTransGen.refl
  | @cons c d p e ih =>
    intro hK w hw
    rw [Quiver.Path.mem_vertices_cons] at hw
    have hK' : ∀ w ∈ p.vertices, w.1 ∈ K := fun w hw =>
      hK w (by rw [Quiver.Path.mem_vertices_cons]; exact Or.inl hw)
    rcases hw with hw | rfl
    · exact ih hK' w hw
    · refine (ih hK' c (end_mem_vertices p)).tail ⟨hK' c (end_mem_vertices p),
        hK _ (by rw [Quiver.Path.mem_vertices_cons]; exact Or.inr rfl), ?_⟩
      obtain ⟨n, hn, hm, ht, hh⟩ := e
      exact ⟨n, hn, hm, Or.inl ⟨ht, hh⟩⟩

theorem isConn_pathSet {s : KState} {a b : StageVtx s} (P : Quiver.Path a b) :
    IsConn (PAdj s) (pathSet P) :=
  ⟨a.1, ⟨a, Quiver.Path.start_mem_vertices P, rfl⟩, by
    rintro _ ⟨w, hw, rfl⟩
    exact pathSet_reach (K := pathSet P) P (fun w hw => ⟨w, hw, rfl⟩) w hw⟩

/-- **Planar separation on the upper-left boundary of a stage** (for Lemma 7.8, `paper.txt:L4946-5017`).
For `a ≤ b ≤ |UL|`, every directed path from the vertex `ulVtx s 0` to `ulVtx s b` shares a vertex with every
directed path from `ulVtx s a` to `ulVtx s |UL|`. -/
theorem planarSep_path (ζ : ℕ → Step) (k : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ (stageN ζ k).UL.length) {u0 u1 ua ub : StageVtx (stageN ζ k)}
    (h0 : ulVtx (stageN ζ k) 0 = some u0.1) (hbv : ulVtx (stageN ζ k) b = some ub.1)
    (hav : ulVtx (stageN ζ k) a = some ua.1)
    (hL : ulVtx (stageN ζ k) (stageN ζ k).UL.length = some u1.1)
    (P : Quiver.Path u0 ub) (Q : Quiver.Path ua u1) :
    ∃ w, w ∈ P.vertices ∧ w ∈ Q.vertices := by
  by_contra hno
  push Not at hno
  have heq : ∀ {x y : StageVtx (stageN ζ k)}, x.1 = y.1 → x = y := fun h => Subtype.ext h
  have hOpt : ∀ {i : ℕ} {x y : StageVtx (stageN ζ k)}, ulVtx (stageN ζ k) i = some x.1 →
      ulVtx (stageN ζ k) i = some y.1 → x = y := by
    intro i x y hx hy
    rw [hx] at hy
    exact heq (Option.some.inj hy)
  by_cases ha0 : a = 0
  · subst ha0
    have := hOpt h0 hav
    subst this
    exact hno u0 (Quiver.Path.start_mem_vertices P) (Quiver.Path.start_mem_vertices Q)
  by_cases hbL : b = (stageN ζ k).UL.length
  · subst hbL
    have := hOpt hbv hL
    subst this
    exact hno ub (end_mem_vertices P) (end_mem_vertices Q)
  by_cases hab' : a = b
  · subst hab'
    have := hOpt hav hbv
    subst this
    exact hno ua (end_mem_vertices P) (Quiver.Path.start_mem_vertices Q)
  have h := inv_stageN ζ k
  have hq := BipolarBusemann.Internal.Quadrant.qinv_stageN ζ k
  have hdisj : Disjoint (pathSet P) (pathSet Q) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w1, hw1, rfl⟩ ⟨w2, hw2, h12⟩
    have := heq h12
    exact hno w1 hw1 (this ▸ hw2)
  have hc : ∀ {i : ℕ}, i ≤ (stageN ζ k).UL.length → ∀ {x : StageVtx (stageN ζ k)},
      ulVtx (stageN ζ k) i = some x.1 → (upV (stageN ζ k))[i]? = some x.1 := by
    intro i hi x hx
    rw [← ulVtx_eq_upV h hq hi]; exact hx
  refine (sepInv_stageN ζ k).sep (pathSet P) (pathSet Q) (isConn_pathSet P) (isConn_pathSet Q) hdisj
    ⟨a, (stageN ζ k).UL.length, b, 0, by omega, by omega, Or.inl (by omega), ua.1, u1.1, ub.1, u0.1,
      hc (by omega) hav, hc le_rfl hL, hc hb hbv, hc (by omega) h0,
      ⟨ua, Quiver.Path.start_mem_vertices Q, rfl⟩, ⟨u1, end_mem_vertices Q, rfl⟩,
      ⟨ub, end_mem_vertices P, rfl⟩, ⟨u0, Quiver.Path.start_mem_vertices P, rfl⟩⟩

/-- Splitting a quiver path at one of its vertices. -/
theorem path_split_at {V : Type*} [Quiver V] {a : V} :
    ∀ {b : V} (p : Quiver.Path a b) (w : V), w ∈ p.vertices →
      ∃ (p1 : Quiver.Path a w) (p2 : Quiver.Path w b), p.length = p1.length + p2.length := by
  intro b p
  induction p with
  | nil =>
    intro w hw
    simp only [Quiver.Path.vertices_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨Quiver.Path.nil, Quiver.Path.nil, rfl⟩
  | @cons c d p e ih =>
    intro w hw
    rw [Quiver.Path.mem_vertices_cons] at hw
    rcases hw with hw | rfl
    · obtain ⟨p1, p2, hl⟩ := ih w hw
      exact ⟨p1, p2.cons e, by simp [hl]; omega⟩
    · exact ⟨p.cons e, Quiver.Path.nil, rfl⟩

/-- The consequence consumed by Lemma 7.8: shortest directed distances along the upper-left boundary of a
stage are subadditive across two overlapping chords. -/
theorem planarSep_sdp_le (ζ : ℕ → Step) (k : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ (stageN ζ k).UL.length) {u0 u1 ua ub : StageVtx (stageN ζ k)}
    (h0 : ulVtx (stageN ζ k) 0 = some u0.1) (hbv : ulVtx (stageN ζ k) b = some ub.1)
    (hav : ulVtx (stageN ζ k) a = some ua.1)
    (hL : ulVtx (stageN ζ k) (stageN ζ k).UL.length = some u1.1) :
    DirectedDistances.sdp u0 u1 ≤ DirectedDistances.sdp u0 ub + DirectedDistances.sdp ua u1 := by
  classical
  by_cases h1 : DirectedDistances.sdp u0 ub = ⊤
  · rw [h1]; simp
  by_cases h2 : DirectedDistances.sdp ua u1 = ⊤
  · rw [h2]; simp
  have r1 : Quiver.Reachable u0 ub :=
    not_not.1 (fun h => h1 (DirectedDistances.sdp_eq_top_iff_not_reachable.2 h))
  have r2 : Quiver.Reachable ua u1 :=
    not_not.1 (fun h => h2 (DirectedDistances.sdp_eq_top_iff_not_reachable.2 h))
  obtain ⟨P, hP⟩ := DirectedDistances.exists_length_eq_sdp r1
  obtain ⟨Q, hQ⟩ := DirectedDistances.exists_length_eq_sdp r2
  obtain ⟨w, hwP, hwQ⟩ := planarSep_path ζ k hab hb h0 hbv hav hL P Q
  obtain ⟨P1, P2, hlP⟩ := path_split_at P w hwP
  obtain ⟨Q1, Q2, hlQ⟩ := path_split_at Q w hwQ
  calc DirectedDistances.sdp u0 u1 ≤ ((P1.comp Q2).length : ℕ∞) := DirectedDistances.sdp_le_length _
    _ = (P1.length : ℕ∞) + (Q2.length : ℕ∞) := by simp [Quiver.Path.length_comp]
    _ ≤ (P.length : ℕ∞) + (Q.length : ℕ∞) := by
        gcongr <;> norm_cast <;> omega
    _ = _ := by rw [hP, hQ]

/-- The form of `planarSep_sdp_le` in the `WithBot ℕ∞`-valued frozen distance `XDPKind.sdp.dist`. -/
theorem planarSep_dist_le (ζ : ℕ → Step) (k : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ (stageN ζ k).UL.length) {u0 u1 ua ub : StageVtx (stageN ζ k)}
    (h0 : ulVtx (stageN ζ k) 0 = some u0.1) (hbv : ulVtx (stageN ζ k) b = some ub.1)
    (hav : ulVtx (stageN ζ k) a = some ua.1)
    (hL : ulVtx (stageN ζ k) (stageN ζ k).UL.length = some u1.1) {N₁ N₂ : ℕ}
    (h₁ : XDPKind.sdp.dist u0 ub ≤ (((N₁ : ℕ) : ℕ∞) : WithBot ℕ∞))
    (h₂ : XDPKind.sdp.dist ua u1 ≤ (((N₂ : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    XDPKind.sdp.dist u0 u1 ≤ ((((N₁ + N₂ : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
  simp only [XDPKind.dist, WithBot.coe_le_coe] at h₁ h₂ ⊢
  calc DirectedDistances.sdp u0 u1 ≤ DirectedDistances.sdp u0 ub + DirectedDistances.sdp ua u1 :=
        planarSep_sdp_le ζ k hab hb h0 hbv hav hL
    _ ≤ (N₁ : ℕ∞) + (N₂ : ℕ∞) := add_le_add h₁ h₂
    _ = _ := by push_cast; rfl

end BipolarUniversality.Section7.PlanarSep

end
