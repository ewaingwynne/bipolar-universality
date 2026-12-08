module

public import Mathlib
public import BipolarUniversality.Internal.Section7.LongPathBdy
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarUniversality.Internal.Section7.LiveIndex
public import BipolarBusemann.Internal.Quadrant.StructureCutProp

/-!
# Paths in the half-plane map versus the cell (packet S7-D, geometry II)

Deterministic facts relating directed paths of the half-plane quiver `HalfPlane ζ` to the cell
`M_{0,n} = StageVtx (stageN ζ n)`:

* `halfPlane_edge_cases`: an edge of `M_{0,∞}` starting at a vertex of the cell is either an edge of the cell
  or starts on the upper boundary `UL ∪ UR` of the cell;
* `halfPlane_path_split`: a path of `M_{0,∞}` starting in the cell is either a path of the cell (with the same
  length) or splits into a cell path followed by a path starting on the upper boundary;
* `reachable_of_isUpperBdyVtx`: if `R` is unbounded below, every vertex of the upper boundary of the cell
  is reachable in `M_{0,∞}` from the source `a_0` of the upper boundary (the upper-right edges become
  present later);
* `srcVtx_stageN_Tk`: at a left record time `τ_{-k}` the source of the upper boundary is `x_{-k}`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.Section4 Quiver

variable {ζ : ℕ → Step}

/-! ### Edges of the half-plane map -/

/-- The arrow of the half-plane quiver given by an edge record `e < |E_n|` that is an edge `λ_i` of `M_{0,∞}`. -/
theorem halfPlane_arrow_of_active {n e : ℕ} (he : e < (stageN ζ n).E.length) (hact : IsActiveEdge ζ e)
    (a b : HalfPlane ζ) (ha : ((stageN ζ n).edge e).tail = a) (hb : ((stageN ζ n).edge e).head = b) :
    Nonempty (a ⟶ b) := by
  refine ⟨⟨e, hact, ?_, ?_⟩⟩
  · rw [edgeEnd_eq ζ he false]
    simp only [Bool.false_eq_true, ha]
    rfl
  · rw [edgeEnd_eq ζ he true]
    simp only [hb]
    rfl

/-- An edge `ee` of `M_{0,∞}` starting at a vertex `a < nv_n` of the cell is an edge of the cell or starts on
the upper boundary of the cell. -/
theorem halfPlane_edge_cases {n ee a b : ℕ} (ha : a < (stageN ζ n).nv) (hact : IsActiveEdge ζ ee)
    (h1 : edgeEnd ζ ee false = some a) (h2 : edgeEnd ζ ee true = some b) :
    (ee < (stageN ζ n).E.length ∧ ((stageN ζ n).edge ee).missing = false ∧
      ((stageN ζ n).edge ee).tail = a ∧ ((stageN ζ n).edge ee).head = b) ∨
    IsUpperBdyVtx (stageN ζ n) a := by
  obtain ⟨i, hi⟩ := hact
  subst hi
  have hlam := KState.lamId_lt ζ i
  have e1 := edgeEnd_eq ζ hlam false
  have e2 := edgeEnd_eq ζ hlam true
  rw [h1] at e1
  rw [h2] at e2
  simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at e1
  simp only [ite_true, Option.some.injEq] at e2
  by_cases hin : i ≤ n
  · left
    have hlt := lt_of_lt_of_le hlam (KState.stageN_E_mono ζ hin)
    have hmiss := KState.stageN_present ζ hin hlam (KState.lamId_present ζ i)
    obtain ⟨t1, t2⟩ := KState.stageN_edge_ends ζ hin hlam
    refine ⟨hlt, hmiss, ?_, ?_⟩
    · rw [t1]; exact e1.symm
    · rw [t2]; exact e2.symm
  · right
    have hi' : n ≤ i := by omega
    have hw := (KState.good_stageN ζ i).inv.wf
    have hup : IsUpperBdyVtx (stageN ζ i) a := by
      rw [e1]
      exact isUpperBdyVtx_of_mem_UL _ hw.active_mem
    exact isUpperBdyVtx_stageN_back ζ hi' ha hup

/-! ### Splitting a path at the first edge leaving the cell -/

theorem halfPlane_path_split {n : ℕ} {a b : HalfPlane ζ} (ha : hpNat a < (stageN ζ n).nv) (p : Quiver.Path a b) :
    (∃ (a' b' : StageVtx (stageN ζ n)) (q : Quiver.Path a' b'),
        a'.1 = hpNat a ∧ b'.1 = hpNat b ∧ q.length = p.length) ∨
    (∃ (a' z : StageVtx (stageN ζ n)) (q : Quiver.Path a' z) (p2 : Quiver.Path (hpOf ζ z.1) b),
        a'.1 = hpNat a ∧ IsUpperBdyVtx (stageN ζ n) z.1 ∧ q.length + p2.length = p.length) := by
  induction p with
  | nil =>
    left
    exact ⟨⟨hpNat a, ha⟩, ⟨hpNat a, ha⟩, Quiver.Path.nil, rfl, rfl, rfl⟩
  | @cons c d p e ih =>
    rcases ih with ⟨a', b', q, h1, h2, h3⟩ | ⟨a', z, q, p2, h1, h2, h3⟩
    · have hc : hpNat c < (stageN ζ n).nv := h2 ▸ b'.2
      obtain ⟨ee, hact, e1, e2⟩ := e
      rcases halfPlane_edge_cases (n := n) hc hact e1 e2 with ⟨he, hm, ht, hh⟩ | hup
      · left
        have hd : hpNat d < (stageN ζ n).nv := hh ▸ (((KState.good_stageN ζ n).inv.wf).edge_lt he).2
        obtain ⟨d', hd'⟩ : ∃ d' : StageVtx (stageN ζ n), d'.1 = hpNat d := ⟨⟨_, hd⟩, rfl⟩
        obtain ⟨q', hq'⟩ : ∃ q' : Quiver.Path a' d', q'.length = q.length + 1 :=
          ⟨q.cons ⟨ee, he, hm, by rw [ht]; exact h2.symm, by rw [hh]; exact hd'.symm⟩,
            Quiver.Path.length_cons _ _ _ _ _⟩
        refine ⟨a', d', q', h1, hd', ?_⟩
        rw [hq', Quiver.Path.length_cons, h3]
      · right
        have e1' : edgeEnd ζ ee false = some (hpOf ζ b'.1) := by rw [h2]; exact e1
        refine ⟨a', b', q, (Quiver.Path.nil.cons ⟨ee, hact, e1', e2⟩ : Quiver.Path (hpOf ζ b'.1) d),
          h1, ?_, ?_⟩
        · rw [h2]; exact hup
        · rw [Quiver.Path.length_cons, Quiver.Path.length_nil, h3, Quiver.Path.length_cons]
    · right
      refine ⟨a', z, q, p2.cons e, h1, h2, ?_⟩
      rw [Quiver.Path.length_cons, Quiver.Path.length_cons]; omega

/-! ### Reachability of the upper boundary -/

/-- A chain of edges that are all edges of `M_{0,∞}`: the start reaches the end and every vertex of the chain. -/
theorem fw_reachable {n : ℕ} :
    ∀ {l : List ℕ} {a b : ℕ}, (stageN ζ n).FW a l b →
      (∀ e ∈ l, e < (stageN ζ n).E.length ∧ IsActiveEdge ζ e) →
      Reachable (hpOf ζ a) (hpOf ζ b) ∧
        ∀ e ∈ l, Reachable (hpOf ζ a) (hpOf ζ ((stageN ζ n).edge e).tail) ∧
          Reachable (hpOf ζ a) (hpOf ζ ((stageN ζ n).edge e).head) := by
  intro l
  induction l with
  | nil =>
    intro a b h _
    refine ⟨?_, fun e he => by simp at he⟩
    rw [← KState.FW_nil_iff.1 h]
  | cons d l ih =>
    intro a b h hp
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih h2 (fun e he => hp e (List.mem_cons_of_mem _ he))
    have hd := hp d List.mem_cons_self
    obtain ⟨ρ⟩ := halfPlane_arrow_of_active hd.1 hd.2 (hpOf ζ a) (hpOf ζ ((stageN ζ n).edge d).head)
      h1 rfl
    have step : Reachable (hpOf ζ a) (hpOf ζ ((stageN ζ n).edge d).head) :=
      ⟨Quiver.Path.nil.cons ρ⟩
    refine ⟨step.trans ih1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1 ▸ Reachable.refl _, step⟩
    · obtain ⟨r1, r2⟩ := ih2 e he
      exact ⟨step.trans r1, step.trans r2⟩

/-- If `R` is unbounded below, the source `a_0` of the upper boundary of `M_{0,n}` reaches, in the half-plane
map, every vertex of the upper boundary (the missing upper-right edges are eventually present). -/
theorem reachable_of_isUpperBdyVtx (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n : ℕ) {z : ℕ}
    (hz : IsUpperBdyVtx (stageN ζ n) z) :
    Reachable (hpOf ζ (srcVtx (stageN ζ n))) (hpOf ζ z) := by
  have hg := KState.good_stageN ζ n
  have hw := hg.inv.wf
  obtain ⟨t1, t2, b, h1, h2, -⟩ := geo_data hg.geo hw.ne
  have hUL : ∀ e ∈ (stageN ζ n).UL, e < (stageN ζ n).E.length ∧ IsActiveEdge ζ e := fun e he =>
    ⟨hw.lt e (by simp [he]), (isActiveEdge_iff ζ e).2 ⟨n, hw.lt e (by simp [he]), hw.ul e he⟩⟩
  have hUR : ∀ e ∈ (stageN ζ n).UR, e < (stageN ζ n).E.length ∧ IsActiveEdge ζ e := fun e he =>
    ⟨hw.lt e (by simp [he]), ur_isActiveEdge hR n he⟩
  obtain ⟨r1, r1'⟩ := fw_reachable h1 hUL
  obtain ⟨r2, r2'⟩ := fw_reachable h2 hUR
  obtain ⟨e, he, hev⟩ := hz
  rcases List.mem_append.1 he with he | he
  · obtain ⟨a1, a2⟩ := r1' e he
    rcases hev with rfl | rfl
    · exact a1
    · exact a2
  · obtain ⟨a1, a2⟩ := r2' e he
    rcases hev with rfl | rfl
    · exact r1.trans a1
    · exact r1.trans a2

/-! ### The source of the upper boundary at a left record time -/

theorem UL_stageN_Tk (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    (stageN ζ (Tk ζ k)).UL = [(stageN ζ (Tk ζ k)).active] := by
  have hlen := UL_length_eq ζ (Tk ζ k)
  have hmin : walkMin (Lw1 ζ) (Tk ζ k) = Lw1 ζ (Tk ζ k) := by
    obtain ⟨j, hj, hjm⟩ := walkMin_attained (Lw1 ζ) (Tk ζ k)
    have := Tk_weak hL k j hj
    have := walkMin_le (Lw1 ζ) (le_refl (Tk ζ k))
    omega
  have h1 : (stageN ζ (Tk ζ k)).UL.length = 1 := by omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
  have hact : (stageN ζ (Tk ζ k)).active = a := by
    simp [KState.active, ha]
  rw [ha, hact]

theorem srcVtx_stageN_Tk (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (k : ℕ) :
    srcVtx (stageN ζ (Tk ζ k)) = endId ζ (Tk ζ k) false := by
  unfold srcVtx endId
  rw [UL_stageN_Tk hL k]
  simp

end BipolarUniversality.Section7
