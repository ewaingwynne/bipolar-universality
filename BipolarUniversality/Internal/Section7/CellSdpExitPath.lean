module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarUniversality.Internal.Section7.CellLdpUpperLower
public import BipolarBusemann.Internal.Quadrant.StructureCutProp
public import BipolarBusemann.Internal.Quadrant.StructureCutStage
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Internal.FuncEq.Locality
public import BipolarBusemann.Internal.Section4.ContainQEmb
public import BipolarUniversality.Internal.Section7.BdyTimes
public import BipolarBusemann.Internal.LocalLimit.ExhaustRun

/-!
# Path decomposition for the SDP exit argument of Corollary 1.13 (packet S7-G)

A path of the half-plane map `M_{0,∞}` that starts in the cell `M_{0,n}` splits (`sdpExit_decomp`) into a cell
path ending at the tail `z` of a future arrow (time `> n`), and a path `S` of future arrows starting at a cell
vertex `c`; `z` and `c` lie on the upper boundary of the cell (`sdpExit_futureTail_upper`, Fact A, from the
monotonicity `onUpper_stageN`), and `S` is a path of the plane map `M_{n,∞}` (`sdpExit_suffix_dist`).
The merge vertices `x_{σ^R_0 + j}`, `j ≥ 1`, are not vertices of the cell (`sdpExit_east_new`).
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
open BipolarUniversality.FuncEq
open BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The arrow is the half-plane arrow of `λ_k` with `k > n` (a "future" arrow of the cell `M_{0,n}`). -/
@[expose] def SdpFutureArrow (ζ : ℕ → Step) (n : ℕ) {a b : HalfPlane ζ} (e : a ⟶ b) : Prop :=
  ∃ k : ℕ, n < k ∧ e.1 = lamId ζ k

/-- All arrows of a half-plane path are future arrows. -/
inductive SdpAllFuture (ζ : ℕ → Step) (n : ℕ) : ∀ {a b : HalfPlane ζ}, Quiver.Path a b → Prop
  | nil {a : HalfPlane ζ} : SdpAllFuture ζ n (Quiver.Path.nil : Quiver.Path a a)
  | cons {a b c : HalfPlane ζ} {p : Quiver.Path a b} {e : b ⟶ c} :
      SdpAllFuture ζ n p → SdpFutureArrow ζ n e → SdpAllFuture ζ n (p.cons e)

/-- `v` is the tail of a future arrow. -/
@[expose] def SdpFutureTail (ζ : ℕ → Step) (n : ℕ) (v : ℕ) : Prop :=
  ∃ k : ℕ, n < k ∧ endId ζ k false = v

theorem sdpExit_arrow_cases (ζ : ℕ → Step) (n : ℕ) {a b : HalfPlane ζ} (e : a ⟶ b) :
    (∃ k, k ≤ n ∧ e.1 = lamId ζ k ∧ endId ζ k false = a ∧ endId ζ k true = b) ∨
    (∃ k, n < k ∧ e.1 = lamId ζ k ∧ endId ζ k false = a ∧ endId ζ k true = b) := by
  obtain ⟨k, h1, h2, h3⟩ := arrow_data e
  by_cases hk : k ≤ n
  · exact Or.inl ⟨k, hk, h1, h2, h3⟩
  · exact Or.inr ⟨k, by omega, h1, h2, h3⟩

/-- The head of a cell arrow (time `≤ n`) is a cell vertex. -/
theorem sdpExit_head_cell (ζ : ℕ → Step) (n : ℕ) {b : HalfPlane ζ} {k : ℕ} (hk : k ≤ n)
    (hb : endId ζ k true = b) : (show ℕ from b) < (stageN ζ n).nv := by
  have hw := (KState.good_stageN ζ n).inv.wf
  have hlt : lamId ζ k < (stageN ζ n).E.length :=
    lt_of_lt_of_le (KState.lamId_lt ζ k) (KState.stageN_E_mono ζ hk)
  have hmem : (stageN ζ n).edge (lamId ζ k) ∈ (stageN ζ n).E := by
    rw [KState.edge_of_lt _ hlt]; exact List.getElem_mem _
  have h := endId_eq_edge_ends ζ hk true
  simp only [ite_true] at h
  rw [← hb, h]; exact (hw.vlt _ hmem).2

/-- A cell arrow (time `≤ n`) lifts to the cell quiver from any cell vertex with the right id. -/
theorem sdpExit_lift_cell (ζ : ℕ → Step) (n : ℕ) {a b : HalfPlane ζ} {k : ℕ} (hk : k ≤ n)
    (ha : endId ζ k false = a) (hb : endId ζ k true = b)
    (x : StageVtx (stageN ζ n)) (hx : x.1 = a) :
    ∃ y : StageVtx (stageN ζ n), y.1 = b ∧ Nonempty (x ⟶ y) := by
  have hw := (KState.good_stageN ζ n).inv.wf
  have hlt : lamId ζ k < (stageN ζ n).E.length :=
    lt_of_lt_of_le (KState.lamId_lt ζ k) (KState.stageN_E_mono ζ hk)
  have hpres : ((stageN ζ n).edge (lamId ζ k)).missing = false :=
    KState.stageN_present ζ hk (KState.lamId_lt ζ k) (KState.lamId_present ζ k)
  have hmem : (stageN ζ n).edge (lamId ζ k) ∈ (stageN ζ n).E := by
    rw [KState.edge_of_lt _ hlt]; exact List.getElem_mem _
  have hb' : (show ℕ from b) = ((stageN ζ n).edge (lamId ζ k)).head := by
    have h := endId_eq_edge_ends ζ hk true
    simp only [ite_true] at h
    rw [← hb]; exact h
  have ha' : (show ℕ from a) = ((stageN ζ n).edge (lamId ζ k)).tail := by
    have h := endId_eq_edge_ends ζ hk false
    simp only [Bool.false_eq_true, ite_false] at h
    rw [← ha]; exact h
  have hbl : (show ℕ from b) < (stageN ζ n).nv := by rw [hb']; exact (hw.vlt _ hmem).2
  refine ⟨⟨b, hbl⟩, rfl, ⟨⟨lamId ζ k, hlt, hpres, ?_, ?_⟩⟩⟩
  · rw [hx]; exact ha'.symm
  · exact hb'.symm

/-- **Exit decomposition.**  A half-plane path from a cell vertex either stays in the cell (and then is a
cell path of the same length), or it splits as a cell path `Q` from `x` to the tail `z` of a future arrow, and
a path `S` of future arrows starting at a cell vertex `c`, with `|Q| + |S| ≤ |P|`; here `c` is the tail
of a future arrow when `S` is non-trivial, and the end of `P` when `S` is trivial. -/
theorem sdpExit_decomp (ζ : ℕ → Step) (n : ℕ) (x : StageVtx (stageN ζ n)) {b : HalfPlane ζ}
    (P : Quiver.Path (hpOf ζ x.1) b) :
    (∃ y : StageVtx (stageN ζ n), y.1 = b ∧ ∃ Q : Quiver.Path x y, Q.length = P.length) ∨
    (∃ (z c : StageVtx (stageN ζ n)) (Q : Quiver.Path x z) (S : Quiver.Path (hpOf ζ c.1) b),
      SdpFutureTail ζ n z.1 ∧ (S.length = 0 → c.1 = b) ∧ (0 < S.length → SdpFutureTail ζ n c.1) ∧
      SdpAllFuture ζ n S ∧ Q.length + S.length ≤ P.length) := by
  induction P with
  | nil => exact Or.inl ⟨x, rfl, Quiver.Path.nil, rfl⟩
  | @cons b b' p e ih =>
    rcases ih with ⟨y, hy, Q, hQ⟩ | ⟨z, c, Q, S, hz, hS0, hSc, hSf, hlen⟩
    · rcases sdpExit_arrow_cases ζ n e with ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩
      · obtain ⟨y', hy', ⟨f⟩⟩ := sdpExit_lift_cell ζ n hk h2 h3 y hy
        exact Or.inl ⟨y', hy', Q.cons f, by simp [hQ]⟩
      · subst hy
        refine Or.inr ⟨y, y, Q, Quiver.Path.nil.cons e, ⟨k, hk, h2⟩, ?_, ?_,
          (SdpAllFuture.cons SdpAllFuture.nil ⟨k, hk, h1⟩), ?_⟩
        · intro h; simp at h
        · intro _; exact ⟨k, hk, h2⟩
        · have hl : (p.cons e).length = p.length + 1 := rfl
          simp only [Quiver.Path.length_cons, Quiver.Path.length_nil]; omega
    · rcases sdpExit_arrow_cases ζ n e with ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩
      · refine Or.inr ⟨z, ⟨b', sdpExit_head_cell ζ n hk h3⟩, Q, Quiver.Path.nil, hz, fun _ => rfl,
          fun h => by simp at h, SdpAllFuture.nil, ?_⟩
        have hl : (p.cons e).length = p.length + 1 := rfl
        simp only [Quiver.Path.length_nil, Quiver.Path.length_cons]; omega
      · refine Or.inr ⟨z, c, Q, S.cons e, hz, ?_, ?_,
          (SdpAllFuture.cons hSf ⟨k, hk, h1⟩), ?_⟩
        · intro h; simp at h
        · intro _
          by_cases hS : S.length = 0
          · have := hS0 hS
            exact ⟨k, hk, by rw [h2, ← this]⟩
          · exact hSc (by omega)
        · have hl : (p.cons e).length = p.length + 1 := rfl
          have hl2 : (S.cons e).length = S.length + 1 := rfl
          omega

theorem sdpExit_onUpper_isUpper {s : KState} (hw : KState.WfP s) {v : ℕ} (h : OnUpper s v) :
    IsUpperBdyVtx s v := by
  rcases h with ⟨e, he, hv⟩ | hv
  · exact ⟨e, List.mem_append_left _ he, hv⟩
  · simp only [KState.urV, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨e, he, rfl⟩
    · exact ⟨s.active, List.mem_append_left _ hw.active_mem, Or.inr rfl⟩
    · exact ⟨e, List.mem_append_right _ he, Or.inr rfl⟩

/-- **Fact A.**  A cell vertex that is the tail of a future arrow lies on the upper boundary of the cell. -/
theorem sdpExit_futureTail_upper (ζ : ℕ → Step) (n : ℕ) {v : ℕ} (hv : v < (stageN ζ n).nv)
    (h : SdpFutureTail ζ n v) : IsUpperBdyVtx (stageN ζ n) v := by
  obtain ⟨k, hk, hkv⟩ := h
  have hw := (KState.good_stageN ζ k).inv.wf
  have h1 : OnUpper (stageN ζ k) v := by
    refine Or.inl ⟨lamId ζ k, hw.active_mem, Or.inl ?_⟩
    rw [← hkv, endId_eq_edge_ends ζ le_rfl false]; simp
  exact sdpExit_onUpper_isUpper (KState.good_stageN ζ n).inv.wf (onUpper_stageN hk.le h1 hv)

/-- A path of future arrows of `M_{0,∞}` is a path of the plane quiver `M_{n,∞}` of the same length. -/
theorem sdpExit_suffix_path (ξ : ℤ → Step) (n : ℕ) {c b : HalfPlane (shiftSeq ξ 0)}
    (S : Quiver.Path c b) (hS : SdpAllFuture (shiftSeq ξ 0) n S) :
    ∃ S' : Quiver.Path (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 c))
      (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 b)), S'.length = S.length := by
  induction S with
  | nil => exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b b' p e ih =>
    cases hS with
    | cons hp he =>
      obtain ⟨S'', hS''⟩ := ih hp
      obtain ⟨k, hk, hek⟩ := he
      have hch := (arrow_data e).choose_spec.1
      have hkk : (arrow_data e).choose = k := KState.lamId_inj _ (hch.symm.trans hek)
      have hn : (n : ℤ) ≤ (halfArrowFwd ξ 0 e).1 := by
        have : (halfArrowFwd ξ 0 e).1 = 0 + (((arrow_data e).choose : ℕ) : ℤ) := rfl
        rw [this, hkk]; omega
      let f : planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 b) ⟶
          planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 b') :=
        ⟨(halfArrowFwd ξ 0 e).1, hn, (halfArrowFwd ξ 0 e).2.2.1, (halfArrowFwd ξ 0 e).2.2.2⟩
      refine ⟨S''.cons f, ?_⟩
      have hl : (S''.cons f).length = S''.length + 1 := rfl
      have hl2 : (p.cons e).length = p.length + 1 := rfl
      omega

/-- The SDP distance in `M_{n,∞}` between boundary ids that are plane-equal to the ends of a path of future
arrows of `M_{0,∞}` is at most the length of that path. -/
theorem sdpExit_suffix_dist (ξ : ℤ → Step) (n : ℕ) {c b : HalfPlane (shiftSeq ξ 0)}
    (S : Quiver.Path c b) (hS : SdpAllFuture (shiftSeq ξ 0) n S)
    {a' b' : HalfPlane (shiftSeq ξ (n : ℤ))} (ha' : IsUsedId (shiftSeq ξ (n : ℤ)) a')
    (hb' : IsUsedId (shiftSeq ξ (n : ℤ)) b')
    (hca : planeVtxOf ξ (n : ℤ) a' =
      planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 c))
    (hbb : planeVtxOf ξ (n : ℤ) b' =
      planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 b)) :
    XDPKind.dist XDPKind.sdp a' b' ≤ (((S.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨S', hS'⟩ := sdpExit_suffix_path ξ n S hS
  rw [halfToPlane_dist_eq (halfToPlaneAt ξ (n : ℤ)) XDPKind.sdp a' b' ha' hb']
  show XDPKind.dist XDPKind.sdp (planeVtxOf ξ (n : ℤ) a') (planeVtxOf ξ (n : ℤ) b') ≤ _
  rw [hca, hbb]
  show ((DirectedDistances.sdp _ _ : ℕ∞) : WithBot ℕ∞) ≤ _
  refine WithBot.coe_le_coe.2 ?_
  refine (DirectedDistances.sdp_le_length S').trans ?_
  rw [hS']

theorem sdpExit_east_new {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n k : ℕ)
    (hk : (stageN ζ n).LR.length ≤ k) : (stageN ζ n).nv ≤ endId ζ (eta ζ k) true := by
  set N := eta ζ k with hN
  have hlt : k < (stageN ζ N).LR.length := (lt_LRn_iff_eta_le hR k N).2 le_rfl
  have hnN : n ≤ N := by
    by_contra hc
    have := (lt_LRn_iff_eta_le hR k n).2 (by omega)
    simp only [LRn] at this
    omega
  have he1 := lrEntry_eq ζ hlt
  have he2 := lrEntry_eta hR k
  rw [he1] at he2
  have he : (stageN ζ N).LR[k] = lamId ζ N := Option.some.inj he2
  have hend := endId_eq_edge_ends ζ (le_refl N) true
  simp only [ite_true] at hend
  rcases lr_head_new ζ n N hnN _ (List.getElem_mem hlt) with h | h
  · exfalso
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 h
    have h3 := lrEntry_eq ζ hi
    rw [hie, he] at h3
    have h4 := Option.some.inj ((lrEntry_eta hR i).symm.trans h3)
    have h5 : eta ζ i = eta ζ k := KState.lamId_inj ζ h4
    have h6 := eta_eq hR i
    have h7 := eta_eq hR k
    rw [h5] at h6
    omega
  · rw [hend, ← he]; exact h

end BipolarUniversality.Section7
