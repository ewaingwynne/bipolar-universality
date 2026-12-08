module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatLdpLowerCore
public import BipolarUniversality.Internal.Section7.CellLdpLowerFromProb

/-!
# Section 7: the deterministic core of Lemma 7.6 in the quadrant (hat) walk

Chosen route for the probability layer of Lemma 7.6 (see `HatLdpLowerProb.lean`): the restart is made **inside
the hat walk** `ζ` (law `P̂_0`, `L̂ ≥ 0`) at a deterministic hat time `j₀`, instead of inside the plain walk at a
stopping time.  The hat cell `stageN ζ k` (`k + 1 = τ̂_r`) contains the cell `stageN (shiftN j₀ ζ) N` of the
restarted hat steps as soon as `j₀ + N ≤ k` (`shift_cell_prefunctor`, `stageEmb`), and because `L̂ ≥ 0` the running
minimum of `L̂` is `0`: every record time `T` of `L̂` seen from `j₀` has its vertex `endId ζ (j₀ + T) false` on the
upper-left list of `stageN ζ j₀` (`ul_record_endId`; for `T = 0` it is the tail of the active edge), which the
root reaches along the upper-left chain (`ul_prefix_preach`).  So no hypothesis on the size of the drop is needed
(the condition `hZh` of the plain-walk core `hat_ldp_lower_det` is automatic here).

`hat_ldp_lower_quad`: if `L̂ ≥ 0`, `R̂` is unbounded below, `shiftN j₀ ζ ∈ LongFromEv N L0 m₀`, `j₀ + N ≤ k` and
`τ̂_r = k + 1`, then `LDP(root, sink) ≥ m₀` in the hat cell `stageN ζ k`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk

/-- A finite ladder time is a weak minimum time of `L`, strict for a positive ladder index (no hypothesis on
the walk). -/
theorem ladderT_record (ζ : ℕ → Step) : ∀ (k T : ℕ), ladderT ζ k = some T →
    (∀ i ≤ T, Lw1 ζ T ≤ Lw1 ζ i) ∧ (0 < k → ∀ i < T, Lw1 ζ T < Lw1 ζ i) := by
  intro k
  induction k with
  | zero =>
    intro T hT
    have : T = 0 := by simpa [ladderT] using hT.symm
    subst this
    exact ⟨fun i hi => by have : i = 0 := by omega
                          subst this; exact le_rfl, fun h => by omega⟩
  | succ k ih =>
    intro T' hT'
    simp only [ladderT] at hT'
    obtain ⟨T, hT, hd⟩ := Option.bind_eq_some_iff.1 hT'
    obtain ⟨hmin, -⟩ := ih T hT
    obtain ⟨h1, h2, h3⟩ := BipolarBusemann.Internal.Walk.descTime_spec hd
    have h2' : Lw1 ζ T' < Lw1 ζ T := h2
    have h3' : ∀ i, T < i → i < T' → Lw1 ζ T ≤ Lw1 ζ i := h3
    refine ⟨fun i hi => ?_, fun _ i hi => ?_⟩
    · rcases lt_trichotomy i T with h | h | h
      · have := hmin i (by omega); omega
      · subst h; omega
      · rcases Nat.lt_or_ge i T' with h' | h'
        · have := h3' i h h'; omega
        · have : i = T' := by omega
          subst this; exact le_rfl
    · rcases lt_trichotomy i T with h | h | h
      · have := hmin i (by omega); omega
      · subst h; omega
      · have := h3' i h hi; omega

/-- The last edge of a path of positive length is a present edge into its endpoint. -/
theorem hasIn_of_path_pos {s : KState} {a b : StageVtx s} (p : Path a b) (h : 0 < p.length) :
    HasInEdge s b.1 := by
  cases p with
  | nil => simp at h
  | cons q e => exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩

/-- For a walk with `L ≥ 0` the source of the upper-left chain is the root `endId ζ 0 false`. -/
theorem srcVtx_eq_root {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (n : ℕ) :
    srcVtx (stageN ζ n) = endId ζ 0 false := by
  have hg := KState.good_stageN ζ n
  have hLL : (stageN ζ n).LL = [] := by
    have h1 := (stageN_boundary_lengths ζ n).1
    have h2 : (0 : ℤ) ≤ (Finset.range (n + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).1) :=
      (Finset.le_inf'_iff _ _).2 fun j _ => hL j
    exact List.length_eq_zero_iff.1 (by omega)
  have hne : (stageN ζ n).UL ≠ [] := hg.inv.wf.ne
  have hpos : 0 < (stageN ζ n).UL.length := List.length_pos_iff.2 hne
  rw [endId_zero_false]
  have hL0 := hg.inv.L0 0 ((stageN ζ n).UL[0]'hpos) (List.getElem?_eq_getElem hpos)
  have := hL0.2 ⟨rfl, hLL⟩
  unfold srcVtx
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  simpa using this

/-- The record vertex `endId ζ (j₀ + T) false` of a weak record time `T` (strict if `T > 0`) of a walk with
`L ≥ 0` is reached from the root inside `stageN ζ j₀`. -/
theorem quad_record_preach {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (j₀ T : ℕ)
    (hrec : ∀ m, j₀ ≤ m → m < j₀ + T → Lw1 ζ (j₀ + T) < Lw1 ζ m) :
    PReach (stageN ζ j₀) (endId ζ 0 false) (endId ζ (j₀ + T) false) ∧
      endId ζ (j₀ + T) false < (stageN ζ j₀).nv := by
  have hg := KState.good_stageN ζ j₀
  have hwm0 : walkMin (Lw1 ζ) j₀ ≤ Lw1 ζ (j₀ + T) := by
    have h1 : walkMin (Lw1 ζ) j₀ ≤ Lw1 ζ 0 := Section7.walkMin_le (Lw1 ζ) (Nat.zero_le _)
    have h2 : Lw1 ζ 0 = 0 := by simp [Lw1, ZwalkN]
    have h3 : 0 ≤ Lw1 ζ (j₀ + T) := hL _
    omega
  obtain ⟨p, e0, he0, hend⟩ : ∃ p e0, (stageN ζ j₀).UL[p]? = some e0 ∧
      endId ζ (j₀ + T) false = ((stageN ζ j₀).edge e0).tail := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      have hne : (stageN ζ j₀).UL ≠ [] := hg.inv.wf.ne
      refine ⟨(stageN ζ j₀).UL.length - 1, (stageN ζ j₀).active, ?_, ?_⟩
      · unfold KState.active
        rw [← List.getLast?_eq_getElem?, List.getLast?_eq_getLast_of_ne_nil hne]
        simp
      · rw [Nat.add_zero, endId_false_eq']
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = Lw1 ζ (j₀ + T) - walkMin (Lw1 ζ) j₀ :=
        ⟨(Lw1 ζ (j₀ + T) - walkMin (Lw1 ζ) j₀).toNat, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨e0, he0, hend⟩ := ul_record_endId ζ j₀ T hT hrec hwm0 p hp
      exact ⟨p, e0, he0, hend⟩
  have hplt : p < (stageN ζ j₀).UL.length := (List.getElem?_eq_some_iff.1 he0).1
  have hpre := ul_prefix_preach hg hplt
  have hdrop : (((stageN ζ j₀).UL.drop p).headD 0) = e0 := by
    rw [List.drop_eq_getElem_cons hplt]
    simp only [List.headD_cons]
    exact Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans he0)
  rw [hdrop, srcVtx_eq_root hL j₀, ← hend] at hpre
  refine ⟨hpre, ?_⟩
  rw [hend]
  exact (hg.inv.wf.edge_lt (hg.inv.wf.ul_lt e0 (List.mem_of_getElem? he0))).1

/-- **Deterministic core of Lemma 7.6 in the hat walk.** -/
theorem hat_ldp_lower_quad {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r : ℕ} (hr : 1 ≤ r) {j₀ N L0 m₀ k : ℕ}
    (hfut : shiftN j₀ ζ ∈ LongFromEv N L0 m₀) (hin : j₀ + N ≤ k)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞))
    (x y : StageVtx (stageN ζ k)) (hx : x.1 = endId ζ 0 false) (hy : y.1 = endId ζ k true) :
    ((m₀ : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  obtain ⟨l, -, hlt, a, b, ha, hab⟩ := hfut
  obtain ⟨T, hTeq, hTN⟩ : ∃ T : ℕ, ladderTime l (phiL (shiftN j₀ ζ)) = (T : ℕ∞) ∧ T ≤ N := by
    obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hlt)
    exact ⟨T, hT.symm, by rw [← hT] at hlt; exact_mod_cast hlt⟩
  have hlad : ladderT (shiftN j₀ ζ) l = some T := (ladderT_iff_ladderTime (shiftN j₀ ζ) l T).2 hTeq
  have hTk : Tk (shiftN j₀ ζ) l = T := by simp [Tk, hlad]
  rw [hTk] at ha
  obtain ⟨-, hstrict⟩ := ladderT_record (shiftN j₀ ζ) l T hlad
  have hrec : ∀ m, j₀ ≤ m → m < j₀ + T → Lw1 ζ (j₀ + T) < Lw1 ζ m := by
    intro m hm1 hm2
    have hl : 0 < l := by
      by_contra hc
      have hl0 : l = 0 := by omega
      subst hl0
      have : T = 0 := by simpa [ladderT] using hlad.symm
      omega
    have h := hstrict hl (m - j₀) (by omega)
    rw [Lw1_shiftN, Lw1_shiftN, show j₀ + (m - j₀) = m by omega] at h
    omega
  obtain ⟨hpre, hvlt⟩ := quad_record_preach hL j₀ T hrec
  -- the restarted cell inside the hat cell
  obtain ⟨F, hF⟩ := shift_cell_prefunctor (shiftN j₀ ζ) ζ j₀ (fun n => rfl) N
  have hFa : (F.obj a).1 = endId ζ (j₀ + T) false := hF T false a hTN ha
  have hj₀k : j₀ ≤ k := by omega
  set E := stageEmb ζ hin with hE
  set E₀ := stageEmb ζ hj₀k with hE₀
  have hg := KState.good_stageN ζ j₀
  set x₁ : StageVtx (stageN ζ j₀) := ⟨endId ζ 0 false, by
    rw [endId_zero_false]; have := hg.inv.nv2; omega⟩ with hx₁
  set w₁ : StageVtx (stageN ζ j₀) := ⟨endId ζ (j₀ + T) false, hvlt⟩ with hw₁
  have hr₁ : Quiver.Reachable x₁ w₁ := reachable_of_preach hg.inv.wf x₁ w₁ hpre
  have hxe : x = E₀.obj x₁ := Subtype.ext (by rw [hx]; rfl)
  have hue : E.obj (F.obj a) = E₀.obj w₁ := Subtype.ext (by
    show (F.obj a).1 = endId ζ (j₀ + T) false
    exact hFa)
  have hxu : Quiver.Reachable x (E.obj (F.obj a)) := by
    rw [hxe, hue]; exact reachable_map E₀ hr₁
  have hxedge : HasOutEdge (stageN ζ k) x.1 ∨ HasInEdge (stageN ζ k) x.1 := by
    rw [hx]; exact hasEdge_endId ζ (Nat.zero_le k) false
  refine le_trans hab ?_
  simp only [XDPKind.dist, DirectedDistances.ldp]
  refine iSup_le fun p => ?_
  obtain ⟨p1⟩ := hxu
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · obtain ⟨p3⟩ := hat_reach_sink hR hr hk x y hy hxedge
    have hlen := le_dist_ldp_of_path p3
    refine le_trans ?_ hlen
    rw [h0]
    exact_mod_cast Nat.zero_le _
  · set P := E.mapPath (F.mapPath p) with hP
    have hPl : P.length = p.length := by rw [hP, mapPath_length, mapPath_length]
    have hin' : HasInEdge (stageN ζ k) (E.obj (F.obj b)).1 := hasIn_of_path_pos P (by rw [hPl]; exact hpos)
    obtain ⟨p3⟩ := hat_reach_sink hR hr hk (E.obj (F.obj b)) y hy (Or.inr hin')
    have hlen := le_dist_ldp_of_path ((p1.comp P).comp p3)
    refine le_trans ?_ hlen
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp, hPl]
    exact_mod_cast (by omega : p.length ≤ p1.length + p.length + p3.length)

end BipolarUniversality.Section7

end
