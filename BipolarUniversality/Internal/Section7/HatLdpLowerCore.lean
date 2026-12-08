module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatLdpLowerLift
public import BipolarUniversality.Internal.Section7.HatLdpLowerRecord
public import BipolarUniversality.Internal.Section7.HatLdpLowerShift
public import BipolarUniversality.Internal.Section7.HatLdpLowerSink
public import BipolarBusemann.Internal.Section4.BR2QCanon
public import BipolarBusemann.Internal.Section4.BR2QDict

/-!
# Section 7: the deterministic core of Lemma 7.6

`hat_ldp_lower_det`: restart at a time `s` of an `S_1`-block, a strict record time `T` of `L` seen from `s`
whose level stays above the block start (`L(NRk k0) ≤ L(s + T)`: the record vertex lies in the matched part
`Zh` of the upper-left list, `hat_record_vertex`), and a long path of the restarted cell `M_{s, s+N}` from the
record vertex.  If `s + N < η(ω, r)`, the path lifts to the hat cell and gives `LDP(root, sink) ≥ m₀` in
`M̂(r)`.

Remark: the hypothesis "hat `UL` longer than the drop" is not sufficient; the hat upper-left list is
`Ph ++ Zh` with `|Zh| = L(s) - L(NRk k0) + 1` and only the `Zh` part is a plain boundary, hence the hypothesis
`hZh`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.Quadrant

variable {ξ : ℤ → Step}

local notation "ω₀" => shiftSeq ξ ((0 : ℕ) : ℤ)

theorem le_dist_ldp_of_path {V : Type*} [Quiver V] {a b : V} (p : Path a b) :
    (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp a b :=
  DirectedDistances.length_le_ldp p

/-- A hat end vertex `endId ζ i σ` (`i ≤ k`) carries a present edge of the stage `k`. -/
theorem hasEdge_endId (ζ : ℕ → Step) {i k : ℕ} (hi : i ≤ k) (σ : Bool) :
    HasOutEdge (stageN ζ k) (endId ζ i σ) ∨ HasInEdge (stageN ζ k) (endId ζ i σ) := by
  have hlt : lamId ζ i < (stageN ζ k).E.length :=
    lt_of_lt_of_le (KState.lamId_lt ζ i) (KState.stageN_E_mono ζ hi)
  have hp : ((stageN ζ k).edge (lamId ζ i)).missing = false :=
    KState.stageN_present ζ hi (KState.lamId_lt ζ i) (KState.lamId_present ζ i)
  rw [endId_eq_edge_ends ζ hi σ]
  cases σ
  · exact Or.inl ⟨_, hlt, hp, rfl⟩
  · exact Or.inr ⟨_, hlt, hp, rfl⟩

theorem reachable_map {V W : Type*} [Quiver V] [Quiver W] (F : V ⥤q W) {a b : V}
    (h : Quiver.Reachable a b) : Quiver.Reachable (F.obj a) (F.obj b) := by
  obtain ⟨p⟩ := h
  exact ⟨F.mapPath p⟩

/-- **Core chain.**  Hat root reaches the hat vertex `endId Ẑ i σ`, and a plain path of the stage `N0` starts at
its image; then the hat cell contains a root-to-sink path at least as long. -/
theorem hat_core_chain (hc : CmpCtx ξ 0) {N0 k r i : ℕ} (σ : Bool) (hr : 1 ≤ r)
    (hk : hatTauR r (Zhat (ω₀)) = ((k + 1 : ℕ) : ℕ∞))
    (hNk : nS (ω₀) N0 ≤ k) (hi : i ≤ nS (ω₀) N0)
    (hrid : HatRid ξ 0 N0 (endId (Zhat (ω₀)) i σ))
    (hroot : ∃ (n1 : ℕ) (_ : n1 ≤ k) (x₁ w₁ : StageVtx (stageN (Zhat (ω₀)) n1)),
      x₁.1 = endId (Zhat (ω₀)) 0 false ∧
      w₁.1 = endId (Zhat (ω₀)) i σ ∧ Quiver.Reachable x₁ w₁)
    {c d : StageVtx (stageN (ω₀) N0)}
    (hcv : c.1 = endId (ω₀) (jdict (ω₀) i) σ)
    (p : Quiver.Path c d)
    (x y : StageVtx (stageN (Zhat (ω₀)) k))
    (hx : x.1 = endId (Zhat (ω₀)) 0 false)
    (hy : y.1 = endId (Zhat (ω₀)) k true) :
    (((p.length : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hc.hL hc.hR N0
  have hjd : jdict ω₀ i ≤ N0 := jdict_le_of_le_nS ω₀ hi
  set û : StageVtx (stageN (Zhat ω₀) (nS ω₀ N0)) := ⟨endId (Zhat ω₀) i σ, canon_endId_lt _ _ hi σ⟩ with hû
  have hobj : (dictPrefunctor hd).obj û = c := by
    apply Subtype.ext
    show ν (endId (Zhat ω₀) i σ) = c.1
    rw [hcv, canon_endId hd hC hi hjd σ]
  obtain ⟨ŵ, q, hql, hobjw, hrw⟩ := hat_lift_path hc hd hC p û hrid hobj
  set E := stageEmb (Zhat ω₀) hNk with hE
  obtain ⟨n1, hn1, x₁, w₁, hx₁, hw₁, hreach⟩ := hroot
  have hR1 := reachable_map (stageEmb (Zhat ω₀) hn1) hreach
  have hxe : x = (stageEmb (Zhat ω₀) hn1).obj x₁ := Subtype.ext (by rw [hx, ← hx₁]; rfl)
  have hue : E.obj û = (stageEmb (Zhat ω₀) hn1).obj w₁ := Subtype.ext (by
    show endId (Zhat ω₀) i σ = w₁.1
    rw [hw₁])
  have hxu : Quiver.Reachable x (E.obj û) := by rw [hxe, hue]; exact hR1
  have hwcarry : HasOutEdge (stageN (Zhat ω₀) k) (E.obj ŵ).1 ∨ HasInEdge (stageN (Zhat ω₀) k) (E.obj ŵ).1 := by
    obtain ⟨i', σ', hi', hiu, -⟩ := hrw
    have : (E.obj ŵ).1 = endId (Zhat ω₀) i' σ' := hiu.symm
    rw [this]
    exact hasEdge_endId (Zhat ω₀) (hi'.trans hNk) σ'
  have hwy : Quiver.Reachable (E.obj ŵ) y :=
    hat_reach_sink (hR_Zhat hc.hL hc.hR) hr hk (E.obj ŵ) y hy hwcarry
  obtain ⟨p1⟩ := hxu
  obtain ⟨p3⟩ := hwy
  have hlen := le_dist_ldp_of_path ((p1.comp (E.mapPath q)).comp p3)
  refine le_trans ?_ hlen
  rw [Quiver.Path.length_comp, Quiver.Path.length_comp, mapPath_length, hql]
  exact_mod_cast (by omega : p.length ≤ p1.length + p.length + p3.length)


/-- The record vertex is a reachable hat vertex, reached from the hat root along the hat upper-left chain. -/
theorem hat_record_vertex (hc : CmpCtx ξ 0) {s T k0 : ℕ} (hT : 0 < T)
    (hblk1 : NRk ω₀ k0 ≤ s) (hblk2 : s < NLk ω₀ k0)
    (hlt : ∀ m, s ≤ m → m < s + T → Lw1 ω₀ (s + T) < Lw1 ω₀ m)
    (hZh : Lw1 ω₀ (NRk ω₀ k0) ≤ Lw1 ω₀ (s + T)) :
    ∃ (i : ℕ) (σ : Bool), i ≤ nS ω₀ s ∧ HatRid ξ 0 s (endId (Zhat ω₀) i σ) ∧
      (∃ x₁ w₁ : StageVtx (stageN (Zhat ω₀) (nS ω₀ s)),
        x₁.1 = endId (Zhat ω₀) 0 false ∧ w₁.1 = endId (Zhat ω₀) i σ ∧ Quiver.Reachable x₁ w₁) ∧
      endId ω₀ (s + T) false = endId ω₀ (jdict ω₀ i) σ := by
  obtain ⟨ι, ν, hd, -, P, Ph, Zh, hUL, hULh, hlen, hC⟩ :=
    ((matchQ_all hc.hL hc.hR k0).1 s hblk1 hblk2)
  have hwm : walkMin (Lw1 ω₀) s ≤ Lw1 ω₀ (NRk ω₀ k0) := walkMin_le (Lw1 ω₀) hblk1
  have hge : walkMin (Lw1 ω₀) s ≤ Lw1 ω₀ (s + T) := le_trans hwm hZh
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = Lw1 ω₀ (s + T) - walkMin (Lw1 ω₀) s :=
    ⟨(Lw1 ω₀ (s + T) - walkMin (Lw1 ω₀) s).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨e0, he0, hend⟩ := ul_record_endId ω₀ s T hT hlt hge p hp
  have hULlen := UL_length_eq ω₀ s
  rw [hUL] at hULlen he0
  simp only [List.length_append, List.length_map] at hULlen
  have hPle : P.length ≤ p := by omega
  obtain ⟨q, hq⟩ : ∃ q, p = P.length + q := ⟨p - P.length, by omega⟩
  rw [hq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map] at he0
  obtain ⟨a0, ha0, hia0⟩ : ∃ a0, Zh[q]? = some a0 ∧ ι a0 = e0 := by
    cases hz : Zh[q]? with
    | none => rw [hz] at he0; simp at he0
    | some a0 => rw [hz] at he0; exact ⟨a0, rfl, Option.some.inj he0⟩
  have hqlt : q < Zh.length := (List.getElem?_eq_some_iff.1 ha0).1
  -- hat upper-left list
  have hgh := KState.good_stageN (Zhat ω₀) (nS ω₀ s)
  have hjlt : Ph.length + q < (stageN (Zhat ω₀) (nS ω₀ s)).UL.length := by
    rw [hULh]; simp; omega
  have hjget : (stageN (Zhat ω₀) (nS ω₀ s)).UL[Ph.length + q]? = some a0 := by
    rw [hULh, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ha0
  have ha0mem : a0 ∈ (stageN (Zhat ω₀) (nS ω₀ s)).UL := List.mem_of_getElem? hjget
  have ha0lt : a0 < (stageN (Zhat ω₀) (nS ω₀ s)).E.length := hgh.inv.wf.ul_lt a0 ha0mem
  have herec := hd.erec a0 ha0lt
  rw [hia0] at herec
  have htail : ((stageN ω₀ s).edge e0).tail = ν ((stageN (Zhat ω₀) (nS ω₀ s)).edge a0).tail := by
    rw [herec]
  -- reachability from the hat root
  have hpre := ul_prefix_preach hgh hjlt
  have hdrop : (((stageN (Zhat ω₀) (nS ω₀ s)).UL.drop (Ph.length + q)).headD 0) = a0 := by
    rw [List.drop_eq_getElem_cons hjlt]
    simp only [List.headD_cons]
    exact Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans hjget)
  rw [hdrop] at hpre
  have hsrc : srcVtx (stageN (Zhat ω₀) (nS ω₀ s)) = endId (Zhat ω₀) 0 false := by
    rw [endId_zero_false]
    have hL0 := hgh.inv.L0 0 ((stageN (Zhat ω₀) (nS ω₀ s)).UL[0]'(by omega))
      (List.getElem?_eq_getElem (by omega) )
    unfold srcVtx
    have := (hL0.2 ⟨rfl, hd.LL⟩)
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega)]
    simpa using this
  rw [hsrc] at hpre
  have hrid := hatRid_of_preach hc (hatRid_root hc s) hpre
  obtain ⟨i, σ, hi, hiu, hreach⟩ := hrid
  refine ⟨i, σ, hi, ⟨i, σ, hi, rfl, hreach⟩, ?_, ?_⟩
  · refine ⟨⟨endId (Zhat ω₀) 0 false, canon_endId_lt _ _ (Nat.zero_le _) false⟩,
      ⟨endId (Zhat ω₀) i σ, canon_endId_lt _ _ hi σ⟩, rfl, rfl, ?_⟩
    refine reachable_of_preach hgh.inv.wf _ _ ?_
    show PReach _ (endId (Zhat ω₀) 0 false) (endId (Zhat ω₀) i σ)
    rw [hiu]; exact hpre
  · have hjd : jdict ω₀ i ≤ s := jdict_le_of_le_nS ω₀ hi
    rw [hend, htail, canon_endId hd hC hi hjd σ, hiu]


theorem nS_le_of_lt_jdict (hc : CmpCtx ξ 0) {r k M : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r (Zhat ω₀) = ((k + 1 : ℕ) : ℕ∞)) (hM : M < eta ω₀ r) : nS ω₀ M ≤ k := by
  classical
  have hRz := hR_Zhat hc.hL hc.hR
  rw [hatTauR_eq_eta hRz r hr] at hk
  have hk' : eta (Zhat ω₀) r = k + 1 := by exact_mod_cast hk
  have hj := jdict_eta_Zhat hc.hL hc.hR r
  rw [hk'] at hj
  have hjd : jdict ω₀ (k + 1) = ph ω₀ k + 1 := by simp [jdict]
  have hle : M ≤ ph ω₀ k := by omega
  have h2 : Nat.count (· ∈ IdxSet ω₀) (ph ω₀ k) = k :=
    Nat.count_nth_of_infinite (idxSet_infinite hc.hL hc.hR) k
  have := Nat.count_monotone (· ∈ IdxSet ω₀) hle
  unfold nS
  omega

theorem Lw1_shiftN (ω : ℕ → Step) (s m : ℕ) :
    Lw1 (BipolarBusemann.Infrastructure.Walk.shiftN s ω) m = Lw1 ω (s + m) - Lw1 ω s := by
  have := ZwalkN_add_shiftN ω s m
  simp only [Lw1]
  rw [this]
  simp

/-- **Deterministic core of Lemma 7.6** (`hat_ldp_lower_det`). -/
theorem hat_ldp_lower_det (ω : ℕ → Step) (hω : ω = shiftSeq ξ ((0 : ℕ) : ℤ)) (hc : CmpCtx ξ 0)
    {r : ℕ} (hr : 1 ≤ r) {s T N m₀ k0 : ℕ} (hT : 0 < T) (hTN : T ≤ N)
    (hblk1 : NRk ω k0 ≤ s) (hblk2 : s < NLk ω k0)
    (hrec : ∀ m, s ≤ m → m < s + T → Lw1 ω (s + T) < Lw1 ω m)
    (hZh : Lw1 ω (NRk ω k0) ≤ Lw1 ω (s + T))
    (a b : StageVtx (stageN (BipolarBusemann.Infrastructure.Walk.shiftN s ω) N))
    (ha : a.1 = endId (BipolarBusemann.Infrastructure.Walk.shiftN s ω) T false)
    (hab : ((m₀ : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp a b)
    (hin : s + N < eta ω r) {k : ℕ} (hk : hatTauR r (Zhat ω) = ((k + 1 : ℕ) : ℕ∞))
    (x y : StageVtx (stageN (Zhat ω) k)) (hx : x.1 = endId (Zhat ω) 0 false)
    (hy : y.1 = endId (Zhat ω) k true) :
    ((m₀ : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  subst hω
  obtain ⟨i, σ, hi, hrid, hroot, hend⟩ := hat_record_vertex hc hT hblk1 hblk2 hrec hZh
  have hNk : nS ω₀ (s + N) ≤ k := nS_le_of_lt_jdict hc hr hk hin
  have hi' : i ≤ nS ω₀ (s + N) := hi.trans (nS_mono _ (Nat.le_add_right s N))
  obtain ⟨F, hF⟩ := shift_cell_prefunctor (BipolarBusemann.Infrastructure.Walk.shiftN s ω₀) ω₀ s
    (fun n => rfl) N
  have hFa : (F.obj a).1 = endId ω₀ (s + T) false := hF T false a hTN ha
  refine le_trans hab ?_
  simp only [XDPKind.dist, DirectedDistances.ldp]
  refine iSup_le fun p => ?_
  obtain ⟨x₁, w₁, hx₁, hw₁, hr₁⟩ := hroot
  refine hat_core_chain hc (N0 := s + N) σ hr hk hNk hi'
    (hatRid_mono ξ 0 (Nat.le_add_right s N) hrid) ?_ (c := F.obj a) (d := F.obj b)
    (by rw [hFa, hend]) (F.mapPath p) x y hx hy |>.trans' (by rw [mapPath_length])
  exact ⟨nS ω₀ s, (nS_mono _ (Nat.le_add_right s N)).trans hNk, x₁, w₁, hx₁, hw₁, hr₁⟩

end BipolarUniversality.Section7
end
