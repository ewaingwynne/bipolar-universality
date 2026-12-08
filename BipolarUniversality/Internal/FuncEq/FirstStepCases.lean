/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.FirstStepZero

/-!
# First-step analysis, part 4: Cases 1 and 2 at the level of Busemann increments (packet P7)

Deterministic (given the good events) identifications of `S = X(1) - Y(1)` of `M_{0,∞}` with Busemann
quantities of the shifted map `M_{1,∞}`, by transporting eventual east-boundary increments
(`evInc_transport`, locality from every vertex other than `x_0`):

* `case2_sub`: first step `face 0 y`: `S = X'(y+1) - Y'(1)`;
* `case1_sub`: first step `east` and the shifted walk exits through `E^1_{ij}`:
  `S = -X'(-1) + (Z'(0) - Z'(1))`, i.e. `A + B + C` of the shifted map.

Vertex-level ingredients: `endId_east_of_stack` (a stack-discipline form of Property 4, vertex part),
`endId_one_false_of_east`, locality `futureOnlyFrom_one`, and `samePlane_of_endId`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
  MeasureTheory BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

theorem endId_east_of_stack (ζ : ℕ → Step) (i N : ℕ) (hlt : i < N)
    (hN : ζ (N - 1) = Step.east) (hv : Rw2 ζ N = Rw2 ζ i - 1)
    (hle : ∀ m, i ≤ m → m ≤ N - 1 → Rw2 ζ i ≤ Rw2 ζ m) :
    endId ζ N false = endId ζ i true := by
  obtain ⟨d, hd⟩ : ∃ d, N - 1 = i + d := ⟨N - 1 - i, by omega⟩
  obtain ⟨Y, hY, hlen, hLRe⟩ := ur_stack ζ i d (fun m h1 h2 => hle m h1 (by omega))
  rw [← hd] at hY hlen hLRe
  have hRN : Rw2 ζ (N - 1) = Rw2 ζ i := by
    have a1 := Rw2_succ ζ (N - 1)
    rw [show N - 1 + 1 = N by omega, hN] at a1
    simp only [Step.vec] at a1
    omega
  have hY0 : Y = [] := by
    rw [hRN] at hlen; simpa using hlen
  rw [hY0, List.nil_append] at hY
  have hI1 := inv_stageN ζ (N - 1)
  have hI2 := inv_stageN ζ i
  have hle' : i ≤ N - 1 := by omega
  have hactive : ((stageN ζ (N - 1)).edge (stageN ζ (N - 1)).active).head =
      ((stageN ζ i).edge (stageN ζ i).active).head := by
    have hs1 := sink_stageN ζ (N - 1)
    have hs2 := sink_stageN ζ i
    cases hU : (stageN ζ i).UR with
    | nil =>
      have hU' : (stageN ζ (N - 1)).UR = [] := by rw [hY, hU]
      unfold sinkV at hs1 hs2
      rw [hU'] at hs1; rw [hU] at hs2
      simp only [List.getLast?_nil, Option.map_none, Option.getD_none] at hs1 hs2
      rw [hs1, hs2]
      unfold lrV
      rw [hLRe]
      exact congrArg (fun o => o.getD 0) (getLast_head_congr
        (l := (stageN ζ i).LR) (g := fun f => ((stageN ζ (N - 1)).edge f).head)
        (g' := fun f => ((stageN ζ i).edge f).head) fun f hf =>
        (stage_end_persist ζ hle' (hI2.wf.lt f (by simp [hf]))).2)
    | cons e u =>
      have hU' : (stageN ζ (N - 1)).UR = e :: u := by rw [hY, hU]
      have he : e < (stageN ζ i).E.length := hI2.wf.lt e (by simp [hU])
      rw [← active_head_of_ur hI1 hU', ← active_head_of_ur hI2 hU]
      exact (stage_end_persist ζ hle' he).1
  have hs : stageN ζ N = (stageN ζ (N - 1)).stepEast := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, stageN_succ413, hN]
    rfl
  unfold endId
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hs, east_active_tail hI1, hactive]


theorem endId_one_false_of_east (ζ : ℕ → Step) (hz : ζ 0 = Step.east) :
    endId ζ 1 false = endId ζ 0 true := by
  have hI := inv_stageN ζ 0
  have hs : stageN ζ 1 = (stageN ζ 0).stepEast := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, stageN_succ413, hz]; rfl
  unfold endId
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [hs, east_active_tail hI]

theorem endId_true_ne_zero (ζ : ℕ → Step) (k : ℕ) : endId ζ k true ≠ endId ζ 0 false := by
  rw [endId_zero_false]
  intro h
  have := source_no_in ζ (e := lamId ζ k) ⟨_, rfl⟩
  rw [edgeEnd_lamId, h] at this
  exact this rfl

theorem quot_true_ne_root (ξ : ℤ → Step) (k : ℕ) :
    (Quot.mk (Glue ξ) ((0 : ℤ) + k, true) : Vtx ξ) ≠ rootVtx ξ := by
  intro h
  have h' : (Quot.mk (Glue ξ) ((0 : ℤ) + k, true) : Vtx ξ) = Quot.mk (Glue ξ) ((0 : ℤ) + (0 : ℕ), false) := by
    simpa [rootVtx] using h
  exact endId_true_ne_zero (shiftSeq ξ 0) k ((quot_eq_iff_endId ξ 0 k 0 true false).1 h')

theorem futureOnlyFrom_one {ξ : ℤ → Step} {v : Vtx ξ} (hv : v ≠ rootVtx ξ) :
    FutureOnlyFrom ξ 1 (v : PlaneSubV ξ {t : ℤ | 0 ≤ t}) := by
  intro c d ⟨p⟩ j
  by_contra hj
  have hj0 : j.1 = 0 := by
    have h1 : (0 : ℤ) ≤ j.1 := j.2.1
    have h2 : ¬ ((1 : ℕ) : ℤ) ≤ j.1 := hj
    omega
  have hc : c = rootVtx ξ := by
    have := j.2.2.1
    rw [hj0] at this
    exact this.symm
  subst hc
  exact hv (path_to_root p)

theorem samePlane_of_endId (ξ : ℤ → Step) (m : ℕ) (k k' : ℕ) (σ σ' : Bool)
    (h : endId (shiftSeq ξ 0) (m + k) σ = endId (shiftSeq ξ 0) k' σ') :
    SamePlaneVtx ξ m (endId (shiftSeq ξ 0) k' σ') (endId (shiftSeq ξ (m : ℤ)) k σ) := by
  refine ⟨⟨k', σ', rfl⟩, ⟨k, σ, rfl⟩, ?_⟩
  rw [planeVtxOf_endId, planeVtxOf_endId]
  have := (quot_eq_iff_endId ξ 0 (m + k) k' σ σ').2 h
  rw [← this]
  congr 2
  push_cast; ring


/-! ### Increments from the good events -/

theorem evInc_x {X : XDPKind} {ζ : ℕ → Step} (hBG : BusGood X ζ) {k k' : ℤ} {a a' : ℕ}
    (ha : xk ζ k = some a) (ha' : xk ζ k' = some a') :
    EvInc X ζ a' a (busLim X ζ k' - busLim X ζ k) := by
  have e := evInc_of_isBusemann hBG.2.1 hBG.2.2 ⟨k, Set.mem_univ k⟩ ⟨k', Set.mem_univ k'⟩
  have h1 : hpNat (xkVtx ζ k) = a := by simp [xkVtx, ha]
  have h2 : hpNat (xkVtx ζ k') = a' := by simp [xkVtx, ha']
  simp only [h1, h2] at e
  exact e

theorem evInc_y {X : XDPKind} {ζ : ℕ → Step} (hYG : YGood X ζ) {k k' : ℕ} {a a' : ℕ}
    (ha : yVtx ζ k = some a) (ha' : yVtx ζ k' = some a') :
    EvInc X ζ a' a (busLimY X ζ k' - busLimY X ζ k) := by
  have e := evInc_of_isBusemann hYG.1 hYG.2 ⟨(k : ℤ), Set.mem_Ici.2 (by positivity)⟩
    ⟨(k' : ℤ), Set.mem_Ici.2 (by positivity)⟩
  have h1 : hpNat (yFam ζ (k : ℤ)) = a := by simp [yFam, ha]
  have h2 : hpNat (yFam ζ (k' : ℤ)) = a' := by simp [yFam, ha']
  simp only [h1, h2, Int.toNat_natCast] at e
  exact e

theorem evInc_z {X : XDPKind} {ζ : ℕ → Step} (hZG : ZGood X ζ) {k k' : ℕ} {a a' : ℕ}
    (ha : zVtx ζ k = some a) (ha' : zVtx ζ k' = some a') :
    EvInc X ζ a' a (busLimZ X ζ k' - busLimZ X ζ k) := by
  have e := evInc_of_isBusemann hZG.1 hZG.2 ⟨(k : ℤ), Set.mem_Ici.2 (by positivity)⟩
    ⟨(k' : ℤ), Set.mem_Ici.2 (by positivity)⟩
  have h1 : hpNat (zFam ζ (k : ℤ)) = a := by simp [zFam, ha]
  have h2 : hpNat (zFam ζ (k' : ℤ)) = a' := by simp [zFam, ha']
  simp only [h1, h2, Int.toNat_natCast] at e
  exact e

/-! ### Case 2: first step `face 0 y` -/

theorem eta_east_step {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (T : ℕ) (hT : 0 < T) :
    0 < eta ζ T ∧ Rw2 ζ (eta ζ T) = -(T : ℤ) ∧ Rw2 ζ (eta ζ T - 1) = -(T : ℤ) + 1 ∧
      ζ (eta ζ T - 1) = Step.east := by
  obtain ⟨he1, he2⟩ := eta_spec hR T
  have he0 : 0 < eta ζ T := by
    rcases Nat.eq_zero_or_pos (eta ζ T) with h0 | h
    · rw [h0] at he1
      have : Rw2 ζ 0 = 0 := by simp [Rw2, ZwalkN]
      omega
    · exact h
  have h2 := he2 (eta ζ T - 1) (by omega)
  have h3 := Rw2_step_ge ζ (eta ζ T - 1)
  rw [show eta ζ T - 1 + 1 = eta ζ T by omega] at h3
  have h4 : Rw2 ζ (eta ζ T) = -(T : ℤ) := by omega
  have h5 : Rw2 ζ (eta ζ T - 1) = -(T : ℤ) + 1 := by omega
  refine ⟨he0, h4, h5, Rw2_step_eq_east ?_⟩
  rw [show eta ζ T - 1 + 1 = eta ζ T by omega]
  omega

theorem case2_sub {X : XDPKind} {ξ : ℤ → Step}
    (hBG : BusGood X (shiftSeq ξ 0)) (hYG : YGood X (shiftSeq ξ 0))
    (hBG1 : BusGood X (shiftSeq ξ ((1 : ℕ) : ℤ))) (hYG1 : YGood X (shiftSeq ξ ((1 : ℕ) : ℤ)))
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) {y : ℕ}
    (hz : shiftSeq ξ 0 0 = Step.face 0 y) :
    busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 =
      busLim X (shiftSeq ξ ((1 : ℕ) : ℤ)) ((y + 1 : ℕ) : ℤ) - busLimY X (shiftSeq ξ ((1 : ℕ) : ℤ)) 1 := by
  set ζ := shiftSeq ξ 0 with hζ
  have hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c := hBG.1
  have h1 : shiftSeq ξ ((1 : ℕ) : ℤ) = shiftN 1 ζ := shiftSeq_natCast ξ 1
  have hR1 : ∀ c : ℤ, ∃ m, Rw2 (shiftN 1 ζ) m ≤ c := hR_shiftN hR 1
  have hpos : ∀ m ≤ 1, 0 ≤ (ZwalkN ζ m).1 := by
    intro m hm
    interval_cases m
    · simp [ZwalkN]
    · simp [ZwalkN, hz, Step.vec]
  have h0 : (ZwalkN ζ 1).1 = 0 := by simp [ZwalkN, hz, Step.vec]
  obtain ⟨t0, hy1, hy1'⟩ := yVtx_shift hL hR hpos h0
  have hx1 := xk_one_eq hR
  set η := eta (shiftN 1 ζ) (y + 1) with hη
  have hxk1 : xk (shiftSeq ξ ((1 : ℕ) : ℤ)) ((y + 1 : ℕ) : ℤ) = some (endId (shiftN 1 ζ) η false) := by
    rw [h1]; exact xk_pos hR1 (by omega)
  have hRy : Rw2 ζ 1 = y := by rw [Rw2_succ, hz]; simp [Rw2, ZwalkN, Step.vec]
  obtain ⟨hη0, hηR, -, hηe⟩ := eta_east_step hR1 (y + 1) (by omega)
  have hRs : ∀ t, Rw2 (shiftN 1 ζ) t = Rw2 ζ (1 + t) - Rw2 ζ 1 := Rw2_shiftN ζ 1
  have hvert : endId ζ (1 + η) false = endId ζ 0 true := by
    refine endId_east_of_stack ζ 0 (1 + η) (by omega) ?_ ?_ ?_
    · have := hηe
      rw [show 1 + η - 1 = 1 + (η - 1) by omega]
      simpa [shiftN] using this
    · have := hRs η
      rw [hηR] at this
      have h00 : Rw2 ζ 0 = 0 := by simp [Rw2, ZwalkN]
      omega
    · intro m _ hm
      have h00 : Rw2 ζ 0 = 0 := by simp [Rw2, ZwalkN]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact le_rfl
      · obtain ⟨t, rfl⟩ : ∃ t, m = 1 + t := ⟨m - 1, by omega⟩
        have := (eta_spec hR1 (y + 1)).2 t (by omega)
        have := hRs t
        omega
  have hη' : eta (shiftSeq ξ ((1 : ℕ) : ℤ)) (y + 1) = η := by rw [h1]
  have hy1'' : yVtx (shiftSeq ξ ((1 : ℕ) : ℤ)) 1 = some (endId (shiftSeq ξ ((1 : ℕ) : ℤ)) t0 true) := by
    rw [h1]; exact hy1'
  have hxk1' : xk (shiftSeq ξ ((1 : ℕ) : ℤ)) ((y + 1 : ℕ) : ℤ) =
      some (endId (shiftSeq ξ ((1 : ℕ) : ℤ)) η false) := by rw [hxk1, h1]
  have e1 := evInc_x hBG1 (xk_zero _) hxk1'
  have e2 := evInc_y hYG1 (k := 0) (k' := 1) rfl hy1''
  have e3 := e1.add e2.neg
  have Sb := samePlane_of_endId ξ 1 η 0 false true hvert
  have Sa := samePlane_of_endId ξ 1 t0 (1 + t0) true true rfl
  have Fb : FutureOnlyFrom ξ 1 (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 true))) := by
    have : planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 true)) =
        (Quot.mk (Glue ξ) ((0 : ℤ) + ((0 : ℕ) : ℤ), true) : Vtx ξ) := planeVtxOf_endId ξ 0 0 true
    rw [this]; exact futureOnlyFrom_one (quot_true_ne_root ξ 0)
  have Fa : FutureOnlyFrom ξ 1 (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (1 + t0) true))) := by
    have : planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (1 + t0) true)) =
        (Quot.mk (Glue ξ) ((0 : ℤ) + ((1 + t0 : ℕ) : ℤ), true) : Vtx ξ) := planeVtxOf_endId ξ 0 (1 + t0) true
    rw [this]; exact futureOnlyFrom_one (quot_true_ne_root ξ (1 + t0))
  have e4 := evInc_transport (m := 1) hR Fb Fa Sb Sa e3
  rw [sub_eq_of_evInc hBG hYG hx1 hy1 e4]
  rw [busLim_zero', busLimY_zero']
  ring


/-! ### Case 1: first step `east`, shifted walk in `E^1_{ij}` -/

theorem case1_sub {X : XDPKind} {ξ : ℤ → Step}
    (hBG : BusGood X (shiftSeq ξ 0)) (hYG : YGood X (shiftSeq ξ 0))
    (hBG1 : BusGood X (shiftSeq ξ ((1 : ℕ) : ℤ))) (hZG1 : ZGood X (shiftSeq ξ ((1 : ℕ) : ℤ)))
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c)
    (hz : shiftSeq ξ 0 0 = Step.east) {n i j : ℕ}
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN (shiftN 1 (shiftSeq ξ 0)) m).1)
    (hLn : (ZwalkN (shiftN 1 (shiftSeq ξ 0)) n).1 = (i : ℤ) - 1)
    (hzn : shiftN 1 (shiftSeq ξ 0) n = Step.face i j)
    (hzy : ∀ t0 : ℕ, yVtx (shiftN (n + 2) (shiftSeq ξ 0)) 1 =
        some (endId (shiftN (n + 2) (shiftSeq ξ 0)) t0 true) →
      zVtx (shiftSeq ξ ((1 : ℕ) : ℤ)) 1 = some (endId (shiftSeq ξ ((1 : ℕ) : ℤ)) (n + 1 + t0) true)) :
    busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 =
      -busLim X (shiftSeq ξ ((1 : ℕ) : ℤ)) (-1) +
        (busLimZ X (shiftSeq ξ ((1 : ℕ) : ℤ)) 0 - busLimZ X (shiftSeq ξ ((1 : ℕ) : ℤ)) 1) := by
  set ζ := shiftSeq ξ 0 with hζ
  have hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c := hBG.1
  have h1 : shiftSeq ξ ((1 : ℕ) : ℤ) = shiftN 1 ζ := shiftSeq_natCast ξ 1
  have hL1 := hL_shiftN_east hL hz
  have hxm := xk_neg_one_eq hL1 (k := 1) le_rfl hpos hLn hzn
  have hz0 : zVtx (shiftN 1 ζ) 0 = some (endId (shiftN 1 ζ) (n + 1) false) := by
    unfold zVtx
    rw [xWest_one_eq hL1 (k := 1) le_rfl hpos hLn hzn, Option.bind_some]
    rfl
  have hLsucc : (ZwalkN (shiftN 1 ζ) (n + 1)).1 = -1 := by
    rw [ZwalkN_fst_succ_of_face hzn, hLn]; ring
  have hpos0 : ∀ m ≤ n + 2, 0 ≤ (ZwalkN ζ m).1 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [ZwalkN]
    · obtain ⟨t, rfl⟩ : ∃ t, m = 1 + t := ⟨m - 1, by omega⟩
      rw [L_east_shift hz]
      rcases Nat.lt_or_ge n t with h | h
      · have : t = n + 1 := by omega
        subst this; omega
      · have := hpos t h; omega
  have h00 : (ZwalkN ζ (n + 2)).1 = 0 := by
    rw [show n + 2 = 1 + (n + 1) by omega, L_east_shift hz]; omega
  obtain ⟨t0, hy1, hy1'⟩ := yVtx_shift hL hR hpos0 h00
  have hzc := hzy t0 hy1'
  have hx1 := xk_one_eq hR
  rw [← h1] at hxm hz0
  have e1 := evInc_x hBG1 hxm.1 (xk_zero _)
  have e2 := evInc_z hZG1 (k := 0) (k' := 1) hz0 hzc
  have e3 := e1.add e2.neg
  have Sb := samePlane_of_endId ξ 1 0 0 false true (by simpa using endId_one_false_of_east ζ hz)
  have Sa := samePlane_of_endId ξ 1 (n + 1 + t0) (n + 2 + t0) true true
    (by rw [show 1 + (n + 1 + t0) = n + 2 + t0 by omega])
  have Fb : FutureOnlyFrom ξ 1 (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 true))) := by
    have : planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) 0 true)) =
        (Quot.mk (Glue ξ) ((0 : ℤ) + ((0 : ℕ) : ℤ), true) : Vtx ξ) := planeVtxOf_endId ξ 0 0 true
    rw [this]; exact futureOnlyFrom_one (quot_true_ne_root ξ 0)
  have Fa : FutureOnlyFrom ξ 1 (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (n + 2 + t0) true))) := by
    have : planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (n + 2 + t0) true)) =
        (Quot.mk (Glue ξ) ((0 : ℤ) + ((n + 2 + t0 : ℕ) : ℤ), true) : Vtx ξ) := planeVtxOf_endId ξ 0 (n + 2 + t0) true
    rw [this]; exact futureOnlyFrom_one (quot_true_ne_root ξ (n + 2 + t0))
  have e4 := evInc_transport (m := 1) hR Fb Fa Sb Sa e3
  rw [sub_eq_of_evInc hBG hYG hx1 hy1 e4]
  rw [busLim_zero']
  ring

end BipolarUniversality.FuncEq

end
