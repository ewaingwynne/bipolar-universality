module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatLdpLowerLift
public import BipolarUniversality.Internal.Section7.HatLdpLowerSink
public import BipolarUniversality.Internal.Section7.HatSdpUpperStep1Exit
public import BipolarUniversality.Internal.Section7.HatSdpUpperStep1Idx
public import BipolarUniversality.Internal.Section7.HatDict
public import BipolarUniversality.Internal.Section7.Cell
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarBusemann.Internal.Section4.BdCoreHat

/-!
# Lemma 7.8, Step 1: the deterministic core (packet S7-L8a)

Setting: the a.s. plane context `CmpCtx ξ 0`, `ω = shiftSeq ξ 0`, `Ẑ = Zhat ω` a good quadrant walk, `η(ω, r) ≤ n`,
and a witness of Corollary 1.13 (bullet 1, with future tail) at the plain root `x_0` in the cell `M_{0,n}`:
a directed path `P` from `x_0` of length `≤ B` to the tail `y` of a future arrow.

1. `hat_lift_path` lifts `P` to a path `q` of the hat stage `nS ω n` from the hat root to a reachable hat vertex
   `ŵ` with `ν ŵ = y`;
2. `ŵ` is the tail of a future hat arrow (`bd_hat_edge_at`, `jdict`);
3. `stage_exit_tail` cuts `q` at the hat cell `M̂(r) = stageN Ẑ k`: a path of `M̂(r)` from the hat root to the tail
   `z` of a future arrow of `M̂(r)`, of length `≤ B`;
4. `hat_futureTail_idx` places `z` on the upper-left boundary at index `≥ ẑ`, i.e. in `J_r`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
  BipolarBusemann.Internal.LocalLimit.Exhaust BipolarBusemann.Internal.Quadrant

/-- The step of the hat walk at the hitting time is an east step. -/
theorem hat_step_east {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r k : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) : ζ k = Step.east := by
  rw [hatTauR_eq_eta hR r hr] at hk
  have hk' : eta ζ r = k + 1 := by exact_mod_cast hk
  obtain ⟨-, hmin⟩ := eta_spec hR r
  have h3 := eta_eq hR r
  rw [hk'] at h3 hmin
  have hk1 : -(r : ℤ) < Rw2 ζ k := hmin k (by omega)
  have hsucc := Rw2_succ ζ k
  cases hz : ζ k with
  | east => rfl
  | face x y =>
    rw [hz] at hsucc
    have : (Step.face x y).vec.2 = (y : ℤ) := rfl
    omega

/-- The hat index `k` of the hitting time, with `k ≤ nS ω n` once `η(ω, r) ≤ n`. -/
theorem hat_index_le_nS {ω : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ω n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ω n ≤ c) {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : eta ω r ≤ n) :
    ∃ k : ℕ, hatTauR r (Zhat ω) = ((k + 1 : ℕ) : ℕ∞) ∧ k ≤ nS ω n := by
  have hRz := hR_Zhat hL hR
  have hτ := hatTauR_eq_eta hRz r hr
  obtain ⟨-, h2⟩ := eta_spec hRz r
  have h3 := eta_eq hRz r
  have hpos : 1 ≤ eta (Zhat ω) r := by
    by_contra hc
    have h0 : eta (Zhat ω) r = 0 := by omega
    rw [h0] at h3
    simp [Rw2, ZwalkN] at h3
    omega
  obtain ⟨k, hk⟩ : ∃ k, eta (Zhat ω) r = k + 1 := ⟨eta (Zhat ω) r - 1, by omega⟩
  refine ⟨k, by rw [hτ, hk], ?_⟩
  have hj := jdict_eta_Zhat hL hR r
  rw [hk] at hj
  have hjd : jdict ω (k + 1) = ph ω k + 1 := by simp [jdict]
  have hle : ph ω k + 1 ≤ n := by rw [← hjd, hj]; exact hn
  have := nS_ge_of_ph hL hR hle
  omega

/-- The root vertex (id `0`) of the plain cell is a lower-boundary vertex with an outgoing edge. -/
theorem root_lower_out (ζ : ℕ → Step) (n : ℕ) :
    IsLowerBdyVtx (stageN ζ n) 0 ∧ HasOutEdge (stageN ζ n) 0 := by
  have hle : (stageN ζ 0).LR <+: (stageN ζ n).LR := lemma_2_7_mono_LR ζ (Nat.zero_le n)
  have hLR0 : (stageN ζ 0).LR = [0] := by simp [stageN, KState.init]
  rw [hLR0] at hle
  obtain ⟨rest, hrest⟩ := hle
  have hmem : (0 : ℕ) ∈ (stageN ζ n).LR := by rw [← hrest]; simp
  have hlt : (0 : ℕ) < (stageN ζ n).E.length := by
    have := KState.lamId_lt ζ 0
    have h0 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
    rw [h0] at this
    exact lt_of_lt_of_le this (KState.stageN_E_mono ζ (Nat.zero_le n))
  refine ⟨⟨0, List.mem_append_right _ hmem, Or.inl (root_tail_eq_zero ζ n)⟩, ⟨0, hlt, ?_, root_tail_eq_zero ζ n⟩⟩
  have h0 : lamId ζ 0 = 0 := by simp [lamId, stageN, KState.init, KState.active]
  have := KState.stageN_present ζ (Nat.zero_le n) (KState.lamId_lt ζ 0) (KState.lamId_present ζ 0)
  rwa [h0] at this

/-- **Deterministic core of Lemma 7.8, Step 1.** -/
theorem hat_step1_det {ξ : ℤ → Step} (hc : CmpCtx ξ 0)
    (hq : QbGood (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))) {r : ℕ} (hr : 1 ≤ r) {n B : ℕ}
    (hn : eta (shiftSeq ξ ((0 : ℕ) : ℤ)) r ≤ n)
    (hcor : ∀ x : StageVtx (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) n),
      IsLowerBdyVtx (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) n) x.1 →
      HasOutEdge (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) n) x.1 →
      ∃ y : StageVtx (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) n),
        IsUpperBdyVtx (stageN (shiftSeq ξ ((0 : ℕ) : ℤ)) n) y.1 ∧
        SdpFutureTail (shiftSeq ξ ((0 : ℕ) : ℤ)) n y.1 ∧
        XDPKind.sdp.dist x y ≤ (((B : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ∃ k : ℕ, hatTauR r (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) = ((k + 1 : ℕ) : ℕ∞) ∧
      ∃ b : ℕ, zHatIdx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))
          (stageN (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k) ≤ b ∧
        b ≤ (stageN (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k).UL.length ∧
        ∀ x y : StageVtx (stageN (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k),
          x.1 = endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) 0 false →
          ulVtx (stageN (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) k) b = some y.1 →
          XDPKind.sdp.dist x y ≤ (((B : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  set ω := shiftSeq ξ ((0 : ℕ) : ℤ) with hω
  have hL := hc.hL
  have hR := hc.hR
  have hRz := hR_Zhat hL hR
  obtain ⟨k, hk, hkK⟩ := hat_index_le_nS hL hR hr hn
  refine ⟨k, hk, ?_⟩
  have hUR := hat_ur_nil hRz hr hk
  have hEast := hat_step_east hRz hr hk
  -- the plain root and the Corollary 1.13 witness
  have hnv : 0 < (stageN ω n).nv := by
    have := (KState.good_stageN ω n).inv.nv2
    omega
  obtain ⟨hlow, hout⟩ := root_lower_out ω n
  set x0 : StageVtx (stageN ω n) := ⟨0, hnv⟩ with hx0
  obtain ⟨y, -, hyT, hy⟩ := hcor x0 hlow hout
  have hy1 : ((DirectedDistances.sdp x0 y : ℕ∞) : WithBot ℕ∞) ≤ (((B : ℕ) : ℕ∞) : WithBot ℕ∞) := hy
  have hy' : DirectedDistances.sdp x0 y ≤ ((B : ℕ) : ℕ∞) := WithBot.coe_le_coe.1 hy1
  have hreach : Quiver.Reachable x0 y := by
    by_contra hn'
    have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hn'
    rw [this] at hy'
    exact absurd hy' (by simp)
  obtain ⟨P, hP⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hPB : P.length ≤ B := by
    have := hP.trans_le hy'
    exact_mod_cast this
  -- lift to the hat stage
  obtain ⟨ι, ν, hd, hC⟩ := canonQ_all hL hR n
  have hjd0 : jdict ω 0 = 0 := by simp [jdict]
  set û : StageVtx (stageN (Zhat ω) (nS ω n)) :=
    ⟨endId (Zhat ω) 0 false, canon_endId_lt _ _ (Nat.zero_le _) false⟩ with hû
  have hroot : (dictPrefunctor hd).obj û = x0 := by
    apply Subtype.ext
    show ν (endId (Zhat ω) 0 false) = 0
    rw [← canon_endId hd hC (Nat.zero_le _) (by rw [hjd0]; exact Nat.zero_le _) false, hjd0]
    exact BipolarBusemann.Internal.Quadrant.endId_zero_false ω
  obtain ⟨ŵ, q, hql, hν, hrid⟩ := hat_lift_path hc hd hC P û (hatRid_root hc n) hroot
  -- `ŵ` is the tail of a future hat arrow
  have hfut : SdpFutureTail (Zhat ω) (nS ω n) ŵ.1 := by
    obtain ⟨i, σ, hi, hiu, hr'⟩ := hrid
    obtain ⟨t, ht, hty⟩ := hyT
    have hjdi : jdict ω i ≤ n := jdict_le_of_le_nS ω hi
    have hνw : ν ŵ.1 = y.1 := congrArg Subtype.val hν
    have h1 : endId ω t false = endId ω (jdict ω i) σ := by
      rw [hty, canon_endId hd hC hi hjdi σ, hiu, hνw]
    obtain ⟨j', hj'⟩ := bd_hat_edge_at hc hr' (t := t) (by simpa [hω] using h1)
    have hj'' : t = jdict ω j' := by simpa [hω] using hj'
    refine ⟨j', ?_, ?_⟩
    · by_contra hle
      have := jdict_le_of_le_nS ω (not_lt.1 hle)
      omega
    · have h2 : endId ω (jdict ω j') false = endId ω (jdict ω i) σ := by rw [← hj'']; exact h1
      rw [← hiu]
      exact (canon_endId_iff hL hR j' i false σ).1 h2
  -- cut at the hat cell
  set x' : StageVtx (stageN (Zhat ω) k) :=
    ⟨endId (Zhat ω) 0 false, canon_endId_lt _ _ (Nat.zero_le _) false⟩ with hx'
  obtain ⟨z, Q, hzT, hQ⟩ := stage_exit_tail (Zhat ω) hkK q hfut x' rfl
  obtain ⟨b, hb1, hb2, hb3⟩ := hat_futureTail_idx hq hEast hUR z.2 hzT
  refine ⟨b, hb1, hb2, fun x y' hx hy'' => ?_⟩
  have hxx : x = x' := Subtype.ext hx
  have hyz : y' = z := Subtype.ext (Option.some.inj (hy''.symm.trans hb3))
  rw [hxx, hyz]
  show ((DirectedDistances.sdp x' z : ℕ∞) : WithBot ℕ∞) ≤ _
  refine WithBot.coe_le_coe.2 ((DirectedDistances.sdp_le_length Q).trans ?_)
  have : Q.length ≤ B := by omega
  exact_mod_cast this

end BipolarUniversality.Section7
