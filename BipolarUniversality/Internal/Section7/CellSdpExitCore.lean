module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpExitPath
public import BipolarUniversality.Internal.Section7.CellLdpUpperCore
public import BipolarUniversality.Internal.Section7.CellLdpUpperLower
public import BipolarUniversality.Internal.Section7.CellLdpUpperBdy
public import BipolarBusemann.Internal.Section4.QBusLim

/-!
# The deterministic exit bound for the SDP upper bound of Corollary 1.13 (packet S7-G)

`sdpExit_core_of_dict_tail`: let `x = x_l` be a live lower-boundary vertex of the cell `M_{0,n}`.  Take a shortest path
of `M_{0,∞}` from `x` to a far east merge vertex `w_j = x_{σ^R_0 + j}` (a common target of `M_{0,∞}` and
`M_{n,∞}`), split it by `sdpExit_decomp` at its first exit `z` (tail of the first future arrow, on the upper
boundary by Fact A) and its last exit `c` (the suffix after `c` is a path of `M_{n,∞}`).  The Busemann identities
along `w_j` for `X` (at `l`, `σ^R_0`) and `X_n` (at `σ^R_n` and at the boundary vertex `x^n_m` of the last exit,
given by the dictionary hypothesis `hDict`) and the locality identity at the seam give
`SDP_{M_{0,n}}(x, z) ≤ X(l) - X_n(m) + X_n(σ^R_n) - X(σ^R_0) ≤ 4B`.  The naive confinement of the geodesic to the
cell is false; the last exit argument replaces it.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
open BipolarUniversality.FuncEq

theorem sdpExit_dist_of_fin {V : Type*} [Quiver V] (X : XDPKind) {a b : V} {m : ℕ}
    (h : XDPKind.fin? X a b = some m) : X.dist a b = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  · have := Option.some.inj h
    rw [← this]; exact hex.choose_spec

/-- Every vertex `x_m` (`m ∈ ℤ`) of the boundary is the end of some `λ_k`. -/
theorem sdpExit_xk_used {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (m : ℤ) {v : ℕ} (h : xk ζ m = some v) : IsUsedId ζ v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 := xk_neg hL 0
      simp only [Nat.cast_zero, neg_zero] at h0 h
      rw [h0] at h
      exact ⟨_, false, Option.some.inj h⟩
    · rw [xk_pos hR hk] at h
      exact ⟨_, false, Option.some.inj h⟩
  · rw [xk_neg hL k] at h
    exact ⟨_, false, Option.some.inj h⟩

/-- The east merge vertices `x_{σ^R_0 + j}`, `j ≥ 1`, are not vertices of the cell. -/
theorem sdpExit_east_vtx_new {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n j : ℕ) (hj : 1 ≤ j) :
    (stageN ζ n).nv ≤ endId ζ (eta ζ (sigmaR0 ζ n + j)) false := by
  obtain ⟨k, hk⟩ : ∃ k, sigmaR0 ζ n + j = k + 1 := ⟨sigmaR0 ζ n + j - 1, by omega⟩
  have h1 := xk_pos hR (show 0 < k + 1 by omega)
  have h2 := xk_pos_head hR k
  rw [hk]
  have h3 : endId ζ (eta ζ (k + 1)) false = endId ζ (eta ζ k) true := by
    have := h1.symm.trans h2
    exact Option.some.inj this
  rw [h3]
  exact sdpExit_east_new hR n k (by unfold sigmaR0 at hk; omega)

/-- **Deterministic exit bound with future tail**: the witness `y` is moreover the tail of a
future arrow, `SdpFutureTail (shiftSeq ξ 0) n y.1` (conditional on the boundary dictionary `hDict`).  From a live lower-boundary
vertex `x` of the cell, the shortest path of `M_{0,∞}` to a far east merge vertex splits (first exit, last
exit); the prefix up to the first exit `z` is a cell path to an upper-boundary vertex, and its length is at most
`X(l) - X_n(m) + X_n(σ^R_n) - X(σ^R_0) ≤ 4B`, where `x^n_m` is the boundary vertex of `M_{n,∞}` given by the
dictionary for the last exit.  The hypothesis `hDict` says that a cell vertex that is the tail of a future arrow
is (in the plane) a boundary vertex `x^n_m`, `-K ≤ m ≤ K`, of `M_{n,∞}`. -/
theorem sdpExit_core_of_dict_tail {ξ : ℤ → Step} (n : ℕ)
    (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (X0 Xn : ℤ → ℤ)
    (hB0 : BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X0 k.1))
    (hBn : BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ (n : ℤ))
      (xk (shiftSeq ξ (n : ℤ))) (fun k => Xn k.1))
    (hadm0 : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    (hadmn : ∀ u : ℤ → HalfPlane (shiftSeq ξ (n : ℤ)),
      (∀ k : ℤ, xk (shiftSeq ξ (n : ℤ)) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ (n : ℤ)) (eastVtx (shiftSeq ξ (n : ℤ)))))
    (hFut : ∀ (k : ℤ) (t v : ℕ), tauK (shiftSeq ξ 0) k = some t → xk (shiftSeq ξ 0) k = some v →
      FutureOnlyFrom ξ t (planeVtxOf ξ 0 v))
    {K B : ℕ} (hLL : (stage ξ 0 n).LL.length ≤ K) (hLR : (stage ξ 0 n).LR.length ≤ K)
    (hUL : (stage ξ 0 n).UL.length ≤ K) (hUR : 1 + (stage ξ 0 n).UR.length ≤ K)
    (hX0 : ∀ l : ℤ, -(K : ℤ) ≤ l → l ≤ K → |X0 l| ≤ B)
    (hXn : ∀ l : ℤ, -(K : ℤ) ≤ l → l ≤ K → |Xn l| ≤ B)
    (hDict : ∀ v t : ℕ, n < t → v < (stage ξ 0 n).nv → endId (shiftSeq ξ 0) t false = v →
      ∃ m : ℤ, -((stage ξ 0 n).UL.length : ℤ) ≤ m ∧ m ≤ 1 + ((stage ξ 0 n).UR.length : ℤ) ∧
        ∃ a : ℕ, xk (shiftSeq ξ (n : ℤ)) m = some a ∧
        planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
          planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v))) :
    ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 → HasOutEdge (stage ξ 0 n) x.1 →
      ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
        SdpFutureTail (shiftSeq ξ 0) n y.1 ∧
        XDPKind.dist XDPKind.sdp x y ≤ (((4 * B : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro x hxl hout
  set ζ := shiftSeq ξ 0 with hζ
  set ζn := shiftSeq ξ (n : ℤ) with hζn
  set σ0 := sigmaR0 ζ n with hσ0
  set σn := sigmaRn ζ n with hσn
  have hshift : stepShift ζ n = ζn := (stepShift_shiftSeq ξ n).symm
  have hRn : ∀ c : ℤ, ∃ m, Rw2 ζn m ≤ c := by rw [← hshift]; exact hR_stepShift hR n
  have hLn : ∀ c : ℤ, ∃ m, Lw1 ζn m ≤ c := by rw [← hshift]; exact hL_stepShift hL n
  have hσ0p : 0 < σ0 := sigmaR0_pos ζ n
  have hσnp : 0 < σn := sigmaRn_pos ζ n
  obtain ⟨l, hl1, hl2, hxk⟩ := lower_dict hL hR n hxl hout
  obtain ⟨u0, hu0, hI0⟩ := hB0
  obtain ⟨un, hun, hIn⟩ := hBn
  have hu0' : ∀ i : ℤ, xk ζ i = some (hpNat (u0 i)) := fun i => hu0 i (Set.mem_univ i)
  have hun' : ∀ i : ℤ, xk ζn i = some (hpNat (un i)) := fun i => hun i (Set.mem_univ i)
  let w0 : ℕ+ → HalfPlane ζ := fun j => seqOf ζ (eastVtx ζ) (addPNat σ0 j)
  let wn : ℕ+ → HalfPlane ζn := fun j => seqOf ζn (eastVtx ζn) (addPNat σn j)
  have hw0 : Admissible Set.univ u0 w0 := admissible_addPNat (hadm0 u0 hu0') σ0
  have hwn : Admissible Set.univ un wn := admissible_addPNat (hadmn un hun') σn
  have hw0e : ∀ j : ℕ+, w0 j = hpOf ζ (endId ζ (eta ζ (σ0 + j)) false) :=
    fun j => by
      show seqOf ζ (eastVtx ζ) (addPNat σ0 j) = _
      rw [seqOf_east_eq hR, addPNat_coe]
  have hwne : ∀ j : ℕ+, wn j = hpOf ζn (endId ζn (eta ζn (σn + j)) false) :=
    fun j => by
      show seqOf ζn (eastVtx ζn) (addPNat σn j) = _
      rw [seqOf_east_eq hRn, addPNat_coe]
  have E1 := hI0.2 w0 hw0 ⟨0, Set.mem_univ 0⟩ ⟨l, Set.mem_univ l⟩
  have E2 := hI0.2 w0 hw0 ⟨0, Set.mem_univ 0⟩ ⟨(σ0 : ℤ), Set.mem_univ _⟩
  have E3 : ∀ᶠ j in atTop, ∀ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∃ nk n0 : ℕ, XDPKind.fin? XDPKind.sdp (un m) (wn j) = some nk ∧
        XDPKind.fin? XDPKind.sdp (un 0) (wn j) = some n0 ∧ Xn m - Xn 0 = (nk : ℤ) - n0 := by
    rw [Filter.eventually_all_finset]
    intro m _
    exact hIn.2 wn hwn ⟨0, Set.mem_univ 0⟩ ⟨m, Set.mem_univ m⟩
  have E4 := hIn.2 wn hwn ⟨0, Set.mem_univ 0⟩ ⟨(σn : ℤ), Set.mem_univ _⟩
  obtain ⟨j, ⟨ml, m0, f1, f2, f3⟩, ⟨ms, m0', f4, f5, f6⟩, hE3, ⟨ns, n0', g4, g5, g6⟩⟩ :=
    (E1.and (E2.and (E3.and E4))).exists
  have hX00 : X0 0 = 0 := hI0.1
  have hXn0 : Xn 0 = 0 := hIn.1
  have hm0 : m0 = m0' := Option.some.inj (f2.symm.trans f5)
  have hxl_u : x.1 = hpNat (u0 l) := Option.some.inj (hxk.symm.trans (hu0' l))
  have hu0σ : hpNat (u0 (σ0 : ℤ)) = endId ζ (eta ζ σ0) false := by
    have h1 := hu0' (σ0 : ℤ)
    have h2 := xk_pos hR hσ0p
    exact Option.some.inj (h1.symm.trans h2)
  have hunσ : hpNat (un (σn : ℤ)) = endId ζn (eta ζn σn) false := by
    have h1 := hun' (σn : ℤ)
    have h2 := xk_pos hRn hσnp
    exact Option.some.inj (h1.symm.trans h2)
  have used_0σ : IsUsedId ζ (u0 (σ0 : ℤ)) := ⟨_, false, hu0σ.symm⟩
  have used_nσ : IsUsedId ζn (un (σn : ℤ)) := ⟨_, false, hunσ.symm⟩
  have used_w0 : IsUsedId ζ (w0 j) := ⟨_, false, by rw [hw0e j]⟩
  have used_wn : IsUsedId ζn (wn j) := ⟨_, false, by rw [hwne j]⟩
  have hmerge := cellUp_merge_ids ξ n hR (j : ℕ)
  have hmerge0 := cellUp_merge_ids ξ n hR 0
  simp only [add_zero] at hmerge0
  have same_w : planeVtxOf ξ (n : ℤ) (wn j) = planeVtxOf ξ 0 (w0 j) := by
    rw [hwne j, hw0e j]; exact hmerge
  have same_σ : planeVtxOf ξ (n : ℤ) (un (σn : ℤ)) = planeVtxOf ξ 0 (u0 (σ0 : ℤ)) := by
    have e1 : un (σn : ℤ) = hpOf ζn (endId ζn (eta ζn σn) false) := hunσ
    have e2 : u0 (σ0 : ℤ) = hpOf ζ (endId ζ (eta ζ σ0) false) := hu0σ
    rw [e1, e2]; exact hmerge0
  have hn_le : n ≤ eta ζ σ0 := by
    have h : eta ζ σ0 = n + eta (stepShift ζ n) σn := by simpa using right_merge_time hR n 0
    omega
  have hfa : FutureOnlyFrom ξ n (planeVtxOf ξ 0 (u0 (σ0 : ℤ))) :=
    cellUp_futureOnlyFrom_mono (hFut (σ0 : ℤ) (eta ζ σ0) _ (tauK_pos hR σ0) (hu0' (σ0 : ℤ))) hn_le
  have loc := half_dist_eq_of_futureOnlyFrom (m := n) (a := u0 (σ0 : ℤ)) (b := w0 j)
    (a' := un (σn : ℤ)) (b' := wn j) hfa ⟨used_0σ, used_nσ, same_σ⟩ ⟨used_w0, used_wn, same_w⟩
    XDPKind.sdp
  have d_ms : XDPKind.dist (V := HalfPlane ζ) XDPKind.sdp (u0 (σ0 : ℤ)) (w0 j) =
      (((ms : ℕ) : ℕ∞) : WithBot ℕ∞) := sdpExit_dist_of_fin _ f4
  have d_ns : XDPKind.dist (V := HalfPlane ζn) XDPKind.sdp (un (σn : ℤ)) (wn j) =
      (((ns : ℕ) : ℕ∞) : WithBot ℕ∞) := sdpExit_dist_of_fin _ g4
  have hmsns : ms = ns := by
    rw [loc, d_ns] at d_ms
    exact_mod_cast d_ms.symm
  have d_ml : XDPKind.dist (V := HalfPlane ζ) XDPKind.sdp (u0 l) (w0 j) =
      (((ml : ℕ) : ℕ∞) : WithBot ℕ∞) := sdpExit_dist_of_fin _ f1
  -- a shortest path
  have hsdp : DirectedDistances.sdp (u0 l) (w0 j) = ((ml : ℕ) : ℕ∞) := by
    have : ((DirectedDistances.sdp (u0 l) (w0 j) : ℕ∞) : WithBot ℕ∞) = (((ml : ℕ) : ℕ∞) : WithBot ℕ∞) :=
      d_ml
    exact WithBot.coe_inj.1 this
  have hreach : Reachable (u0 l) (w0 j) := by
    by_contra hn
    have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hn
    rw [hsdp] at this
    exact absurd this (by simp)
  obtain ⟨P0, hP0⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hP0l : P0.length = ml := by
    rw [hsdp] at hP0; exact_mod_cast hP0
  have hxu : hpOf ζ x.1 = u0 l := hxl_u
  obtain ⟨P, hPl⟩ : ∃ P : Quiver.Path (hpOf ζ x.1) (w0 j), P.length = ml := by
    rw [hxu]; exact ⟨P0, hP0l⟩
  have hwnew : (stageN ζ n).nv ≤ endId ζ (eta ζ (σ0 + (j : ℕ))) false :=
    sdpExit_east_vtx_new hR n j j.pos
  have hwnv : ¬ (hpNat (w0 j) < (stageN ζ n).nv) := by
    rw [hw0e j]; exact not_lt.2 hwnew
  rcases sdpExit_decomp ζ n x P with ⟨y, hy, -⟩ | ⟨z, c, Q, S, hz, hS0, hSc, hSf, hlen⟩
  · exact absurd (hy ▸ y.2) hwnv
  · have hSpos : 0 < S.length := by
      by_contra hc
      have h0 : S.length = 0 := by omega
      have := hS0 h0
      exact hwnv (this ▸ c.2)
    obtain ⟨t, ht, htv⟩ := hSc hSpos
    obtain ⟨m, hm1', hm2', a, hxa, hpa⟩ := hDict c.1 t ht c.2 htv
    have hUL' : (stageN ζ n).UL.length ≤ K := hUL
    have hUR'' : 1 + (stageN ζ n).UR.length ≤ K := hUR
    have hm1 : -(K : ℤ) ≤ m := by omega
    have hm2 : m ≤ K := by omega
    have ha : a = hpNat (un m) := Option.some.inj (hxa.symm.trans (hun' m))
    have used_a : IsUsedId ζn (un m) := by
      have := sdpExit_xk_used hLn hRn m hxa
      rw [ha] at this
      exact this
    have hpa' : planeVtxOf ξ (n : ℤ) (un m) =
        planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} (planeVtxOf ξ 0 (hpOf ζ c.1)) := by
      have := hpa
      rw [ha] at this
      exact this
    have hSdist := sdpExit_suffix_dist ξ n S hSf used_a used_wn hpa' same_w
    obtain ⟨nk, n0, g1, g2, g3⟩ := hE3 m (Finset.mem_Icc.2 ⟨hm1, hm2⟩)
    have hn0 : n0 = n0' := Option.some.inj (g2.symm.trans g5)
    have d_nk : XDPKind.dist (V := HalfPlane ζn) XDPKind.sdp (un m) (wn j) =
        (((nk : ℕ) : ℕ∞) : WithBot ℕ∞) := sdpExit_dist_of_fin _ g1
    have hnkS : nk ≤ S.length := by
      have := d_nk ▸ hSdist
      exact_mod_cast this
    have f3' : X0 l - X0 0 = (ml : ℤ) - m0 := f3
    have f6' : X0 (σ0 : ℤ) - X0 0 = (ms : ℤ) - m0' := f6
    have g3' : Xn m - Xn 0 = (nk : ℤ) - n0 := g3
    have g6' : Xn (σn : ℤ) - Xn 0 = (ns : ℤ) - n0' := g6
    have hσ0' : σ0 = (stageN ζ n).LR.length := rfl
    have hσn' : σn = 1 + (stageN ζ n).UR.length := rfl
    have hLL' : (stageN ζ n).LL.length ≤ K := hLL
    have hLR' : (stageN ζ n).LR.length ≤ K := hLR
    have hUR' : 1 + (stageN ζ n).UR.length ≤ K := hUR
    have hX1 := abs_le.1 (hX0 l (by omega) (by omega))
    have hX2 := abs_le.1 (hXn m hm1 hm2)
    have hX3 := abs_le.1 (hXn (σn : ℤ) (by omega) (by omega))
    have hX4 := abs_le.1 (hX0 (σ0 : ℤ) (by omega) (by omega))
    have hQ : Q.length ≤ 4 * B := by omega
    refine ⟨z, sdpExit_futureTail_upper ζ n z.2 hz, hz, ?_⟩
    show ((DirectedDistances.sdp x z : ℕ∞) : WithBot ℕ∞) ≤ _
    exact WithBot.coe_le_coe.2 ((DirectedDistances.sdp_le_length Q).trans (by exact_mod_cast hQ))

end BipolarUniversality.Section7
