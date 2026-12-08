module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpUpperPlane
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarBusemann.Internal.Section4.QBusLim

/-!
# Core inequality for the upper bound of Corollary 1.12 (packet S7-E)

For a path `p` of the cell `M_{0,n}` from `x` to `y`, concatenation with a path from the lower boundary vertex
`x_l` to `x` and with a path from `y` to the right boundary vertex `x^n_k` of `M_{n,∞}` gives, via the
Busemann identities (7.15)-(7.17) for `M_{0,∞}` and `M_{n,∞}` along a common target `w_j` and the locality
`LDP_{M_{n,∞}}(x^n_{σ^R_n}, w) = LDP_{M_{0,∞}}(x_{σ^R_0}, w)`, the bound
`|p| ≤ X(l) - X_n(k) + X_n(σ^R_n) - X(σ^R_0)` (`cellUp_core`).
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
open BipolarUniversality.FuncEq

theorem cellUp_futureOnlyFrom_mono {ξ : ℤ → Step} {t m : ℕ} {v : PlaneSubV ξ {t : ℤ | 0 ≤ t}}
    (h : FutureOnlyFrom ξ t v) (hle : m ≤ t) : FutureOnlyFrom ξ m v :=
  fun c d hc j => le_trans (by exact_mod_cast hle) (h c d hc j)

theorem cellUp_dist_of_fin {V : Type*} [Quiver V] {a b : V} {m : ℕ}
    (h : XDPKind.fin? XDPKind.ldp a b = some m) :
    DirectedDistances.ldp a b = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  · have := Option.some.inj h
    rw [← this]; exact hex.choose_spec

/-- Merge of the east boundary vertices in the plane, in terms of end ids. -/
theorem cellUp_merge_ids (ξ : ℤ → Step) (n : ℕ) (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (j : ℕ) :
    planeVtxOf ξ ((n : ℕ) : ℤ)
        (endId (shiftSeq ξ (n : ℤ)) (eta (shiftSeq ξ (n : ℤ)) (sigmaRn (shiftSeq ξ 0) n + j)) false) =
      planeVtxOf ξ 0
        (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) (sigmaR0 (shiftSeq ξ 0) n + j)) false) := by
  obtain ⟨v0, vn, h0, hn, hp⟩ := planeVtx_right_merge ξ n hR j
  have hR' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ (n : ℤ)) m ≤ c := by
    rw [stepShift_shiftSeq]; exact hR_stepShift hR n
  rw [xk_pos hR (lt_of_lt_of_le (sigmaR0_pos _ n) (Nat.le_add_right _ _))] at h0
  rw [xk_pos hR' (lt_of_lt_of_le (sigmaRn_pos _ n) (Nat.le_add_right _ _))] at hn
  have h0' := Option.some.inj h0
  have hn' := Option.some.inj hn
  rw [← h0', ← hn'] at hp
  exact hp.symm


theorem cellUp_len_add_le' {Q : Type*} [Quiver Q] {a x y b b' e e' : Q} (p : Path x y)
    (ha : Reachable a x) (hb : Reachable y b) (hbb : b = b') (q : Path b' e') (hee : e' = e) {M : ℕ}
    {d N : ℕ} (hp : p.length = d) (hq : q.length = N)
    (hM : DirectedDistances.ldp a e = (((M : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    d + N ≤ M := by
  subst hbb hee hp hq
  exact cellUp_len_add_le p ha hb q hM

/-- **Core inequality.**  A path `p` of the cell from `x` to `y`, with a vertex `xl = x_l` of the lower
boundary that reaches `x` and a vertex of the form `x^n_k` (as an end id) reached from `y`, has length at most
`X(l) - X_n(k) + X_n(σ^R_n) - X(σ^R_0)`. -/
theorem cellUp_core {ξ : ℤ → Step} (n : ℕ)
    (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (X0 Xn : ℤ → ℤ)
    (hB0 : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X0 k.1))
    (hBn : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ (n : ℤ))
      (xk (shiftSeq ξ (n : ℤ))) (fun k => Xn k.1))
    (hadm0 : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    (hadmn : ∀ u : ℤ → HalfPlane (shiftSeq ξ (n : ℤ)),
      (∀ k : ℤ, xk (shiftSeq ξ (n : ℤ)) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ (n : ℤ)) (eastVtx (shiftSeq ξ (n : ℤ)))))
    (hFut : ∀ (k : ℤ) (t v : ℕ), tauK (shiftSeq ξ 0) k = some t → xk (shiftSeq ξ 0) k = some v →
      FutureOnlyFrom ξ t (planeVtxOf ξ 0 v))
    {x y xl yu : StageVtx (stage ξ 0 n)} (p : Path x y) (hxl : Reachable xl x) (hyu : Reachable y yu)
    {l : ℤ} {k : ℕ} (hxkl : xk (shiftSeq ξ 0) l = some xl.1)
    (hlive : HasOutEdge (stage ξ 0 n) xl.1) (hk : 1 ≤ k)
    (hyk : yu.1 = endId (shiftSeq ξ 0) (n + eta (stepShift (shiftSeq ξ 0) n) (k - 1)) true) :
    (p.length : ℤ) ≤ X0 l - Xn k +
      Xn ((sigmaRn (shiftSeq ξ 0) n : ℕ) : ℤ) - X0 ((sigmaR0 (shiftSeq ξ 0) n : ℕ) : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set ζ := shiftSeq ξ 0 with hζ
  set ζn := shiftSeq ξ (n : ℤ) with hζn
  set σ0 := sigmaR0 ζ n with hσ0
  set σn := sigmaRn ζ n with hσn
  have hshift : stepShift ζ n = ζn := (stepShift_shiftSeq ξ n).symm
  have hRn : ∀ c : ℤ, ∃ m, Rw2 ζn m ≤ c := by rw [← hshift]; exact hR_stepShift hR n
  have hσ0p : 0 < σ0 := sigmaR0_pos ζ n
  have hσnp : 0 < σn := sigmaRn_pos ζ n
  obtain ⟨u0, hu0, hI0⟩ := hB0
  obtain ⟨un, hun, hIn⟩ := hBn
  have hu0' : ∀ i : ℤ, xk ζ i = some (hpNat (u0 i)) := fun i => hu0 i (Set.mem_univ i)
  have hun' : ∀ i : ℤ, xk ζn i = some (hpNat (un i)) := fun i => hun i (Set.mem_univ i)
  -- the common targets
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
  have E3 := hIn.2 wn hwn ⟨0, Set.mem_univ 0⟩ ⟨((k' + 1 : ℕ) : ℤ), Set.mem_univ _⟩
  have E4 := hIn.2 wn hwn ⟨0, Set.mem_univ 0⟩ ⟨(σn : ℤ), Set.mem_univ _⟩
  obtain ⟨j, ⟨ml, m0, f1, f2, f3⟩, ⟨ms, m0', f4, f5, f6⟩, ⟨nk, n0, g1, g2, g3⟩,
    ⟨ns, n0', g4, g5, g6⟩⟩ := (E1.and (E2.and (E3.and E4))).exists
  have hX00 : X0 0 = 0 := hI0.1
  have hXn0 : Xn 0 = 0 := hIn.1
  have hm0 : m0 = m0' := Option.some.inj (f2.symm.trans f5)
  have hn0 : n0 = n0' := Option.some.inj (g2.symm.trans g5)
  -- identification of vertices
  have hxl_u : xl.1 = hpNat (u0 l) := Option.some.inj (hxkl.symm.trans (hu0' l))
  have hyk' : hpNat (un ((k' + 1 : ℕ) : ℤ)) = endId ζn (eta ζn k') true := by
    have h1 := hun' ((k' + 1 : ℕ) : ℤ)
    have h2 := xk_pos_head hRn k'
    exact (Option.some.inj (h1.symm.trans h2))
  have hu0σ : hpNat (u0 (σ0 : ℤ)) = endId ζ (eta ζ σ0) false := by
    have h1 := hu0' (σ0 : ℤ)
    have h2 := xk_pos hR hσ0p
    exact Option.some.inj (h1.symm.trans h2)
  have hunσ : hpNat (un (σn : ℤ)) = endId ζn (eta ζn σn) false := by
    have h1 := hun' (σn : ℤ)
    have h2 := xk_pos hRn hσnp
    exact Option.some.inj (h1.symm.trans h2)
  -- used ids
  have used_l : IsUsedId ζ (u0 l) := by
    show IsUsedId ζ (hpNat (u0 l))
    rw [← hxl_u]; exact isUsedId_of_live ζ (Or.inl hlive)
  have used_k : IsUsedId ζn (un ((k' + 1 : ℕ) : ℤ)) := ⟨_, true, hyk'.symm⟩
  have used_0σ : IsUsedId ζ (u0 (σ0 : ℤ)) := ⟨_, false, hu0σ.symm⟩
  have used_nσ : IsUsedId ζn (un (σn : ℤ)) := ⟨_, false, hunσ.symm⟩
  have used_w0 : IsUsedId ζ (w0 j) := ⟨_, false, by rw [hw0e j]⟩
  have used_wn : IsUsedId ζn (wn j) := ⟨_, false, by rw [hwne j]⟩
  -- plane merge of targets
  have hmerge := cellUp_merge_ids ξ n hR (j : ℕ)
  have hmerge0 := cellUp_merge_ids ξ n hR 0
  simp only [add_zero] at hmerge0
  have same_w : planeVtxOf ξ (n : ℤ) (wn j) = planeVtxOf ξ 0 (w0 j) := by
    rw [hwne j, hw0e j]; exact hmerge
  have same_σ : planeVtxOf ξ (n : ℤ) (un (σn : ℤ)) = planeVtxOf ξ 0 (u0 (σ0 : ℤ)) := by
    have e1 : un (σn : ℤ) = hpOf ζn (endId ζn (eta ζn σn) false) := hunσ
    have e2 : u0 (σ0 : ℤ) = hpOf ζ (endId ζ (eta ζ σ0) false) := hu0σ
    rw [e1, e2]; exact hmerge0
  -- locality at `x_{σ^R_0}`
  have hn_le : n ≤ eta ζ σ0 := by
    have h : eta ζ σ0 = n + eta (stepShift ζ n) σn := by simpa using right_merge_time hR n 0
    omega
  have hfa : FutureOnlyFrom ξ n (planeVtxOf ξ 0 (u0 (σ0 : ℤ))) :=
    cellUp_futureOnlyFrom_mono (hFut (σ0 : ℤ) (eta ζ σ0) _ (tauK_pos hR σ0) (hu0' (σ0 : ℤ))) hn_le
  have loc := half_dist_eq_of_futureOnlyFrom (m := n) (a := u0 (σ0 : ℤ)) (b := w0 j)
    (a' := un (σn : ℤ)) (b' := wn j) hfa ⟨used_0σ, used_nσ, same_σ⟩ ⟨used_w0, used_wn, same_w⟩
    XDPKind.ldp
  have d_ms : XDPKind.dist (V := HalfPlane ζ) XDPKind.ldp (u0 (σ0 : ℤ)) (w0 j) = (((ms : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    cellUp_dist_of_fin f4
  have d_ns : XDPKind.dist (V := HalfPlane ζn) XDPKind.ldp (un (σn : ℤ)) (wn j) = (((ns : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    cellUp_dist_of_fin g4
  have hmsns : ms = ns := by
    rw [loc, d_ns] at d_ms
    exact_mod_cast d_ms.symm
  -- the path inequality
  have d_ml : XDPKind.dist (V := HalfPlane ζ) XDPKind.ldp (u0 l) (w0 j) = (((ml : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    cellUp_dist_of_fin f1
  have d_nk : XDPKind.dist (V := HalfPlane ζn) XDPKind.ldp (un ((k' + 1 : ℕ) : ℤ)) (wn j) =
      (((nk : ℕ) : ℕ∞) : WithBot ℕ∞) := cellUp_dist_of_fin g1
  have P1 := (halfToPlane_dist_eq (halfToPlaneAt ξ 0) XDPKind.ldp (u0 l) (w0 j) used_l used_w0).symm.trans d_ml
  have P3 := (halfToPlane_dist_eq (halfToPlaneAt ξ (n : ℤ)) XDPKind.ldp (un ((k' + 1 : ℕ) : ℤ)) (wn j)
    used_k used_wn).symm.trans d_nk
  obtain ⟨qn, hqn⟩ := cellUp_exists_path_of_ldp P3
  have hsub : {t : ℤ | (n : ℤ) ≤ t} ⊆ {t : ℤ | 0 ≤ t} := fun t (ht : (n : ℤ) ≤ t) => (le_trans (Int.natCast_nonneg n) ht : (0 : ℤ) ≤ t)
  set F := planeEmb ξ n with hF
  have hbb : F.obj yu = (cellUpPlaneMono ξ hsub).obj (planeVtxOf ξ (n : ℤ) (un ((k' + 1 : ℕ) : ℤ))) := by
    have e1 : (yu.1 : HalfPlane ζ) = endId ζ (n + eta ζn k') true := by
      rw [hyk]; simp only [hshift, Nat.add_sub_cancel]
    have e2 : un ((k' + 1 : ℕ) : ℤ) = endId ζn (eta ζn k') true := hyk'
    show planeVtxOf ξ 0 (yu.1 : HalfPlane ζ) = planeVtxOf ξ (n : ℤ) (un ((k' + 1 : ℕ) : ℤ))
    rw [e1, e2, planeVtxOf_endId, planeVtxOf_endId]
    congr 2
    push_cast
    ring
  have hxlF : F.obj xl = planeVtxOf ξ 0 (u0 l) := by
    show planeVtxOf ξ 0 (xl.1 : HalfPlane ζ) = _
    rw [show (xl.1 : HalfPlane ζ) = u0 l from hxl_u]
  have hM : DirectedDistances.ldp (F.obj xl) (planeVtxOf ξ 0 (w0 j)) = (((ml : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hxlF]; exact P1
  have hlen := cellUp_len_add_le' (F.mapPath p) (a := F.obj xl)
    (hxl.elim fun q => ⟨F.mapPath q⟩) (b := F.obj yu) (hyu.elim fun q => ⟨F.mapPath q⟩)
    (b' := (cellUpPlaneMono ξ hsub).obj (planeVtxOf ξ (n : ℤ) (un ((k' + 1 : ℕ) : ℤ)))) hbb
    (e := planeVtxOf ξ 0 (w0 j))
    (e' := (cellUpPlaneMono ξ hsub).obj (planeVtxOf ξ (n : ℤ) (wn j)))
    ((cellUpPlaneMono ξ hsub).mapPath qn) same_w (M := ml) (mapPath_length F p)
    ((mapPath_length (cellUpPlaneMono ξ hsub) qn).trans hqn) hM
  have f3' : X0 l - X0 0 = (ml : ℤ) - m0 := f3
  have f6' : X0 (σ0 : ℤ) - X0 0 = (ms : ℤ) - m0' := f6
  have g3' : Xn ((k' + 1 : ℕ) : ℤ) - Xn 0 = (nk : ℤ) - n0 := g3
  have g6' : Xn (σn : ℤ) - Xn 0 = (ns : ℤ) - n0' := g6
  omega

end BipolarUniversality.Section7
