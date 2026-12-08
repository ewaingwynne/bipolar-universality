module

public import BipolarBusemann.Internal.Section4.Thm17Main
public import BipolarBusemann.Internal.Section4.Prop18BEdge
public import BipolarBusemann.Internal.Section4.Prop18YVtx
public import BipolarBusemann.Internal.Section4.Lemma412RDict
public import BipolarBusemann.Internal.Section4.QBusCut
public import BipolarBusemann.Internal.Section4.Prop18YCore
public import BipolarBusemann.Internal.Section4.Thm16East
public import BipolarBusemann.Internal.Section4.CommonCutBead

/-!
# Lemma 6.3, map side: the SDP Busemann functions are negative infinitely often

Source: `paper.txt:L3624-L3638` (Lemma 6.3, first paragraph of the proof), PDF p. 57; [BGW26a, Proposition 3.3].

Let `ζ̂ = Zhat (shiftSeq ξ 0)` be the quadrant walk of `M̂_{0,∞}`.  Its cut vertices `c_i = qbCutVtx ζ̂ i`
(`i ≥ 1`) lie on both boundaries, so `c_i = x_j` for some `j ≥ 1` (`cut_is_east`) and `c_i = y_k` for some `k`
(the leftmost path `β_0` is an infinite simple path, hence leaves the finite bead of `c_i`, and every path
leaving the bead visits `c_i`: `Y_neg_infinite`).  By `eventually_diff_const` (additivity of the SDP distance
at the cut vertex), a Busemann function takes the value `-XDP(x_0, c_i) ≤ -1` there (`cut_value`).  Hence
almost surely `𝒳(k) < 0` and `𝒴(k) < 0` for infinitely many `k` (`ae_X_neg`, `ae_Y_neg`).
-/

public section

open MeasureTheory BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
  Quiver Filter

namespace BipolarUniversality.Sec6

theorem start_mem_vertices {V : Type*} [Quiver V] {z w : V} (p : Quiver.Path z w) : z ∈ p.vertices := by
  induction p with
  | nil => simp [Quiver.Path.vertices]
  | cons p e ih => simp [Quiver.Path.vertices, ih]

theorem sdp_dist_self {V : Type*} [Quiver V] (z : V) :
    XDPKind.dist (V := V) XDPKind.sdp z z = (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  show ((DirectedDistances.sdp z z : ℕ∞) : WithBot ℕ∞) = _
  have : DirectedDistances.sdp z z = 0 := by simp
  rw [this]; rfl

theorem sdp_dist_pos {V : Type*} [Quiver V] {x y : V} (hxy : x ≠ y) {k : ℕ}
    (hk : XDPKind.dist (V := V) XDPKind.sdp x y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞)) : 1 ≤ k := by
  by_contra h
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 : DirectedDistances.sdp x y = 0 := by
    have : ((DirectedDistances.sdp x y : ℕ∞) : WithBot ℕ∞) = (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) := hk
    exact_mod_cast this
  have hr : Quiver.Reachable x y := by
    by_contra hnr
    have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hnr
    rw [h1] at this; simp at this
  obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp hr
  rw [h1] at hq
  have hl : q.length = 0 := by exact_mod_cast hq
  cases q with
  | nil => exact hxy rfl
  | cons p e => simp at hl

/-- A Busemann function takes the value `-k`, `k ≥ 1`, at a boundary vertex which is a cut vertex of `M̂_{0,∞}`. -/
theorem cut_value {ξ : ℤ → Step} (c0 : HatCtx ξ 0) {K : Set ℤ} (h0 : (0 : ℤ) ∈ K)
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (hu0 : u 0 = hatSrc ξ 0) {m : ℤ} (hm : m ∈ K) {i : ℕ}
    (hi : 1 ≤ i) (hz : u m = hatCutVtx ξ 0 i) {n : ℕ} (cn : HatCtx ξ n)
    (hn : hatCutVtx ξ 0 i = hatSrc ξ n)
    {w : ℕ+ → HalfPlane (shiftSeq ξ 0)} (hw : Admissible K u w) (U : K → ℤ)
    (hBus : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) XDPKind.sdp K h0 u U) :
    ∃ k : ℕ, 1 ≤ k ∧ U ⟨m, hm⟩ = -(k : ℤ) := by
  set z := hatCutVtx ξ 0 i with hzdef
  have hx : FinSep (u 0) z := by
    rw [hu0]; exact ⟨hatCutVtx_reach c0 i, path_avoiding_finite c0 i⟩
  have hx' : FinSep z z := by
    refine ⟨⟨Quiver.Path.nil⟩, ?_⟩
    have : AvoidSet z z = ∅ := by
      ext y
      simp only [AvoidSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp⟩
      exact hp (start_mem_vertices p)
    rw [this]; exact Set.finite_empty
  have hf : ∀ y, Nonempty (Quiver.Path (u 0) y) → ∃ k : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) XDPKind.sdp (u 0) y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hu0]; exact fun y hy => dist_finite_hat c0 XDPKind.sdp hy
  have hf' : ∀ y, Nonempty (Quiver.Path z y) → ∃ k : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) XDPKind.sdp z y = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hn]; exact fun y hy => dist_finite_hat cn XDPKind.sdp hy
  have hr0 : Nonempty (Quiver.Path (u 0) z) := by rw [hu0]; exact hatCutVtx_reach c0 i
  obtain ⟨a, ha⟩ := hf z hr0
  have ha' := sdp_dist_self (V := HalfPlane (shiftSeq ξ 0)) z
  have hev := eventually_diff_const XDPKind.sdp ha ha' hx hx' hf hf' hw.1 (hw.2 0 h0)
    (by have := hw.2 m hm; rw [hz] at this; exact this)
  obtain ⟨j', ⟨m1, n1, hm1, hn1, hmn⟩, ⟨m2, n2, hm2, hn2, hBu⟩⟩ :=
    (hev.and (hBus.2 w hw ⟨0, h0⟩ ⟨m, hm⟩)).exists
  have e1 := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) XDPKind.sdp).1 hm2
  have e2 := (qb_fin_eq_some_iff (ζ := shiftSeq ξ 0) XDPKind.sdp).1 hn2
  rw [hz] at e1
  have e1' : (((m2 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((m1 : ℕ) : ℕ∞) : WithBot ℕ∞) := e1.symm.trans hm1
  have e2' : (((n2 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((n1 : ℕ) : ℕ∞) : WithBot ℕ∞) := e2.symm.trans hn1
  have e1'' : m2 = m1 := by exact_mod_cast e1'
  have e2'' : n2 = n1 := by exact_mod_cast e2'
  subst e1'' e2''
  have hU0 : U ⟨0, h0⟩ = 0 := hBus.1
  have hne : u 0 ≠ z := by
    intro h
    have h1 : hatToHalf0 ξ 0 (hatCut ξ 0 i) = hatToHalf0 ξ 0 (hatRoot ξ 0) := by
      apply Subtype.ext
      have : (hatToHalf0 ξ 0 (hatRoot ξ 0)).1 = u 0 := by rw [hu0, hatSrc_eq_root c0]
      rw [this]
      exact h.symm
    have h2 := hatToHalf0_inj c0.hL c0.hR h1
    have h3 := congrArg Subtype.val h2
    have h4 : hpNat (hatCut ξ 0 i).1 = hpNat (hatRoot ξ 0).1 := h3
    have h5 : hpNat (hatRoot ξ 0).1 = 0 := endId_zero_false (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ)))
    have h6 := qbCut_ge c0.hg i
    have h7 : hpNat (hatCut ξ 0 i).1 = hpNat (qbCutVtx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i) := rfl
    omega
  have hapos := sdp_dist_pos hne ha
  refine ⟨a, hapos, ?_⟩
  have hmn' : ((m2 : ℤ)) - n2 = 0 - (a : ℤ) := by exact_mod_cast hmn
  rw [hU0] at hBu
  omega

theorem cmpCtx_of_hatCtx {ξ : ℤ → Step} (c0 : HatCtx ξ 0) : CmpCtx ξ 0 :=
  ⟨c0.hO, c0.hV, c0.hA, c0.h213, fun s hs => absurd hs (Nat.not_lt_zero _), c0.hL, c0.hR, c0.hlink⟩

/-- Every cut vertex `c_i`, `i ≥ 1`, of `M̂_{0,∞}` is a boundary vertex `x_j`, `j ≥ 1`, of `M_{0,∞}`. -/
theorem cut_is_east {ξ : ℤ → Step} (c0 : HatCtx ξ 0) {i : ℕ} (hi : 1 ≤ i) :
    ∃ j : ℕ, 1 ≤ j ∧
      hatCutVtx ξ 0 i = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) j) false) := by
  have hRz := hR_Zhat c0.hL c0.hR
  obtain ⟨-, j, hj⟩ := qbCutVtx_cutVertex c0.hg i
  have e1 := eastVtx_eta hRz j
  rw [hj] at e1
  have e2 : hpNat (qbCutVtx (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) i) =
      endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (eta (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) j) false :=
    Option.some.inj e1
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this
    have := Option.some.inj (hj.symm.trans (eastVtx_zero _))
    have h6 := qbCut_ge c0.hg i
    omega
  refine ⟨j, hj1, ?_⟩
  let aj : QV ξ 0 := ⟨endId (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) (eta (Zhat (shiftSeq ξ ((0 : ℕ) : ℤ))) j) false,
    _, false, rfl⟩
  have haj : hatCut ξ 0 i = aj := Subtype.ext e2
  have h3 := hatToHalf0_endId (cmpCtx_of_hatCtx c0) aj _ false rfl
  unfold hatCutVtx
  rw [haj]
  have h4 := jdict_eta_Zhat c0.hL c0.hR j
  rw [h3, h4, zero_add]
  rfl

/-- Deterministic map side for `X`: the Busemann function along `{x_k}` is negative at the cut vertices. -/
theorem X_neg_infinite {ξ : ℤ → Step} (c0 : HatCtx ξ 0)
    (hctx : ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → HatCtx ξ n)
    (hR0 : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c)
    (u : ℤ → HalfPlane (shiftSeq ξ 0)) (hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)))
    {w : ℕ+ → HalfPlane (shiftSeq ξ 0)} (hw : Admissible Set.univ u w) (U : ℤ → ℤ)
    (hBus : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) XDPKind.sdp Set.univ (Set.mem_univ 0) u
      (fun k => U k.1)) :
    {j : ℕ | U (j : ℤ) < 0}.Infinite := by
  have hu0 : u 0 = hatSrc ξ 0 := by
    have := Option.some.inj ((hu' 0).symm.trans (xk_zero _))
    exact this
  have key : ∀ i : ℕ, ∃ j : ℕ, hatCutVtx ξ 0 (i + 1) = u (j : ℤ) ∧ U (j : ℤ) < 0 := by
    intro i
    obtain ⟨j, hj1, hj⟩ := cut_is_east c0 (i := i + 1) (by omega)
    have hxj : hpNat (u (j : ℤ)) = endId (shiftSeq ξ 0) (eta (shiftSeq ξ 0) j) false :=
      Option.some.inj ((hu' j).symm.trans (xk_pos hR0 (by omega)))
    have hzu : u (j : ℤ) = hatCutVtx ξ 0 (i + 1) := by
      rw [hj]; exact hxj
    have cn : HatCtx ξ (eta (shiftSeq ξ 0) j) := hctx j _ (tauK_pos hR0 j)
    have hn : hatCutVtx ξ 0 (i + 1) = hatSrc ξ (eta (shiftSeq ξ 0) j) := hj
    obtain ⟨k, hk1, hk⟩ := cut_value c0 (Set.mem_univ 0) u hu0 (m := (j : ℤ)) (Set.mem_univ _)
      (i := i + 1) (by omega) hzu cn hn hw (fun k => U k.1) hBus
    refine ⟨j, hzu.symm, ?_⟩
    have : U (j : ℤ) = -(k : ℤ) := hk
    omega
  choose f hf1 hf2 using key
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b hab => ?_) hf2
  have h1 : hatCutVtx ξ 0 (a + 1) = hatCutVtx ξ 0 (b + 1) := by rw [hf1 a, hf1 b, hab]
  have := hatCutVtx_injective c0 h1
  omega

theorem closed_length_zero {ζ : ℕ → Step} {x y : HalfPlane ζ} (h : x = y) (p : Quiver.Path x y) :
    p.length = 0 := by
  subst h; exact path_length_zero_of_closed p

/-- The leftmost path `β_0`, from `x_0 = y_0` to `y_n`, as a path of `M_{0,∞}` through the vertices `y_0, …, y_n`. -/
theorem ypath {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (a : ℕ) : ∀ n : ℕ, ∃ p : Quiver.Path (hpOf ζ (bvtx ζ a)) (hpOf ζ (bvtx ζ (a + n))),
      p.length = n ∧ ∀ v ∈ p.vertices, ∃ m, a ≤ m ∧ m ≤ a + n ∧ v = bvtx ζ m := by
  intro n
  induction n with
  | zero => exact ⟨Quiver.Path.nil, rfl, fun v hv => ⟨a, le_rfl, by omega, by simpa [Quiver.Path.vertices] using hv⟩⟩
  | succ n ih =>
    obtain ⟨p, hp, hv'⟩ := ih
    obtain ⟨e⟩ := p18b_hom (ζ := ζ) hL hR (a := hpOf ζ (bvtx ζ (a + n))) (b := hpOf ζ (bvtx ζ (a + n + 1)))
      (j := a + n) (yVtx_eq_bvtx hL hR _) (yVtx_eq_bvtx hL hR _)
    refine ⟨p.cons e, by simp [hp], fun v hv => ?_⟩
    simp only [Quiver.Path.vertices, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · obtain ⟨m, h1, h2, h3⟩ := hv' v hv
      exact ⟨m, h1, by omega, h3⟩
    · exact ⟨a + n + 1, by omega, by omega, hv⟩

theorem ypath_from {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (a : ℕ) (s : HalfPlane ζ) (hs : s = hpOf ζ (bvtx ζ a)) (n : ℕ) :
    ∃ p : Quiver.Path s (hpOf ζ (bvtx ζ (a + n))),
      p.length = n ∧ ∀ v ∈ p.vertices, ∃ m, a ≤ m ∧ m ≤ a + n ∧ v = bvtx ζ m := by
  subst hs
  exact ypath hL hR a n

theorem bvtx_injective {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : Function.Injective (bvtx ζ) := by
  have key : ∀ a b : ℕ, a < b → bvtx ζ a ≠ bvtx ζ b := by
    intro a b hab h
    obtain ⟨p, hp, -⟩ := ypath hL hR a (b - a)
    have hb : a + (b - a) = b := by omega
    have := closed_length_zero (x := hpOf ζ (bvtx ζ a)) (y := hpOf ζ (bvtx ζ (a + (b - a))))
      (by rw [hb]; exact h) p
    omega
  intro a b h
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (key a b h1)
  · exact h1
  · exact absurd h.symm (key b a h1)

/-- Deterministic map side for `Y`: the Busemann function along `{y_k}` is negative at the cut vertices. -/
theorem Y_neg_infinite {ξ : ℤ → Step} (c0 : HatCtx ξ 0)
    (hctx : ∀ (k : ℤ) (n : ℕ), tauK (shiftSeq ξ 0) k = some n → HatCtx ξ n)
    (hR0 : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c)
    (u : ℤ → HalfPlane (shiftSeq ξ 0))
    (hu' : ∀ k : ℤ, 0 ≤ k → yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)))
    {w : ℕ+ → HalfPlane (shiftSeq ξ 0)} (hw : Admissible (Set.Ici (0 : ℤ)) u w) (U : ℕ → ℤ)
    (hBus : IsBusemann (V := HalfPlane (shiftSeq ξ 0)) XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) u
      (fun k => U k.1.toNat)) :
    {j : ℕ | U j < 0}.Infinite := by
  have hL0 := hL_of_oscZ c0.hO
  have hu0 : u 0 = hatSrc ξ 0 := by
    have h1 := Option.some.inj ((hu' 0 le_rfl).symm.trans (yVtx_eq_bvtx hL0 hR0 0))
    have h2 := y_bvtx_zero_eq hL0
    show hpNat (u 0) = _
    rw [h1, h2]
    rfl
  have key : ∀ i : ℕ, ∃ j : ℕ, hatCutVtx ξ 0 (i + 1) = u (j : ℤ) ∧ U j < 0 := by
    intro i
    obtain ⟨j0, hj1, hj⟩ := cut_is_east c0 (i := i + 1) (by omega)
    have cn : HatCtx ξ (eta (shiftSeq ξ 0) j0) := hctx j0 _ (tauK_pos hR0 j0)
    have hn : hatCutVtx ξ 0 (i + 1) = hatSrc ξ (eta (shiftSeq ξ 0) j0) := hj
    -- the leftmost path meets the cut vertex
    have hbead := hatBeadSet_finite ξ 0 (i + 1)
    have hex : ∃ K : ℕ, hpOf (shiftSeq ξ 0) (bvtx (shiftSeq ξ 0) K) ∉ hatBeadSet ξ 0 (i + 1) := by
      by_contra hall
      push Not at hall
      exact (Set.infinite_of_injective_forall_mem (f := fun K : ℕ => hpOf (shiftSeq ξ 0) (bvtx (shiftSeq ξ 0) K))
        (fun a b hab => bvtx_injective hL0 hR0 hab) hall) hbead
    obtain ⟨K, hK⟩ := hex
    have h0v : hatSrc ξ 0 = hpOf (shiftSeq ξ 0) (bvtx (shiftSeq ξ 0) 0) := by
      show endId (shiftSeq ξ 0) 0 false = bvtx (shiftSeq ξ 0) 0
      exact (y_bvtx_zero_eq hL0).symm
    obtain ⟨p, -, hpv⟩ := ypath_from hL0 hR0 0 (hatSrc ξ 0) h0v K
    have hK' : hpOf (shiftSeq ξ 0) (bvtx (shiftSeq ξ 0) (0 + K)) ∉ hatBeadSet ξ 0 (i + 1) := by
      simpa using hK
    have hvis := path_visits_hatCut c0 (i + 1) hK' p
    obtain ⟨m, -, -, hm⟩ := hpv _ hvis
    refine ⟨m, ?_, ?_⟩
    · have h1 := Option.some.inj ((hu' (m : ℤ) (by positivity)).symm.trans
        (by simpa using yVtx_eq_bvtx hL0 hR0 m))
      show hpNat (hatCutVtx ξ 0 (i + 1)) = hpNat (u (m : ℤ))
      rw [h1]; exact hm
    · have hzu : u (m : ℤ) = hatCutVtx ξ 0 (i + 1) := by
        have h1 := Option.some.inj ((hu' (m : ℤ) (by positivity)).symm.trans
          (by simpa using yVtx_eq_bvtx hL0 hR0 m))
        show hpNat (u (m : ℤ)) = hpNat (hatCutVtx ξ 0 (i + 1))
        rw [h1]; exact hm.symm
      obtain ⟨k, hk1, hk⟩ := cut_value c0 (Set.mem_Ici.2 le_rfl) u hu0 (m := (m : ℤ))
        (Set.mem_Ici.2 (by positivity)) (i := i + 1) (by omega) hzu cn hn hw
        (fun k => U k.1.toNat) hBus
      have : U m = -(k : ℤ) := by simpa using hk
      omega
  choose f hf1 hf2 using key
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b hab => ?_) hf2
  have h1 : hatCutVtx ξ 0 (a + 1) = hatCutVtx ξ 0 (b + 1) := by rw [hf1 a, hf1 b, hab]
  have := hatCutVtx_injective c0 h1
  omega

theorem ae_X_neg (W : Weights) {X : (ℤ → Step) → ℤ → ℤ}
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, X ξ (k : ℤ) < 0 := by
  filter_upwards [hBX, ae_east_admissible W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W,
    ae_hatCtx W] with ξ hB hadm hO hctx
  obtain ⟨u, hu, hBus⟩ := hB
  have hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hR0 := hR_of_oscZ hO
  have c0 : HatCtx ξ 0 := hctx 0 0 (by
    have := tauK_pos hR0 0
    rw [eta_zero] at this
    exact this)
  exact Nat.frequently_atTop_iff_infinite.2
    (X_neg_infinite c0 hctx hR0 u hu' (hadm u hu') (fun k => X ξ k) hBus)

theorem ae_Y_neg (W : Weights) {Y : (ℤ → Step) → ℕ → ℤ}
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, Y ξ k < 0 := by
  filter_upwards [hBY, ae_east_admissible_tails W, BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W,
    ae_hatCtx W] with ξ hB hadm hO hctx
  obtain ⟨u, hu, hBus⟩ := hB
  have hu' : ∀ k : ℤ, 0 ≤ k → yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) :=
    fun k hk => hu k (Set.mem_Ici.2 hk)
  have hR0 := hR_of_oscZ hO
  have hL0 := hL_of_oscZ hO
  have c0 : HatCtx ξ 0 := hctx 0 0 (by
    have := tauK_pos hR0 0
    rw [eta_zero] at this
    exact this)
  have hw := hadm (Set.Ici (0 : ℤ)) u (fun k hk => by
    obtain ⟨m, hm⟩ := yVtx_tail hL0 k.toNat
    refine ⟨m, ?_⟩
    have h1 := Option.some.inj ((hu' k (Set.mem_Ici.1 hk)).symm.trans (yVtx_eq_bvtx hL0 hR0 k.toNat))
    rw [← h1] at hm
    exact hm.symm ▸ rfl)
  exact Nat.frequently_atTop_iff_infinite.2
    (Y_neg_infinite c0 hctx hR0 u hu' hw (fun k => Y ξ k) hBus)

end BipolarUniversality.Sec6
