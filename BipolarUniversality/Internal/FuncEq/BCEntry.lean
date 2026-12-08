/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.BCIdent

/-!
# `A` in terms of the Busemann function `X'` of `M'` (packet P4, part 2)

`Afun X ξ J = XDP(x_0, w) - XDP(y_J, w)` (Busemann sense along the east boundary of `M_{0,∞}`).
`ae_Afun_entry`: a.s., on `E^k_{ij}` (with `J = i + 1 - k`):

* `A + B = X(0) - X(-1) = -busLim X ζ_0 (-1)` (telescoping);
* with `ℓ = |UR(m_{τ-1})|` and `u s` the `s`-th entry of `entryVtx ζ_0 n = urV m_{τ-1}` (so `u_0 = y_J`
  and `c_s = XDP_{M_{0,τ-1}}(x_0, u s)` is a function of the first `τ - 1` steps), eventually in the
  east boundary index `T`: `XDP(y_J, w_T) = N`, `XDP(x_0, w_T) = p`, `p - N = A` and
  `XDP(x_0, w_T) = opt_{s ≤ ℓ} [c_s + (N + X'(j+1+s) - X'(j+1))]`,
  `N + X'(j+1+s) - X'(j+1) ≥ 0`, where `X' = busLim X (shiftSeq ξ τ)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk Filter MeasureTheory

/-- The `T`-th east target vertex of `M_{0,∞}` (`eastVtx ζ (T+1)`), as a vertex of `HalfPlane ζ`. -/
def eastTarget (ζ : ℕ → Step) (T : ℕ) : HalfPlane ζ := hpOf ζ ((eastVtx ζ (T + 1)).getD 0)

/-- `A = XDP(x_0, w) - XDP(y_J, w)` in the Busemann sense (carrier `HalfPlane (shiftSeq ξ 0)`). -/
def Afun (X : XDPKind) (ξ : ℤ → Step) (J : ℕ) : ℤ :=
  busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) ((xk (shiftSeq ξ 0) 0).getD 0)
    ((yVtx (shiftSeq ξ 0) J).getD 0)

theorem planeVtxOf_inj {ξ : ℤ → Step} {x y : HalfPlane (shiftSeq ξ 0)}
    (hx : IsUsedId (shiftSeq ξ 0) x) (hy : IsUsedId (shiftSeq ξ 0) y)
    (h : planeVtxOf ξ 0 x = planeVtxOf ξ 0 y) : x = y :=
  congrArg Subtype.val ((halfToPlaneQEmb (halfToPlaneAt ξ 0)).inj
    (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)

theorem uext_univ (U : ↥(Set.univ : Set ℤ) → ℤ) (k : ℤ) :
    Uext Set.univ U k = U ⟨k, Set.mem_univ k⟩ := by
  simp only [Uext, Set.mem_univ, dite_true]

theorem dist_fin_cast {V : Type*} [Quiver V] {X : XDPKind} {a b : V} {n : ℕ}
    (h : XDPKind.fin? X a b = some n) : XDPKind.dist X a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  dist_of_fin?_eq_some h

theorem ae_Afun_entry (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n : ℕ, BipolarUniversality.tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧
        Afun X ξ (i + 1 - k) + Bfun X ξ (i + 1 - k) = - busLim X (shiftSeq ξ 0) (-1) ∧
        ∃ u : ℕ → ℕ,
          (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length,
            (entryVtx (shiftSeq ξ 0) n)[s]? = some (u s)) ∧
          yVtx (shiftSeq ξ 0) (i + 1 - k) = some (u 0) ∧
          ∀ᶠ T in atTop, ∃ N p : ℕ,
            XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) (u 0))
              (eastTarget (shiftSeq ξ 0) T) = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
            XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0)
              (eastTarget (shiftSeq ξ 0) T) = (((p : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
            (p : ℤ) - N = Afun X ξ (i + 1 - k) ∧
            (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length,
              0 ≤ (N : ℤ) + (Xp X ξ ((j + 1 + s : ℕ) : ℤ) - Xp X ξ ((j + 1 : ℕ) : ℤ))) ∧
            XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0)
              (eastTarget (shiftSeq ξ 0) T) =
              optRange X (stageN (shiftSeq ξ 0) n).UR.length (fun s =>
                XDPKind.dist (V := PastHP (shiftSeq ξ 0) n) X (hpOf (shiftSeq ξ 0) 0) (u s) +
                  ((((N : ℤ) + (Xp X ξ ((j + 1 + s : ℕ) : ℤ) -
                    Xp X ξ ((j + 1 : ℕ) : ℤ))).toNat : ℕ) : ℕ∞)) := by
  filter_upwards [ae_entry_busemann W, ae_stageTau W, ae_busGood_shift W X, ae_qbStep_B W X]
    with ξ hent ⟨hL, hR, hE⟩ hgood hB k i j hk hki hξ
  obtain ⟨n, ht, u, u', P1, P2, Hform⟩ := hent k i j hk hki hξ
  obtain ⟨n2, hpos, hLn, hz, ht2⟩ := hE k i j hk hki hξ
  have hn2 : n2 = n := by
    have := ht.symm.trans ht2
    have h' : n + 1 = n2 + 1 := by exact_mod_cast this
    omega
  subst hn2
  obtain ⟨n3, a, b, ht3, ha, hb, hevB⟩ := hB k i j hk hki hξ
  have hn3 : n3 = n2 := by
    have := ht3.symm.trans ht2
    have h' : n3 + 1 = n2 + 1 := by exact_mod_cast this
    omega
  subst hn3
  have hXp : ∀ k : ℤ, Xp X ξ k = busLim X (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) k := fun k => by
    unfold Xp; rw [tauN_eq ht]
  have hR' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) m ≤ c := by
    rw [shiftSeq_natCast]; exact hR_shiftN hR (n3 + 1)
  have heta : ∀ q, eta (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) q =
      eta (shiftN (n3 + 1) (shiftSeq ξ 0)) q := fun q => by rw [shiftSeq_natCast]
  -- identification of the entry vertices
  have hu : ∀ s ≤ (stageN (shiftSeq ξ 0) n3).UR.length,
      u s = endId (shiftSeq ξ 0) ((n3 + 1) + eta (shiftN (n3 + 1) (shiftSeq ξ 0)) (j + 1 + s))
        false := by
    intro s hs
    obtain ⟨hmem, hxk, hsame, -⟩ := P1 s hs
    have hxk' : xk (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ) =
        some (endId (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ))
          (eta (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) (j + 1 + s)) false) := by
      rw [shiftSeq_natCast]
      exact xk_pos (hR_shiftN hR (n3 + 1)) (by omega)
    have hu' := Option.some.inj (hxk.symm.trans hxk')
    obtain ⟨h1, h2, h3⟩ := hsame
    rw [hu', planeVtxOf_endId, heta] at h3
    refine planeVtxOf_inj h1 ⟨_, false, rfl⟩ ?_
    rw [planeVtxOf_endId, ← h3]
    congr 2
    push_cast; ring
  have hidx : ∀ s ≤ (stageN (shiftSeq ξ 0) n3).UR.length,
      (entryVtx (shiftSeq ξ 0) n3)[s]? = some (u s) := fun s hs => by
    rw [hu s hs]
    exact entry_getElem?_eq_endId (j := j) hz hR hs
  have hyJ : yVtx (shiftSeq ξ 0) (i + 1 - k) = some (u 0) := by
    rw [hu 0 (Nat.zero_le _), Nat.add_zero, endId_east_eq hL hR hk hpos hLn hz]
    exact yVtx_J_eq hL hR hk hki hpos hLn hz
  have hbu : b = u 0 := Option.some.inj (hb.symm.trans hyJ)
  subst hbu
  have hx0 : (xk (shiftSeq ξ 0) 0).getD 0 = 0 := by
    rw [xk_zero, Option.getD_some, endId_zero_false]
  -- the Busemann data of `M_{0,∞}`
  obtain ⟨-, hU0, hadm0⟩ := hgood 0
  have hev0 := hU0.2 _ hadm0 ⟨-1, Set.mem_univ _⟩ ⟨0, Set.mem_univ _⟩
  have hev0' : ∀ᶠ T : ℕ in atTop, ∃ m q : ℕ,
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0)
        (eastTarget (shiftSeq ξ 0) T) = some m ∧
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) a)
        (eastTarget (shiftSeq ξ 0) T) = some q ∧
      (m : ℤ) - q = - busLim X (shiftSeq ξ 0) (-1) := by
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev0
    refine eventually_atTop.2 ⟨N0, fun T hT => ?_⟩
    have hc : ((((T + 1 : ℕ).toPNat' : ℕ+) : ℕ)) = T + 1 := by simp [Nat.toPNat'_coe]
    obtain ⟨m, q, e1, e2, e3⟩ := hN0 (T + 1).toPNat' (by
      rw [← PNat.coe_le_coe]; rw [hc]; have := N0.pos; omega)
    have hxa : xkVtx (shiftSeq ξ 0) (-1) = hpOf (shiftSeq ξ 0) a := by
      unfold xkVtx; rw [ha]; rfl
    have hxz : xkVtx (shiftSeq ξ 0) 0 = hpOf (shiftSeq ξ 0) 0 := by
      unfold xkVtx; rw [hx0]
    have hseq : seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) (T + 1).toPNat' =
        eastTarget (shiftSeq ξ 0) T := by
      simp only [seqOf, eastTarget, hc]
    rw [hseq, hxa] at e2
    rw [hseq, hxz] at e1
    refine ⟨m, q, e1, e2, ?_⟩
    have h0 := hU0.1
    simp only [] at e3 h0
    rw [h0] at e3
    omega
  have hfin : ∀ᶠ T : ℕ in atTop, ∃ m p' : ℕ,
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0)
        (eastTarget (shiftSeq ξ 0) T) = some m ∧
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) (u 0))
        (eastTarget (shiftSeq ξ 0) T) = some p' ∧
      (m : ℤ) - p' = - busLim X (shiftSeq ξ 0) (-1) - Xp X ξ ((j + 1 : ℕ) : ℤ) := by
    filter_upwards [hevB, hev0'] with T h1 ⟨m, q, e1, e2, e3⟩
    obtain ⟨p', q', f1, f2, f3⟩ := (qbStepAlong_eq_some_iff.1 h1)
    have hq : q' = q := Option.some.inj (f2.symm.trans e2)
    subst hq
    exact ⟨m, p', e1, f1, by omega⟩
  have hA : busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) 0 (u 0) =
      - busLim X (shiftSeq ξ 0) (-1) - Xp X ξ ((j + 1 : ℕ) : ℤ) := by
    refine busAlong_eq_of_eventually ?_
    filter_upwards [hfin] with T ⟨m, p', e1, e2, e3⟩
    rw [qbStepAlong_eq_some_iff]
    exact ⟨m, p', e1, e2, e3⟩
  have hAfun : Afun X ξ (i + 1 - k) = - busLim X (shiftSeq ξ 0) (-1) - Xp X ξ ((j + 1 : ℕ) : ℤ) := by
    unfold Afun
    rw [hx0, hb, Option.getD_some]
    exact hA
  have hBfun : Bfun X ξ (i + 1 - k) = Xp X ξ ((j + 1 : ℕ) : ℤ) := by
    unfold Bfun
    rw [ha, hb]
    exact busAlong_eq_of_eventually hevB
  refine ⟨n3, ht, by omega, u, hidx, hyJ, ?_⟩
  -- the entry formula along the east boundary
  obtain ⟨-, hU', hadm'⟩ := hgood ((n3 + 1 : ℕ) : ℤ)
  have hww : ∀ m : ℕ+, SamePlaneVtx ξ (n3 + 1)
      (hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0)
        ((n3 + 1) + eta (shiftN (n3 + 1) (shiftSeq ξ 0)) m) false))
      (seqOf (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) (eastVtx (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ))) m) := by
    intro m
    rw [seqOf_east_eq hR']
    refine ⟨⟨_, false, rfl⟩, ⟨_, false, rfl⟩, ?_⟩
    rw [planeVtxOf_endId, planeVtxOf_endId, heta]
    congr 2
    push_cast; ring
  have hF := Hform X Set.univ (Set.mem_univ 0) (fun k => busLim X (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) k.1)
    hU' (fun s _ => Set.mem_univ _) _ hadm'
    (fun m => hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0)
        ((n3 + 1) + eta (shiftN (n3 + 1) (shiftSeq ξ 0)) m) false)) hww
  obtain ⟨T0, hT0⟩ := eta_east ξ (n3 + 1) hR
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hF
  have hconv : ∀ᶠ T : ℕ in atTop, ∃ N : ℕ,
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) (u 0))
        (eastTarget (shiftSeq ξ 0) T) = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
      (∀ s ≤ (stageN (shiftSeq ξ 0) n3).UR.length,
        0 ≤ (N : ℤ) + (Xp X ξ ((j + 1 + s : ℕ) : ℤ) - Xp X ξ ((j + 1 : ℕ) : ℤ))) ∧
      XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0)
        (eastTarget (shiftSeq ξ 0) T) =
        optRange X (stageN (shiftSeq ξ 0) n3).UR.length (fun s =>
          XDPKind.dist (V := PastHP (shiftSeq ξ 0) n3) X (hpOf (shiftSeq ξ 0) 0) (u s) +
            ((((N : ℤ) + (Xp X ξ ((j + 1 + s : ℕ) : ℤ) -
              Xp X ξ ((j + 1 : ℕ) : ℤ))).toNat : ℕ) : ℕ∞)) := by
    refine eventually_atTop.2 ⟨T0 + (Rw2 (shiftSeq ξ 0) (n3 + 1)).natAbs + M0.val + 1,
      fun T hT => ?_⟩
    have hpos' : 0 ≤ ((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) (n3 + 1) := by omega
    set m : ℕ+ := (((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) (n3 + 1)).toNat.toPNat' with hm
    have hmc : (m : ℕ) = (((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) (n3 + 1)).toNat := by
      rw [hm]; simp only [Nat.toPNat'_coe]; split_ifs with h <;> omega
    have hmM : M0 ≤ m := by
      rw [← PNat.coe_le_coe, hmc]; have := M0.pos; omega
    have heT : eastTarget (shiftSeq ξ 0) T = hpOf (shiftSeq ξ 0) (endId (shiftSeq ξ 0)
        ((n3 + 1) + eta (shiftN (n3 + 1) (shiftSeq ξ 0)) m) false) := by
      unfold eastTarget
      rw [eastVtx_eta hR, Option.getD_some, hT0 (T + 1) (by omega), hmc]
    obtain ⟨N, h1, h2, h3⟩ := hM0 m hmM
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [heT]; exact h1
    · intro s hs
      have := h2 s hs
      simpa only [uext_univ, hXp] using this
    · rw [heT, h3]
      simp only [uext_univ, hXp]
  filter_upwards [hconv, hfin] with T ⟨N, c1, c2, c3⟩ ⟨m, p', e1, e2, e3⟩
  have hp : p' = N := by
    have := (dist_fin_cast e2).symm.trans c1
    exact_mod_cast this
  subst hp
  exact ⟨p', m, c1, dist_fin_cast e1, by omega, c2, c3⟩

end BipolarUniversality.FuncEq
end
