/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryBusemann
public import BipolarBusemann.Internal.Section4.Prop41LawMain

/-!
# Identification of `B` with the Busemann function of `M' = M_{τ,∞}` (packet P4, part 1)

* `ae_busGood_shift`: almost surely, simultaneously for all shifts `m`, the one-sided walk
  `shiftSeq ξ m` has the Busemann function `busLim` on `K = ℤ`, along the admissible east boundary.
* `eta_shift_eq`, `east_match`: the east boundary vertex `eastVtx (shiftSeq ξ 0) T` of `M_{0,∞}` and the
  east boundary vertex `eastVtx (shiftSeq ξ a) (T + R(a))` of `M_{a,∞}` are the same plane vertex, for `T`
  large (deterministic, from `R`-records).
* `Bfun`, `ae_Bfun_eq`: on `E^k_{ij}`, `B = XDP(y_J, w) - XDP(x_{-1}, w)` (Busemann sense,
  `busAlong` along the east boundary of `M_{0,∞}`) equals `X'(j+1)`, `X' = busLim X (shiftSeq ξ τ)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk Filter MeasureTheory

/-! ### Shifts of the two-sided walk -/

theorem measurePreserving_shiftZ (W : Weights) (m : ℤ) :
    MeasurePreserving (fun (ξ : ℤ → Step) (i : ℤ) => ξ (i + m)) W.lawZ W.lawZ := by
  have hm : Measurable (fun (ξ : ℤ → Step) (i : ℤ) => ξ (i + m)) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + m)
  refine ⟨hm, ?_⟩
  have hg : Function.Injective (fun i : ℤ => i + m) := fun a b h => by simpa using h
  rw [Weights.lawZ]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  have : (fun (ξ : ℤ → Step) (i : ℤ) => ξ (i + m)) ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image (fun i : ℤ => i + m))) (fun j => t (Function.invFun (fun i : ℤ => i + m) j)) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [Function.leftInverse_invFun hg i]; exact h i hi
    · intro h i hi
      have := h (i + m) ⟨i, hi, rfl⟩
      rwa [Function.leftInverse_invFun hg i] at this
  rw [this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.leftInverse_invFun hg i]
  · intro i _ j _ h; exact hg h

/-- A `lawZ`-a.s. property of `shiftSeq ξ 0` holds a.s. simultaneously for all `shiftSeq ξ m`. -/
theorem ae_all_shiftZ (W : Weights) {P : (ℕ → Step) → Prop}
    (h : ∀ᵐ ξ ∂W.lawZ, P (shiftSeq ξ 0)) : ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, P (shiftSeq ξ m) := by
  refine ae_all_iff.2 fun m => ?_
  have := (measurePreserving_shiftZ W m).quasiMeasurePreserving.ae h
  filter_upwards [this] with ξ hξ
  have e : shiftSeq (fun i : ℤ => ξ (i + m)) 0 = shiftSeq ξ m := by
    funext i; simp only [shiftSeq]; congr 1; ring
  simpa [e] using hξ

/-- The good event for the Busemann function of one one-sided walk. -/
def BusGood (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  (∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) ∧
  IsBusemann (V := HalfPlane ζ) X Set.univ (Set.mem_univ 0) (xkVtx ζ) (fun k => busLim X ζ k.1) ∧
  Admissible Set.univ (xkVtx ζ) (seqOf ζ (eastVtx ζ))

theorem ae_busGood (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ, BusGood X (shiftSeq ξ 0) := by
  filter_upwards [ae_thm16 W X, ae_east_admissible W,
    BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ h16 hadm hO
  obtain ⟨-, u, hu, hB⟩ := h16
  have hux : u = xkVtx (shiftSeq ξ 0) := by
    funext k
    have := hu k (Set.mem_univ k)
    unfold xkVtx
    rw [this]
    rfl
  subst hux
  exact ⟨hR_of_oscZ hO, hB, hadm _ (fun k => hu k (Set.mem_univ k))⟩

theorem ae_busGood_shift (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, BusGood X (shiftSeq ξ m) :=
  ae_all_shiftZ W (ae_busGood W X)


/-! ### East boundary vertices of `M_{0,∞}` and `M_{a,∞}` -/

/-- The first time `R ≤ -T` of `ζ` is `a +` the first time `R' ≤ -T'` of `shiftN a ζ`, when `T' = T + R(a)`
and the `R`-minimum before `a` is above `-T`. -/
theorem eta_shift_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (a T T' : ℕ)
    (hT' : (T' : ℤ) = (T : ℤ) + Rw2 ζ a) (hlt : ∀ t < a, -(T : ℤ) < Rw2 ζ t) :
    eta ζ T = a + eta (shiftN a ζ) T' := by
  have hR' := hR_shiftN hR a
  obtain ⟨s1, s2⟩ := eta_spec hR T
  obtain ⟨t1, t2⟩ := eta_spec hR' T'
  have key : ∀ s : ℕ, Rw2 (shiftN a ζ) s ≤ -(T' : ℤ) ↔ Rw2 ζ (a + s) ≤ -(T : ℤ) := by
    intro s; rw [Rw2_shiftN]; omega
  apply le_antisymm
  · by_contra hcon
    push Not at hcon
    have := s2 (a + eta (shiftN a ζ) T') hcon
    have h2 := (key _).1 t1
    omega
  · have hge : a ≤ eta ζ T := by
      by_contra hcon
      push Not at hcon
      have := hlt _ hcon
      omega
    obtain ⟨s, hs⟩ : ∃ s, eta ζ T = a + s := ⟨eta ζ T - a, by omega⟩
    have h3 := (key s).2 (by rw [← hs]; exact s1)
    have h4 : eta (shiftN a ζ) T' ≤ s := by
      by_contra hcon
      push Not at hcon
      have := t2 s hcon
      omega
    omega

/-- For large `T`, `η_T = a + η'_{T + R(a)}` (`η'` the first-passage time of the walk shifted by `a`). -/
theorem eta_east (ξ : ℤ → Step) (a : ℕ) (hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      eta (shiftSeq ξ 0) T = a + eta (shiftN a (shiftSeq ξ 0)) ((T : ℤ) + Rw2 (shiftSeq ξ 0) a).toNat := by
  set ζ := shiftSeq ξ 0 with hζ
  refine ⟨(Finset.range (a + 1)).sup (fun t => (Rw2 ζ t).natAbs) + 1, fun T hT => ?_⟩
  have hb : ∀ t ≤ a, (Rw2 ζ t).natAbs < T := fun t ht => by
    have := Finset.le_sup (f := fun t => (Rw2 ζ t).natAbs) (Finset.mem_range.2 (by omega : t < a + 1))
    omega
  have hlt : ∀ t < a, -(T : ℤ) < Rw2 ζ t := fun t ht => by
    have := hb t ht.le; omega
  have hpos : 0 ≤ (T : ℤ) + Rw2 ζ a := by have := hb a le_rfl; omega
  exact eta_shift_eq hR a T _ (by omega) hlt

/-- Vertices of the east boundary of `M_{0,∞}` and `M_{a,∞}` agree as plane vertices for large indices:
`eastVtx (shiftSeq ξ 0) T` and `eastVtx (shiftSeq ξ a) (T + R(a))`. -/
theorem east_match (ξ : ℤ → Step) (a : ℕ) (hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c) :
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      SamePlaneVtx ξ a (hpOf (shiftSeq ξ 0) ((eastVtx (shiftSeq ξ 0) T).getD 0))
        (hpOf (shiftSeq ξ (a : ℤ))
          ((eastVtx (shiftSeq ξ (a : ℤ)) (T + Rw2 (shiftSeq ξ 0) a).toNat).getD 0)) := by
  set ζ := shiftSeq ξ 0 with hζ
  obtain ⟨T0, hT0⟩ := eta_east ξ a hR
  refine ⟨T0, fun T hT => ?_⟩
  have hR' : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ (a : ℤ)) n ≤ c := by
    rw [shiftSeq_natCast]; exact hR_shiftN hR a
  have e1 := hT0 T hT
  rw [eastVtx_eta hR, eastVtx_eta hR', Option.getD_some, Option.getD_some]
  refine ⟨⟨_, false, rfl⟩, ⟨_, false, rfl⟩, ?_⟩
  rw [planeVtxOf_endId, planeVtxOf_endId]
  have e2 : eta (shiftSeq ξ (a : ℤ)) ((T : ℤ) + Rw2 ζ a).toNat =
      eta (shiftN a ζ) ((T : ℤ) + Rw2 ζ a).toNat := by rw [shiftSeq_natCast]
  rw [e1, e2]
  congr 2
  push_cast; ring

/-! ### Transport of a Busemann increment from `M'` to `M_{0,∞}` -/

/-- **Transport.**  Let `b0, a0` be vertices of `M_{0,∞}` with `FutureOnlyFrom ξ m`, equal as plane
vertices to the vertices `b', a'` of `M_{m,∞}`.  If the increment of the east-boundary distances from
`b'`, `a'` in `M_{m,∞}` is eventually the constant `c`, then `busAlong` of `M_{0,∞}` from `b0`, `a0` along
its own east boundary is `c`. -/
theorem qbStepAlong_transport {ξ : ℤ → Step} {m : ℕ} {X : XDPKind} {b0 a0 b' a' : ℕ} {c : ℤ}
    (hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c)
    (Fb : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) b0)))
    (Fa : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) a0)))
    (Sb : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) b0) (hpOf (shiftSeq ξ (m : ℤ)) b'))
    (Sa : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) a0) (hpOf (shiftSeq ξ (m : ℤ)) a'))
    (hev : ∀ᶠ j in atTop, ∃ p q : ℕ,
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ (m : ℤ))) X (hpOf _ b')
        (seqOf (shiftSeq ξ (m : ℤ)) (eastVtx (shiftSeq ξ (m : ℤ))) j) = some p ∧
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ (m : ℤ))) X (hpOf _ a')
        (seqOf (shiftSeq ξ (m : ℤ)) (eastVtx (shiftSeq ξ (m : ℤ))) j) = some q ∧
      (p : ℤ) - q = c) :
    ∀ᶠ T in atTop, qbStepAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) b0 a0 T = some c := by
  obtain ⟨T0, hT0⟩ := east_match ξ m hR
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  rw [eventually_atTop]
  refine ⟨T0 + (Rw2 (shiftSeq ξ 0) m).natAbs + N0 + 1, fun T hT => ?_⟩
  have hS := hT0 (T + 1) (by omega)
  have hpos : 0 ≤ ((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) m := by omega
  have hge : N0 ≤ (((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) m).toNat.toPNat' := by
    rw [← PNat.coe_le_coe]; simp only [Nat.toPNat'_coe]
    split_ifs with h <;> omega
  obtain ⟨p, q, e1, e2, e3⟩ := hN0 _ hge
  have hc : ((((((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) m).toNat.toPNat' : ℕ+) : ℕ)) =
      (((T + 1 : ℕ) : ℤ) + Rw2 (shiftSeq ξ 0) m).toNat := by
    simp only [Nat.toPNat'_coe]
    split_ifs with h <;> omega
  simp only [seqOf, hc] at e1 e2
  rw [qbStepAlong_eq_some_iff]
  exact ⟨p, q, by rw [half_fin_eq_of_futureOnlyFrom Fb Sb hS X]; exact e1,
    by rw [half_fin_eq_of_futureOnlyFrom Fa Sa hS X]; exact e2, e3⟩

theorem busAlong_transport {ξ : ℤ → Step} {m : ℕ} {X : XDPKind} {b0 a0 b' a' : ℕ} {c : ℤ}
    (hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c)
    (Fb : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) b0)))
    (Fa : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) a0)))
    (Sb : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) b0) (hpOf (shiftSeq ξ (m : ℤ)) b'))
    (Sa : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) a0) (hpOf (shiftSeq ξ (m : ℤ)) a'))
    (hev : ∀ᶠ j in atTop, ∃ p q : ℕ,
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ (m : ℤ))) X (hpOf _ b')
        (seqOf (shiftSeq ξ (m : ℤ)) (eastVtx (shiftSeq ξ (m : ℤ))) j) = some p ∧
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ (m : ℤ))) X (hpOf _ a')
        (seqOf (shiftSeq ξ (m : ℤ)) (eastVtx (shiftSeq ξ (m : ℤ))) j) = some q ∧
      (p : ℤ) - q = c) :
    busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) b0 a0 = c :=
  busAlong_eq_of_eventually (qbStepAlong_transport hR Fb Fa Sb Sa hev)

/-! ### `B` -/

/-- `τ = tauNeg ξ` as a natural number (junk `0` if infinite). -/
def tauN (ξ : ℤ → Step) : ℕ := (BipolarUniversality.tauNeg ξ).toNat

/-- The Busemann function `X'` of `M' = M_{τ,∞}`, canonical version. -/
def Xp (X : XDPKind) (ξ : ℤ → Step) (k : ℤ) : ℤ := busLim X (shiftSeq ξ (tauN ξ : ℤ)) k

/-- `B = XDP(y_J, w) - XDP(x_{-1}, w)` in the Busemann sense: the eventually constant increment along
the east boundary `eastVtx` of `M_{0,∞}` (carrier `HalfPlane (shiftSeq ξ 0)`). -/
def Bfun (X : XDPKind) (ξ : ℤ → Step) (J : ℕ) : ℤ :=
  busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) ((yVtx (shiftSeq ξ 0) J).getD 0)
    ((xk (shiftSeq ξ 0) (-1)).getD 0)

theorem tauN_eq {ξ : ℤ → Step} {n : ℕ} (h : BipolarUniversality.tauNeg ξ = ((n + 1 : ℕ) : ℕ∞)) :
    tauN ξ = n + 1 := by
  simp [tauN, h]

/-- **Eventual form of `B = X'(j+1)`.**  Almost surely, on `E^k_{ij}` (with `J = i + 1 - k`, `τ = n + 1`),
`x_{-1} = a`, `y_J = b` (vertex ids of `M_{0,∞}`) and, along the east boundary of `M_{0,∞}`, eventually
`XDP(b, w_T) - XDP(a, w_T) = X'(j+1)` (both distances finite). -/
theorem ae_qbStep_B (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n a b : ℕ, BipolarUniversality.tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧
        xk (shiftSeq ξ 0) (-1) = some a ∧ yVtx (shiftSeq ξ 0) (i + 1 - k) = some b ∧
        ∀ᶠ T in atTop, qbStepAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) b a T =
          some (Xp X ξ ((j + 1 : ℕ) : ℤ)) := by
  filter_upwards [ae_locality_E W, ae_busGood_shift W X, ae_hL_hR W] with ξ hloc hgood hLR k i j hk hki hE
  obtain ⟨n, ht, ⟨a, a', ha, ha', Sa, Fa⟩, ⟨b, b', hb, hb', Sb, Fb⟩, -⟩ := hloc k i j hk hki hE
  have htn := tauN_eq ht
  obtain ⟨-, hU, hadm⟩ := hgood ((n + 1 : ℕ) : ℤ)
  refine ⟨n, a, b, ht, ha, hb, ?_⟩
  unfold Xp
  rw [htn]
  have hxk : ∀ (k : ℤ) (v : ℕ), xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) k = some v →
      xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) k = hpOf (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) v := by
    intro k v h; unfold xkVtx; rw [h]; rfl
  refine qbStepAlong_transport (m := n + 1) hLR.2 Fb Fa Sb Sa ?_
  have := hU.2 _ hadm ⟨0, Set.mem_univ 0⟩ ⟨((j + 1 : ℕ) : ℤ), Set.mem_univ _⟩
  filter_upwards [this] with J ⟨p, q, e1, e2, e3⟩
  rw [hxk _ _ hb'] at e1
  rw [hxk _ _ (by simpa using ha')] at e2
  have h0 := hU.1
  refine ⟨p, q, e1, e2, ?_⟩
  simp only [] at e3 h0
  rw [h0] at e3
  have : busLim X (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) = (p : ℤ) - q := by omega
  exact this.symm

/-- **`B = X'(j+1)`.**  Almost surely, on `E^k_{ij}` (with `J = i + 1 - k`),
`B = XDP(y_J, w) - XDP(x_{-1}, w) = X'(j+1) = X'(j+1) - X'(0)`, where `X' = busLim X (shiftSeq ξ τ)`. -/
theorem ae_Bfun_eq (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      Bfun X ξ (i + 1 - k) = Xp X ξ ((j + 1 : ℕ) : ℤ) := by
  filter_upwards [ae_qbStep_B W X] with ξ h k i j hk hki hE
  obtain ⟨n, a, b, -, ha, hb, hev⟩ := h k i j hk hki hE
  unfold Bfun
  rw [ha, hb]
  exact busAlong_eq_of_eventually hev

end BipolarUniversality.FuncEq
end
