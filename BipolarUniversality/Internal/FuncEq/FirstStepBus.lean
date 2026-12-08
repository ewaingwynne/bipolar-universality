/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.BCLeft
public import BipolarUniversality.Internal.FuncEq.Locality
public import BipolarUniversality.Internal.FuncEq.YHat

/-!
# First-step analysis, part 1: eventual increments along the east boundary (packet P7)

`EvInc X ζ a b c` says that the increment `XDP(a, w_T) - XDP(b, w_T)` along the east boundary of the
half-plane map built from `ζ` is eventually the constant `c` (both distances finite), the `qbStepAlong`
formulation of the Busemann increment.  This part collects the algebra of `EvInc` (sum, negation,
uniqueness), its extraction from `IsBusemann` along an admissible sequence, its transport from
`M_{m,∞}` to `M_{0,∞}` (`evInc_transport`, from `qbStepAlong_transport`), the good event `ZGood` for the
`z`-family, and the computation of `X(1) - Y(1)` as an increment between `x_1` and `y_1`
(`sub_eq_of_evInc`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
  MeasureTheory

/-- The increment of east-boundary distances from `a` and `b` is eventually the constant `c`. -/
def EvInc (X : XDPKind) (ζ : ℕ → Step) (a b : ℕ) (c : ℤ) : Prop :=
  ∀ᶠ T in atTop, qbStepAlong X ζ (eastVtx ζ) a b T = some c

theorem EvInc.neg {X : XDPKind} {ζ : ℕ → Step} {a b : ℕ} {c : ℤ} (h : EvInc X ζ a b c) :
    EvInc X ζ b a (-c) :=
  h.mono fun T hT => (qbStepAlong_swap X ζ (eastVtx ζ) a b T c).1 hT

theorem EvInc.add {X : XDPKind} {ζ : ℕ → Step} {a b d : ℕ} {c e : ℤ} (h1 : EvInc X ζ a b c)
    (h2 : EvInc X ζ b d e) : EvInc X ζ a d (c + e) := by
  filter_upwards [h1, h2] with T h1 h2
  rw [qbStepAlong_eq_some_iff] at h1 h2 ⊢
  obtain ⟨p, q, hp, hq, hc⟩ := h1
  obtain ⟨p', q', hp', hq', he⟩ := h2
  have : q = p' := Option.some.inj (hq.symm.trans hp')
  subst this
  exact ⟨p, q', hp, hq', by omega⟩

theorem EvInc.unique {X : XDPKind} {ζ : ℕ → Step} {a b : ℕ} {c c' : ℤ} (h : EvInc X ζ a b c)
    (h' : EvInc X ζ a b c') : c = c' := by
  obtain ⟨T, h1, h2⟩ := (h.and h').exists
  exact Option.some.inj (h1.symm.trans h2)

theorem EvInc.congr_val {X : XDPKind} {ζ : ℕ → Step} {a b : ℕ} {c c' : ℤ} (h : EvInc X ζ a b c)
    (hc : c = c') : EvInc X ζ a b c' := hc ▸ h

/-- Extraction of an eventual increment from the Busemann property along an admissible sequence. -/
theorem evInc_of_isBusemann {X : XDPKind} {ζ : ℕ → Step} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K}
    {u : ℤ → HalfPlane ζ} {U : K → ℤ}
    (hB : IsBusemann (V := HalfPlane ζ) X K h0 u U)
    (hadm : Admissible K u (seqOf ζ (eastVtx ζ))) (k k' : K) :
    EvInc X ζ (hpNat (u k')) (hpNat (u k)) (U k' - U k) := by
  have hev := hB.2 (seqOf ζ (eastVtx ζ)) hadm k k'
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [EvInc, eventually_atTop]
  refine ⟨(N : ℕ), fun m hm => ?_⟩
  obtain ⟨p, q, h1, h2, h3⟩ := hN m.succPNat (by
    rw [← PNat.coe_le_coe]; simp only [Nat.succPNat_coe]; have := N.pos; omega)
  rw [qbStepAlong_eq_some_iff]
  exact ⟨p, q, h1, h2, h3.symm⟩

/-- Converting the `ℕ`-indexed eventual statement to the `ℕ+`-indexed one of
`qbStepAlong_transport`. -/
theorem hev_of_evInc {X : XDPKind} {ζ : ℕ → Step} {b a : ℕ} {c : ℤ} (h : EvInc X ζ b a c) :
    ∀ᶠ j : ℕ+ in atTop, ∃ p q : ℕ,
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ b) (seqOf ζ (eastVtx ζ) j) = some p ∧
      XDPKind.fin? (V := HalfPlane ζ) X (hpOf ζ a) (seqOf ζ (eastVtx ζ) j) = some q ∧
        (p : ℤ) - q = c := by
  rw [EvInc, eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  rw [eventually_atTop]
  refine ⟨(N + 1).toPNat', fun j hj => ?_⟩
  have hj' : N + 1 ≤ (j : ℕ) := by
    have := PNat.coe_le_coe _ _ |>.2 hj
    simpa using this
  obtain ⟨T, hT⟩ : ∃ T, (j : ℕ) = T + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  have := hN T (by omega)
  rw [qbStepAlong_eq_some_iff] at this
  obtain ⟨p, q, h1, h2, h3⟩ := this
  refine ⟨p, q, ?_, ?_, h3⟩
  · simpa only [seqOf, hT] using h1
  · simpa only [seqOf, hT] using h2

/-- **Transport of an eventual increment from `M_{m,∞}` to `M_{0,∞}`.** -/
theorem evInc_transport {ξ : ℤ → Step} {m : ℕ} {X : XDPKind} {b0 a0 b' a' : ℕ} {c : ℤ}
    (hR : ∀ c : ℤ, ∃ n, Rw2 (shiftSeq ξ 0) n ≤ c)
    (Fb : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) b0)))
    (Fa : FutureOnlyFrom ξ m (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) a0)))
    (Sb : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) b0) (hpOf (shiftSeq ξ (m : ℤ)) b'))
    (Sa : SamePlaneVtx ξ m (hpOf (shiftSeq ξ 0) a0) (hpOf (shiftSeq ξ (m : ℤ)) a'))
    (h : EvInc X (shiftSeq ξ (m : ℤ)) b' a' c) :
    EvInc X (shiftSeq ξ 0) b0 a0 c :=
  qbStepAlong_transport hR Fb Fa Sb Sa (hev_of_evInc h)

/-! ### The good events -/

/-- The family `z_k`, `k ∈ ℤ` (`z_{k.toNat}`), as vertices of `HalfPlane ζ`. -/
def zFam (ζ : ℕ → Step) (k : ℤ) : HalfPlane ζ := hpOf ζ ((zVtx ζ k.toNat).getD 0)

/-- The good event for the Busemann function `busLimZ` along `z_k`, `k ≥ 0`. -/
def ZGood (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  IsBusemann (V := HalfPlane ζ) X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (zFam ζ)
    (fun k => busLimZ X ζ k.1.toNat) ∧
  Admissible (Set.Ici 0) (zFam ζ) (seqOf ζ (eastVtx ζ))

theorem ae_ZGood (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ, ZGood X (shiftSeq ξ 0) := by
  filter_upwards [prop18_z_unconditional W X, ae_east_admissible_tails W, ae_zVtx_isSome W]
    with ξ h18 hadm hz
  obtain ⟨-, u, hu, hB⟩ := h18
  have hux : ∀ k ∈ Set.Ici (0 : ℤ), u k = zFam (shiftSeq ξ 0) k := fun k hk => by
    have : zVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) := hu k hk
    unfold zFam
    rw [this]; rfl
  refine ⟨isBusemann_congr hux hB, hadm _ _ fun k hk => ?_⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hz (k.toNat + 1))
  obtain ⟨m, hm⟩ := zVtx_tail_of_succ (hu k hk) hw'
  exact ⟨m, by rw [← hux k hk]; exact hm⟩

theorem ae_ZGood_shift (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, ZGood X (shiftSeq ξ m) :=
  ae_all_shiftZ W (ae_ZGood W X)

theorem busLim_zero' (X : XDPKind) (ζ : ℕ → Step) : busLim X ζ 0 = 0 := by
  unfold busLim; exact busAlong_self _ _ _ _

theorem busLimY_zero' (X : XDPKind) (ζ : ℕ → Step) : busLimY X ζ 0 = 0 := by
  unfold busLimY; exact busAlong_self _ _ _ _

theorem busLimZ_zero' (X : XDPKind) (ζ : ℕ → Step) : busLimZ X ζ 0 = 0 := by
  unfold busLimZ; exact busAlong_self _ _ _ _

/-! ### `X(1) - Y(1)` as an increment -/

theorem yVtx_zero' (ζ : ℕ → Step) : yVtx ζ 0 = some (endId ζ 0 false) := rfl

/-- If `x_1 = a`, `y_1 = b` and the increment of the east distances from `a` and `b` is eventually `c`,
then `X(1) - Y(1) = c` (`X(1) = XDP(x_1) - XDP(x_0)`, `Y(1) = XDP(y_1) - XDP(y_0)`, `x_0 = y_0`). -/
theorem sub_eq_of_evInc {X : XDPKind} {ζ : ℕ → Step} (hBG : BusGood X ζ) (hYG : YGood X ζ)
    {a b : ℕ} (ha : xk ζ 1 = some a) (hb : yVtx ζ 1 = some b) {c : ℤ} (h : EvInc X ζ a b c) :
    busLim X ζ 1 - busLimY X ζ 1 = c := by
  have e1 := evInc_of_isBusemann hBG.2.1 hBG.2.2 ⟨0, Set.mem_univ 0⟩ ⟨1, Set.mem_univ 1⟩
  have e2 := evInc_of_isBusemann hYG.1 hYG.2 ⟨0, Set.mem_Ici.2 le_rfl⟩
    ⟨1, Set.mem_Ici.2 (by norm_num)⟩
  have hx1 : hpNat (xkVtx ζ 1) = a := by simp [xkVtx, ha]
  have hx0 : hpNat (xkVtx ζ 0) = endId ζ 0 false := by simp [xkVtx, xk_zero]
  have hy1 : hpNat (yFam ζ ((⟨1, Set.mem_Ici.2 (by norm_num)⟩ : Set.Ici (0 : ℤ)) : ℤ)) = b := by
    simp [yFam, hb]
  have hy0 : hpNat (yFam ζ ((⟨0, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (0 : ℤ)) : ℤ)) = endId ζ 0 false := by
    simp [yFam, yVtx_zero']
  have h0 : (busLim X ζ ((⟨0, Set.mem_univ 0⟩ : (Set.univ : Set ℤ)) : ℤ)) = 0 := busLim_zero' X ζ
  have h0' : busLimY X ζ ((⟨0, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (0 : ℤ)) : ℤ).toNat = 0 := busLimY_zero' X ζ
  simp only [hx1, hx0] at e1
  simp only [hy1, hy0] at e2
  have e1' : EvInc X ζ a (endId ζ 0 false) (busLim X ζ 1) := by
    refine e1.congr_val ?_
    simp only [] at h0 ⊢
    omega
  have e2' : EvInc X ζ b (endId ζ 0 false) (busLimY X ζ 1) := by
    refine e2.congr_val ?_
    simp only [Int.toNat_one, Int.toNat_zero] at h0' ⊢
    omega
  have := (e1'.add e2'.neg).unique h
  omega

end BipolarUniversality.FuncEq

end
