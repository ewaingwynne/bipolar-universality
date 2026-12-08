/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.BCIdent
public import BipolarBusemann.Internal.Section4.Prop18YMain
public import BipolarBusemann.Internal.Section4.BdDictZ
public import BipolarBusemann.Internal.Section4.BdDictLB

/-!
# `C` as the Busemann increment of the left boundary of `M'` (packet P4, part 3)

* `YDict`, `ae_YDict_shift`: the vertex `y_k` of a half plane `M_{m,∞}` is the image of the vertex `y_k` of
  the quadrant map `Ẑ(M̂_{m,∞})`, for all shifts `m` simultaneously (from `ae_lb_y` and `ae_all_shiftZ`).
* `ae_z_y'_same`: with `ae_lb_z`, the first vertex `z_1 = leftVtxHalf (x_{-1}) 1` of the z-path of
  `M_{0,∞}` is the same plane vertex as `y'_1` of `M' = M_{τ,∞}` on `E^k_{ij}`.
* `YGood`, `ae_YGood_shift`: Busemann function `busLimY` of the family `y_k`, `k ≥ 0`, of every `M_{m,∞}`.
* `Cfun`, `Yp`, `ae_Cfun_eq`: on `E^k_{ij}`, `C = Y_{-1}(0) - Y_{-1}(1) = -Y'(1)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk Filter MeasureTheory

/-- `y_k` of `M_{0,∞}` is the image of `y_k` of the quadrant walk `Ẑ`. -/
def YDict (ζ : ℕ → Step) : Prop := ∀ k : ℕ, ∃ a : UsedHP (Zhat ζ), yVtx (Zhat ζ) k = some a.1 ∧
  yVtx ζ k = some (endId ζ (jdict ζ (Classical.choose a.2))
    (Classical.choose (Classical.choose_spec a.2)))

theorem ae_YDict (W : Weights) : ∀ᵐ ξ ∂W.lawZ, YDict (shiftSeq ξ 0) := by
  filter_upwards [ae_lb_y W] with ξ h k
  obtain ⟨a, -, h1, h2⟩ := h k
  refine ⟨a, h1, ?_⟩
  simp only [hatToHalf0, Nat.cast_zero, Nat.zero_add] at h2
  exact h2

theorem ae_YDict_shift (W : Weights) : ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, YDict (shiftSeq ξ m) :=
  ae_all_shiftZ W (ae_YDict W)

/-- The family `y_k`, `k ∈ ℤ` (`y_{k.toNat}`), as vertices of `HalfPlane ζ`. -/
def yFam (ζ : ℕ → Step) (k : ℤ) : HalfPlane ζ := hpOf ζ ((yVtx ζ k.toNat).getD 0)

/-- The good event for the Busemann function `busLimY` along `y_k`, `k ≥ 0`. -/
def YGood (X : XDPKind) (ζ : ℕ → Step) : Prop :=
  IsBusemann (V := HalfPlane ζ) X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (yFam ζ)
    (fun k => busLimY X ζ k.1.toNat) ∧
  Admissible (Set.Ici 0) (yFam ζ) (seqOf ζ (eastVtx ζ))

theorem isBusemann_congr {V : Type*} [Quiver V] {X : XDPKind} {K : Set ℤ} {h0 : (0 : ℤ) ∈ K}
    {u u' : ℤ → V} {U : K → ℤ} (h : ∀ k ∈ K, u k = u' k) (hB : IsBusemann X K h0 u U) :
    IsBusemann X K h0 u' U := by
  have hA : ∀ w : ℕ+ → V, Admissible K u' w → Admissible K u w := fun w ⟨h1, h2⟩ =>
    ⟨h1, fun k hk => by rw [h k hk]; exact h2 k hk⟩
  refine ⟨hB.1, fun w hw k k' => ?_⟩
  have := hB.2 w (hA w hw) k k'
  rwa [h k.1 k.2, h k'.1 k'.2] at this

theorem ae_YGood (W : Weights) (X : XDPKind) : ∀ᵐ ξ ∂W.lawZ, YGood X (shiftSeq ξ 0) := by
  filter_upwards [ae_prop18_y W X, ae_y_vtx W, ae_east_admissible_tails W] with ξ h18 hy hadm
  obtain ⟨-, u, hu, hB⟩ := h18
  obtain ⟨-, hv⟩ := hy
  have hux : ∀ k ∈ Set.Ici (0 : ℤ), u k = yFam (shiftSeq ξ 0) k := fun k hk => by
    have : yVtx (shiftSeq ξ 0) k.toNat = some (hpNat (u k)) := hu k hk
    unfold yFam
    rw [this]; rfl
  refine ⟨isBusemann_congr hux hB, hadm _ _ fun k _ => ?_⟩
  obtain ⟨w, hw, -, m, hm⟩ := hv k.toNat
  exact ⟨m, by unfold yFam; rw [hw]; exact hm⟩

theorem ae_YGood_shift (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : ℤ, YGood X (shiftSeq ξ m) :=
  ae_all_shiftZ W (ae_YGood W X)

/-- `z_t` of `M_{0,∞}` is `y'_t` of `M' = M_{τ,∞}` as a plane vertex (first step `t = 1`). -/
theorem ae_z_y_same (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n c c' : ℕ, BipolarUniversality.tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧
        zVtx (shiftSeq ξ 0) 1 = some c ∧ yVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) 1 = some c' ∧
        SamePlaneVtx ξ (n + 1) c c' := by
  filter_upwards [ae_stageTau W, ae_lb_z W, ae_YDict_shift W] with ξ ⟨hL, hR, hE⟩ hlbz hY k i j hk hki hξ
  obtain ⟨n, hpos, hLn, hz, ht⟩ := hE k i j hk hki hξ
  have hxk := xk_neg_one_eq hL hk hpos hLn hz
  obtain ⟨a, -, hya, hz1⟩ := hlbz (n + 1) hxk.2 1
  obtain ⟨a'', hya'', hy1⟩ := hY ((n + 1 : ℕ) : ℤ) 1
  have : a'' = a := Subtype.ext (Option.some.inj (hya''.symm.trans hya))
  subst this
  refine ⟨n, _, _, ht, hz1, hy1, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ?_⟩
  show planeVtxOf ξ ((n + 1 : ℕ) : ℤ) (endId _ _ _) = planeVtxOf ξ 0 (endId _ _ _)
  rw [planeVtxOf_endId, planeVtxOf_endId]
  congr 2
  push_cast; ring

/-- `Y_{-1}(0) - Y_{-1}(1)`. -/
def Cfun (X : XDPKind) (ξ : ℤ → Step) : ℤ :=
  busLimZ X (shiftSeq ξ 0) 0 - busLimZ X (shiftSeq ξ 0) 1

/-- The Busemann function `Y'` of `M' = M_{τ,∞}` along its leftmost path `y'_k`. -/
def Yp (X : XDPKind) (ξ : ℤ → Step) (k : ℕ) : ℤ := busLimY X (shiftSeq ξ (tauN ξ : ℤ)) k

theorem yVtx_zero (ζ : ℕ → Step) : yVtx ζ 0 = some (endId ζ 0 false) := rfl

/-- **`C = -Y'(1)`.**  Almost surely, on `E^k_{ij}`: `Y_{-1}(0) - Y_{-1}(1) = -Y'(1)`. -/
theorem ae_Cfun_eq (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      Cfun X ξ = - Yp X ξ 1 := by
  filter_upwards [ae_stageTau W, ae_locality_E W, ae_YGood_shift W X, ae_z_y_same W]
    with ξ ⟨hL, hR, hE⟩ hloc hgood hsame k i j hk hki hξ
  obtain ⟨n, c, c', ht, hzc, hyc, Sc⟩ := hsame k i j hk hki hξ
  obtain ⟨n2, ht2, ⟨a, a', ha, ha', Sa, Fa⟩, -, hFz⟩ := hloc k i j hk hki hξ
  have hn : n2 = n := by
    have := ht2.symm.trans ht
    have h' : n2 + 1 = n + 1 := by exact_mod_cast this
    omega
  subst hn
  obtain ⟨n3, hpos, hLn, hz, ht3⟩ := hE k i j hk hki hξ
  have hn3 : n3 = n2 := by
    have := ht3.symm.trans ht2
    have h' : n3 + 1 = n2 + 1 := by exact_mod_cast this
    omega
  subst hn3
  have hxk := xk_neg_one_eq hL hk hpos hLn hz
  have haa : a = endId (shiftSeq ξ 0) (n3 + 1) false :=
    Option.some.inj (ha.symm.trans hxk.1)
  have hz0 : zVtx (shiftSeq ξ 0) 0 = some a := by
    unfold zVtx
    rw [xWest_one_eq hL hk hpos hLn hz, Option.bind_some, haa]
    rfl
  have ha'e : a' = endId (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) 0 false :=
    Option.some.inj ((ha'.symm).trans (xk_zero _))
  obtain ⟨hU, hadm⟩ := hgood ((n3 + 1 : ℕ) : ℤ)
  have hev := hU.2 _ hadm ⟨0, Set.mem_Ici.2 le_rfl⟩ ⟨1, Set.mem_Ici.2 (by norm_num)⟩
  have hR' : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) m ≤ c := by
    rw [shiftSeq_natCast]; exact hR_shiftN hR (n3 + 1)
  have hbus : busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) c a =
      busLimY X (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) 1 := by
    refine busAlong_transport (m := n3 + 1) (b' := c') (a' := a') hR (hFz 1 c hzc) Fa Sc Sa ?_
    filter_upwards [hev] with J ⟨p, q, e1, e2, e3⟩
    have h1 : yFam (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) ((⟨1, Set.mem_Ici.2 (by norm_num)⟩ : Set.Ici (0 : ℤ)) : ℤ)
        = hpOf (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) c' := by
      unfold yFam
      show hpOf _ ((yVtx _ 1).getD 0) = _
      rw [hyc]; rfl
    have h0 : yFam (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) ((⟨0, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (0 : ℤ)) : ℤ)
        = hpOf (shiftSeq ξ ((n3 + 1 : ℕ) : ℤ)) a' := by
      unfold yFam
      show hpOf _ ((yVtx _ 0).getD 0) = _
      rw [yVtx_zero, ha'e]; rfl
    rw [h1] at e1
    rw [h0] at e2
    refine ⟨p, q, e1, e2, ?_⟩
    have h00 := hU.1
    beta_reduce at e3 h00
    rw [h00] at e3
    simp only [Int.toNat_one] at e3 ⊢
    omega
  unfold Cfun Yp
  rw [tauN_eq ht]
  have e1 : busLimZ X (shiftSeq ξ 0) 1 = busAlong X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) c a := by
    unfold busLimZ
    rw [hzc, hz0]; rfl
  have e0 : busLimZ X (shiftSeq ξ 0) 0 = 0 := by
    unfold busLimZ
    rw [hz0]
    exact busAlong_self _ _ _ _
  rw [e1, e0, hbus]
  ring

end BipolarUniversality.FuncEq
end
