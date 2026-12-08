/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.BCLeft
public import BipolarUniversality.Internal.FuncEq.BCEntry
public import BipolarBusemann.Internal.Section4.Prop18QMain
public import BipolarBusemann.Internal.Section4.RecoverFinal
public import BipolarBusemann.Internal.Section4.Prop41LawMain

/-!
# `Y(J)` as a function of `hatMap` (packet P6a)

* `Afun_eq_neg_busLimY`: for every `ξ` and `J`, `A = XDP(x_0, w) - XDP(y_J, w) = -Y(J)`, where `Y = busLimY`
  is the Busemann function along the left boundary path `y_k` of `M_{0,∞}` (note `y_0 = x_0`).
  Hence `A = -Y(J)` on `E^k_{ij}` with `J = i + 1 - k`, and `A` is (almost surely) a function of `Ẑ`.
* `YG`, `measurable_YG`, `ae_busLimY_eq_YG_hatMap`: (L-A2) `Y(m)` is almost surely a measurable function of
  `hatMap (shiftSeq ξ 0)` (via `Ẑ`, `ae_Y_eq_bdPhi`, `ae_phiHT_hatMap`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Section4.Recover
  BipolarBusemann.Internal.Quadrant Filter MeasureTheory

theorem qbStepAlong_swap (X : XDPKind) (ζ : ℕ → Step) (e : ℕ → Option ℕ) (a b m : ℕ) (c : ℤ) :
    qbStepAlong X ζ e a b m = some c ↔ qbStepAlong X ζ e b a m = some (-c) := by
  rw [qbStepAlong_eq_some_iff, qbStepAlong_eq_some_iff]
  constructor
  · rintro ⟨p, q, h1, h2, h3⟩
    exact ⟨q, p, h2, h1, by omega⟩
  · rintro ⟨p, q, h1, h2, h3⟩
    exact ⟨q, p, h2, h1, by omega⟩

/-- The Busemann increment is antisymmetric. -/
theorem busAlong_neg (X : XDPKind) (ζ : ℕ → Step) (e : ℕ → Option ℕ) (a b : ℕ) :
    busAlong X ζ e b a = - busAlong X ζ e a b := by
  by_cases hex : ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e a b m = some c
  · obtain ⟨c, hc⟩ := hex
    rw [busAlong_eq_of_eventually hc,
      busAlong_eq_of_eventually (c := -c) (hc.mono fun m h => (qbStepAlong_swap X ζ e a b m c).1 h)]
  · have h2 : ¬ ∃ c : ℤ, ∀ᶠ m in atTop, qbStepAlong X ζ e b a m = some c := by
      rintro ⟨c, hc⟩
      exact hex ⟨-c, hc.mono fun m h => by
        have := (qbStepAlong_swap X ζ e b a m c).1 h
        simpa using this⟩
    rw [busAlong_eq_zero hex, busAlong_eq_zero h2]
    simp

/-- **`A = -Y(J)`**, for every `J`: `A = XDP(x_0, w) - XDP(y_J, w)`. -/
theorem Afun_eq_neg_busLimY (X : XDPKind) (ξ : ℤ → Step) (J : ℕ) :
    Afun X ξ J = - busLimY X (shiftSeq ξ 0) J := by
  unfold Afun busLimY
  rw [xk_zero, Option.getD_some, yVtx_zero, Option.getD_some, endId_zero_false]
  exact busAlong_neg X (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)) _ _

/-- `Y(m)` read off a (possibly undefined) map through `Φ̂` and `bdPhi`. -/
def YG (X : XDPKind) (m : ℕ) : Option LocalMap → ℤ
  | none => 0
  | some x => bdPhi X (PhiHT x) m

theorem measurable_YG (X : XDPKind) (m : ℕ) : Measurable (YG X m) := by
  intro T hT
  change MeasurableSet (some ⁻¹' (YG X m ⁻¹' T))
  have : some ⁻¹' (YG X m ⁻¹' T) = (fun x => bdPhi X (PhiHT x) m) ⁻¹' T := rfl
  rw [this]
  exact (((measurable_pi_apply m).comp ((measurable_bdPhi X).comp measurable_PhiHT))) hT

/-- (L-A2): almost surely `Y(m)` is the function `YG` of `hatMap (shiftSeq ξ 0)`. -/
theorem ae_busLimY_eq_YG_hatMap (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ m : ℕ, busLimY X (shiftSeq ξ 0) m = YG X m (hatMap (shiftSeq ξ 0)) := by
  have hY := ae_Y_eq_bdPhi W X (fun ξ k => busLimY X (shiftSeq ξ 0) k) (by
    filter_upwards [BipolarBusemann.Internal.Section4.ae_prop18_y W X] with ξ h using h.2)
  filter_upwards [hY, ae_phiHT_hatMap W] with ξ h1 ⟨x, hx, hφ⟩ m
  rw [hx]
  change _ = bdPhi X (PhiHT x) m
  rw [hφ, ← h1]

end BipolarUniversality.FuncEq
end
