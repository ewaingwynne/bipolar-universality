/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Sec5.Thm19vaTails
public import BipolarUniversality.Internal.Sec5.TailLevels
import BipolarUniversality.Frozen.Anchors.prop_4_2_i
import BipolarUniversality.Frozen.Anchors.prop_4_2_ii
import BipolarUniversality.Frozen.Anchors.prop_4_2_iii
import BipolarUniversality.Frozen.Anchors.prop_1_7_i
import BipolarUniversality.Frozen.Anchors.prop_1_7_ii
import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
import BipolarUniversality.Internal.FuncEq.Cor48

/-!
# Theorem 1.9 (va), Steps 1-2: tails of `-X(b)` and `-Y(a)`

`paper.txt:L3395-3463`.  By Propositions 1.7 and 4.2 the increments of `X` (on `k ≥ 1`) and of `Y` are
i.i.d. and a.s. `≤ -1`; with `X(0) = Y(0) = 0` a.s. the tail constants of `-X(b)`, `-Y(a)` are `b c`,
`a c'` (5.42) and `P(-Y(a) > k) ≤ C a k^{-ν}` (5.46), via `tail_levels`.
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

namespace BipolarUniversality.Sec5

theorem ae_Y_zero (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, Y ξ 0 = 0 := by
  filter_upwards [BipolarUniversality.FuncEq.ae_Y_eq W xdp Y hBY] with ξ h
  rw [h 0, BipolarUniversality.FuncEq.busLimY_zero]

theorem ae_X_zero (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, X ξ 0 = 0 := by
  filter_upwards [BipolarUniversality.FuncEq.ae_X_eq W xdp X hBX] with ξ h
  rw [h 0, BipolarUniversality.FuncEq.busLim_zero]

/-- Level tails for `Y`: `P(-Y(a) > k) = a (σ_R/σ_L) c_L k^{-ν} + o(k^{-ν})`, uniformly bounded by
`C a k^{-ν}`. -/
theorem levels_Y (W : Weights) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    {ν c : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hc : TailLim W.lawZ (fun ξ => -((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) ν c) :
    (∀ a : ℕ, TailLim W.lawZ (fun ξ => -((Y ξ a : ℤ) : ℝ)) ν (a * c)) ∧
      (∀ a : ℕ, 0 ≤ᵐ[W.lawZ] fun ξ => -((Y ξ a : ℤ) : ℝ)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ) (k : ℝ), 1 ≤ k →
        W.lawZ.real {ξ | k < -((Y ξ a : ℤ) : ℝ)} ≤ C * a * k ^ (-ν) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  set S : ℕ → (ℤ → Step) → ℝ := fun a ξ => -((Y ξ a : ℤ) : ℝ) with hS
  have hmY : ∀ a : ℕ, Measurable fun ξ => Y ξ a := fun a => (measurable_pi_apply a).comp hY
  have hmeas : ∀ r, Measurable (S r) := fun r =>
    (measurable_of_countable (fun z : ℤ => -((z : ℤ) : ℝ))).comp (hmY r)
  have hphi : Measurable (fun z : ℤ => -((z : ℤ) : ℝ)) := measurable_of_countable _
  have hDeq : ∀ r : ℕ, (fun ξ => S (r + 1) ξ - S r ξ) =
      fun ξ => -(((Y ξ (r + 1) - Y ξ r : ℤ)) : ℝ) := by
    intro r; funext ξ; simp only [hS]; push_cast; ring
  have hind : iIndepFun (fun r ξ => S (r + 1) ξ - S r ξ) W.lawZ := by
    have h1 := (prop_4_2_i W XDPKind.ldp Y hY hBY).precomp
      (g := fun r : ℕ => Nat.succPNat r) (fun a b h => Nat.succPNat_inj.1 h)
    have h2 := h1.comp (fun _ => fun z : ℤ => -((z : ℤ) : ℝ)) (fun _ => hphi)
    have hfun : (fun r ξ => S (r + 1) ξ - S r ξ) = fun r ξ =>
        (fun z : ℤ => -((z : ℤ) : ℝ))
          (Y ξ ((Nat.succPNat r : ℕ+) : ℕ) - Y ξ (((Nat.succPNat r : ℕ+) : ℕ) - 1)) := by
      funext r ξ
      simp only [hS, Nat.succPNat_coe]
      push_cast; ring
    rw [hfun]
    exact h2
  have hid : ∀ r, IdentDistrib (fun ξ => S (r + 1) ξ - S r ξ) (fun ξ => S 1 ξ - S 0 ξ)
      W.lawZ W.lawZ := by
    intro r
    have h := (prop_4_2_ii W XDPKind.ldp Y hY hBY (Nat.succPNat r)).comp hphi
    have e1 : (fun ξ => S (r + 1) ξ - S r ξ) = (fun z : ℤ => -((z : ℤ) : ℝ)) ∘
        (fun ξ => Y ξ ((Nat.succPNat r : ℕ+) : ℕ) - Y ξ (((Nat.succPNat r : ℕ+) : ℕ) - 1)) := by
      funext ξ
      simp only [hS, Nat.succPNat_coe, Function.comp_apply]
      push_cast; ring
    have e2 : (fun ξ => S 1 ξ - S 0 ξ) = (fun z : ℤ => -((z : ℤ) : ℝ)) ∘
        (fun ξ => Y ξ 1 - Y ξ 0) := by
      funext ξ
      simp only [hS, Function.comp_apply]
      push_cast; ring
    rw [e1, e2]; exact h
  have hD0 : ∀ r, 0 ≤ᵐ[W.lawZ] fun ξ => S (r + 1) ξ - S r ξ := by
    intro r
    filter_upwards [prop_4_2_iii W XDPKind.ldp Y hY hBY] with ξ h
    have h1 := (h (Nat.succPNat r)).1 rfl
    simp only [Nat.succPNat_coe] at h1
    simp only [hS, Pi.zero_apply]
    have h2 : ((Y ξ (r + 1) - Y ξ r : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hS0 : S 0 =ᵐ[W.lawZ] 0 := by
    filter_upwards [ae_Y_zero W XDPKind.ldp Y hBY] with ξ h
    simp [hS, h]
  have hc' : TailLim W.lawZ (fun ξ => S 1 ξ - S 0 ξ) ν c := by
    have : (fun ξ => S 1 ξ - S 0 ξ) = fun ξ => -((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) := by
      funext ξ; simp only [hS]; push_cast; ring
    rw [this]; exact hc
  exact tail_levels hν0 hν1 hS0 hmeas hD0 hind hid hc'



/-- Level tails for `X`: `P(-X(b) > k) = b c_L k^{-ν} + o(k^{-ν})`, uniformly bounded by `C b k^{-ν}`. -/
theorem levels_X (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    {ν c : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hc : TailLim W.lawZ (fun ξ => -((X ξ 1 - X ξ 0 : ℤ) : ℝ)) ν c) :
    (∀ b : ℕ, TailLim W.lawZ (fun ξ => -((X ξ (b : ℤ) : ℤ) : ℝ)) ν (b * c)) ∧
      (∀ b : ℕ, 0 ≤ᵐ[W.lawZ] fun ξ => -((X ξ (b : ℤ) : ℤ) : ℝ)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℕ) (k : ℝ), 1 ≤ k →
        W.lawZ.real {ξ | k < -((X ξ (b : ℤ) : ℤ) : ℝ)} ≤ C * b * k ^ (-ν) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  set S : ℕ → (ℤ → Step) → ℝ := fun b ξ => -((X ξ (b : ℤ) : ℤ) : ℝ) with hS
  have hmX : ∀ b : ℤ, Measurable fun ξ => X ξ b := fun b => (measurable_pi_apply b).comp hX
  have hphi : Measurable (fun z : ℤ => -((z : ℤ) : ℝ)) := measurable_of_countable _
  have hmeas : ∀ r, Measurable (S r) := fun r => hphi.comp (hmX (r : ℤ))
  have hind : iIndepFun (fun r ξ => S (r + 1) ξ - S r ξ) W.lawZ := by
    have h1 := (prop_1_7_i W XDPKind.ldp X hX hBX).precomp
      (g := fun r : ℕ => ((r : ℤ) + 1)) (fun a b h => by simpa using h)
    have h2 := h1.comp (fun _ => fun z : ℤ => -((z : ℤ) : ℝ)) (fun _ => hphi)
    have hfun : (fun r ξ => S (r + 1) ξ - S r ξ) = fun (r : ℕ) ξ =>
        (fun z : ℤ => -((z : ℤ) : ℝ)) (X ξ ((r : ℤ) + 1) - X ξ (((r : ℤ) + 1) - 1)) := by
      funext r ξ
      simp only [hS]
      push_cast; ring_nf
    rw [hfun]
    exact h2
  have hid : ∀ r, IdentDistrib (fun ξ => S (r + 1) ξ - S r ξ) (fun ξ => S 1 ξ - S 0 ξ)
      W.lawZ W.lawZ := by
    intro r
    have h := ((prop_1_7_ii W XDPKind.ldp X hX hBX).1 ((r : ℤ) + 1) (by omega)).comp hphi
    have e1 : (fun ξ => S (r + 1) ξ - S r ξ) = (fun z : ℤ => -((z : ℤ) : ℝ)) ∘
        (fun ξ => X ξ ((r : ℤ) + 1) - X ξ (((r : ℤ) + 1) - 1)) := by
      funext ξ
      simp only [hS, Function.comp_apply]
      push_cast; ring_nf
    have e2 : (fun ξ => S 1 ξ - S 0 ξ) = (fun z : ℤ => -((z : ℤ) : ℝ)) ∘
        (fun ξ => X ξ 1 - X ξ 0) := by
      funext ξ
      simp only [hS, Function.comp_apply]
      push_cast; ring
    rw [e1, show (fun ξ => S 1 ξ - S 0 ξ) = _ from e2]
    exact h
  have hD0 : ∀ r, 0 ≤ᵐ[W.lawZ] fun ξ => S (r + 1) ξ - S r ξ := by
    intro r
    filter_upwards [prop_1_7_iii W XDPKind.ldp X hX hBX] with ξ h
    have h1 := (h ((r : ℤ) + 1) (by omega)).1 rfl
    have h1' : X ξ ((r : ℤ) + 1) - X ξ (r : ℤ) ≤ -1 := by simpa using h1
    simp only [hS, Pi.zero_apply]
    have h2 : ((X ξ ((r : ℤ) + 1) - X ξ (r : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1'
    push_cast at h2 ⊢
    linarith
  have hS0 : S 0 =ᵐ[W.lawZ] 0 := by
    filter_upwards [ae_X_zero W XDPKind.ldp X hBX] with ξ h
    simp [hS, h]
  have hc' : TailLim W.lawZ (fun ξ => S 1 ξ - S 0 ξ) ν c := by
    have : (fun ξ => S 1 ξ - S 0 ξ) = fun ξ => -((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by
      funext ξ; simp only [hS]; push_cast; ring
    rw [this]; exact hc
  exact tail_levels hν0 hν1 hS0 hmeas hD0 hind hid hc'

end BipolarUniversality.Sec5
