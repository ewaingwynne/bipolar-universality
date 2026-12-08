/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.FirstStepCases

/-!
# First-step analysis, part 5: almost sure forms of the three cases (packet P7)

Almost surely (for `ξ ~ W.lawZ`, `ζ = shiftSeq ξ 0`, first step `ζ 0`) and for the canonical Busemann
functions `busLim`, `busLimY`, `busLimZ`:

* `ae_zero_face`: first step `face x y`, `x ≥ 1`: `S = X(1) - Y(1) = 0` (Case 3);
* `ae_case2`: first step `face 0 y`: `S = X'(y+1) - Y'(1)` for `ζ' = shiftN 1 ζ` (Case 2);
* `ae_case1`: first step `east` and `ζ' ∈ E^1_{ij}`: `S = -X'(-1) + (Z'(0) - Z'(1))`;
* `ae_zero_east`: first step `east` and `ζ'` in no `E^1_{ij}`, `i ≥ 1`: `S = 0`.

`ae_case1` transports the facts of `ae_z_y_same` for the shifted two-sided sequence
`i ↦ ξ (i + 1)` (`measurePreserving_shiftZ`) to `ξ` through their vertex-id forms.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
  MeasureTheory BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct

theorem shiftSeq_shiftZ (ξ : ℤ → Step) (m a : ℤ) :
    shiftSeq (fun i : ℤ => ξ (i + m)) a = shiftSeq ξ (a + m) := by
  funext i
  simp only [shiftSeq]
  congr 1
  ring

theorem shiftSeq_shiftZ_zero (ξ : ℤ → Step) :
    shiftSeq (fun i : ℤ => ξ (i + 1)) 0 = shiftN 1 (shiftSeq ξ 0) := by
  funext i
  simp only [shiftSeq, shiftN]
  congr 1
  push_cast
  ring

theorem exists_exit {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) :
    ∃ n x y k : ℕ, 1 ≤ k ∧ (∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) ∧ (ZwalkN ζ n).1 = (x : ℤ) - k ∧
      ζ n = Step.face x y := by
  classical
  have hex : ∃ m : ℕ, (ZwalkN ζ m).1 < 0 := by
    obtain ⟨m, hm⟩ := hL (-1)
    exact ⟨m, by omega⟩
  set m0 := Nat.find hex with hm0
  have hspec : (ZwalkN ζ m0).1 < 0 := Nat.find_spec hex
  have hmin : ∀ m < m0, 0 ≤ (ZwalkN ζ m).1 := fun m hm => by
    have := Nat.find_min hex hm
    push Not at this
    exact this
  have hpos0 : m0 ≠ 0 := by
    intro h0
    rw [h0] at hspec
    simp [ZwalkN] at hspec
  obtain ⟨n, hn⟩ : ∃ n, m0 = n + 1 := ⟨m0 - 1, by omega⟩
  have hLn : 0 ≤ (ZwalkN ζ n).1 := hmin n (by omega)
  rw [hn, ZwalkN_succ] at hspec
  cases hz : ζ n with
  | east =>
    rw [hz] at hspec
    simp [Step.vec] at hspec
    omega
  | face x y =>
    rw [hz] at hspec
    simp only [Step.vec, Prod.fst_add] at hspec
    refine ⟨n, x, y, ((x : ℤ) - (ZwalkN ζ n).1).toNat, by omega, fun m hm => hmin m (by omega), by omega, hz⟩


theorem ae_zero_face (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ x y : ℕ, 1 ≤ x → shiftSeq ξ 0 0 = Step.face x y →
      busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 = 0 := by
  filter_upwards [ae_hL_hR W] with ξ h x y hx hz
  exact S_zero_face h.1 h.2 hx hz

theorem ae_zero_east (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, shiftSeq ξ 0 0 = Step.east →
      (∀ i j : ℕ, 1 ≤ i → shiftN 1 (shiftSeq ξ 0) ∉ EsetN 1 i j) →
      busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 = 0 := by
  filter_upwards [ae_hL_hR W] with ξ h hz hE
  have hL1 := hL_shiftN_east h.1 hz
  obtain ⟨n, x, y, k, hk, hpos, hLn, hf⟩ := exists_exit hL1
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · exfalso
    have hk1 : k = 1 := by omega
    subst hk1
    have hx : 1 ≤ x := by
      have := hpos n le_rfl
      omega
    refine hE x y hx (mem_EsetN_iff.2 ⟨n, ⟨hpos, ?_⟩, hf⟩)
    rw [hLn]; push_cast [Nat.cast_sub hx]; ring
  · exact S_zero_east h.1 h.2 hz hk2 hpos hLn (by simpa [shiftN] using hf)

theorem ae_case2 (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ y : ℕ, shiftSeq ξ 0 0 = Step.face 0 y →
      busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 =
        busLim X (shiftN 1 (shiftSeq ξ 0)) ((y + 1 : ℕ) : ℤ) -
          busLimY X (shiftN 1 (shiftSeq ξ 0)) 1 := by
  filter_upwards [ae_busGood W X, ae_YGood W X, ae_busGood_shift W X, ae_YGood_shift W X,
    ae_hL_hR W] with ξ hB hY hB1 hY1 hLR y hz
  have := case2_sub hB hY (hB1 ((1 : ℕ) : ℤ)) (hY1 ((1 : ℕ) : ℤ)) hLR.1 hz
  rwa [shiftSeq_natCast] at this


theorem ae_case1 (W : Weights) (X : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, shiftSeq ξ 0 0 = Step.east → ∀ i j : ℕ, 1 ≤ i →
      shiftN 1 (shiftSeq ξ 0) ∈ EsetN 1 i j →
      busLim X (shiftSeq ξ 0) 1 - busLimY X (shiftSeq ξ 0) 1 =
        -busLim X (shiftN 1 (shiftSeq ξ 0)) (-1) +
          (busLimZ X (shiftN 1 (shiftSeq ξ 0)) 0 - busLimZ X (shiftN 1 (shiftSeq ξ 0)) 1) := by
  have hzy := (measurePreserving_shiftZ W 1).quasiMeasurePreserving.ae (ae_z_y_same W)
  have hst := (measurePreserving_shiftZ W 1).quasiMeasurePreserving.ae (ae_stageTau W)
  filter_upwards [ae_busGood W X, ae_YGood W X, ae_busGood_shift W X, ae_ZGood_shift W X,
    ae_hL_hR W, hzy, hst] with ξ hB hY hB1 hZ1 hLR hzy hst hz i j hi hE
  set ξ1 : ℤ → Step := fun i : ℤ => ξ (i + 1) with hξ1
  have e0 : shiftSeq ξ1 0 = shiftN 1 (shiftSeq ξ 0) := shiftSeq_shiftZ_zero ξ
  have e1 : shiftSeq ξ ((1 : ℕ) : ℤ) = shiftN 1 (shiftSeq ξ 0) := shiftSeq_natCast ξ 1
  have hEE : ξ1 ∈ BipolarUniversality.EEvent 1 i j := by
    rw [mem_EEvent_iff 1 i j le_rfl hi, e0]; exact hE
  obtain ⟨-, -, hS⟩ := hst
  obtain ⟨n, hpos, hLn, hzn, htau⟩ := hS 1 i j le_rfl hi hEE
  obtain ⟨n', c, c', htau', hzc, hyc, hsame⟩ := hzy 1 i j le_rfl hi hEE
  have hnn : n' = n := by
    have := htau'.symm.trans htau
    have h' : n' + 1 = n + 1 := by exact_mod_cast this
    omega
  subst hnn
  rw [e0] at hpos hLn hzn hzc
  have hLn' : (ZwalkN (shiftN 1 (shiftSeq ξ 0)) n').1 = (i : ℤ) - 1 := by simpa using hLn
  have := case1_sub (X := X) hB hY (hB1 ((1 : ℕ) : ℤ)) (hZ1 ((1 : ℕ) : ℤ)) hLR.1 hz (n := n') (i := i)
    (j := j) hpos hLn' hzn ?_
  · rw [e1] at this; exact this
  · intro t0 hy0
    have e2 : shiftSeq ξ1 ((n' + 1 : ℕ) : ℤ) = shiftN (n' + 2) (shiftSeq ξ 0) := by
      rw [shiftSeq_shiftZ]
      funext i'
      simp only [shiftSeq, shiftN]
      congr 1
      push_cast
      ring
    rw [← e2] at hy0
    have hc' : c' = endId (shiftSeq ξ1 ((n' + 1 : ℕ) : ℤ)) t0 true :=
      Option.some.inj (hyc.symm.trans hy0)
    obtain ⟨hcu, -, hpl⟩ := hsame
    rw [hc', planeVtxOf_endId] at hpl
    have hend := endId_of_planeVtxOf ξ1 0 (k := n' + 1 + t0) (σ := true) hcu (by
      rw [← hpl]
      congr 2
      push_cast; ring)
    rw [e0] at hend
    rw [e1, hend]
    exact hzc

end BipolarUniversality.FuncEq

end
