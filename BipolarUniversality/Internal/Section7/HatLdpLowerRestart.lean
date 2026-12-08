module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpLowerFromProb
public import BipolarUniversality.Internal.Section7.HatTransfer
public import BipolarBusemann.Infrastructure.Walk.StrongMarkov

/-!
# Section 7: the restart step of Lemma 7.6 (measurability, transfer, strong Markov)

* `depsBelow_longFromEv`: the future event `LongFromEv n L0 N0` depends only on the first `n` steps, hence is
  measurable (`measurableSet_longFromEv`);
* `cellLdpLowerFrom_lawN`: `cellLdpLowerFrom` read under the one-sided law `W.lawN`;
* `lawN_restart_ge`: **restart at a stopping time.**  For a coordinate stopping time `τ`, an event `A` determined
  below `n` on `{τ = n}`, and a measurable `B`, the strong Markov property of the i.i.d. sequence
  (`strongMarkov_inter`) gives `P(A ∩ {τ < ∞} ∩ θ_τ⁻¹ B) = P(A ∩ {τ < ∞}) P(B)`, so
  `P(A ∩ {τ<∞}) ≥ 1 - a` and `P(B) ≥ 1 - b` imply `P(A ∩ {τ<∞} ∩ θ_τ⁻¹ B) ≥ 1 - (a + b)`;
* `lawN_preimage_le`: the one-sided form of the transfer to the quadrant law
  (`hat_lawN_le`: `P_N(G) ≤ μ(S)` if `G ⊆ Ẑ⁻¹ S`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct BipolarBusemann.Internal.Walk
open BipolarBusemann.Internal.Section4
open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Ball
open BipolarBusemann.Internal.LocalLimit.Exhaust
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218

theorem depsBelow_longFromEv (n L0 N0 : ℕ) : DepsBelow n (LongFromEv n L0 N0) := by
  have key : ∀ ω ω' : ℕ → Step, (∀ i < n, ω i = ω' i) → ω ∈ LongFromEv n L0 N0 →
      ω' ∈ LongFromEv n L0 N0 := by
    intro ω ω' h hω
    simp only [LongFromEv, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨l, hl, hlt, x, y, hx, hxy⟩ := hω
    have hstop : IsCoordStoppingTime (fun ζ : ℕ → Step => ladderTime l (phiL ζ)) :=
      Sec7Base.isCoordStoppingTime_comp (isCoordStoppingTime_ladderTime l) Lstep
    obtain ⟨j, hj, hjn⟩ : ∃ j : ℕ, ladderTime l (phiL ω) = (j : ℕ∞) ∧ j ≤ n := by
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hlt)
      exact ⟨j, hj.symm, by rw [← hj] at hlt; exact_mod_cast hlt⟩
    have hj' : ladderTime l (phiL ω') = (j : ℕ∞) :=
      (hstop j ω ω' (fun i hi => h i (by omega))).1 hj
    have hT : Tk ω l = j := by
      have := (ladderT_iff_ladderTime ω l j).2 hj
      simp [Tk, this]
    have hT' : Tk ω' l = j := by
      have := (ladderT_iff_ladderTime ω' l j).2 hj'
      simp [Tk, this]
    have hs : stageN ω n = stageN ω' n := stageN_congr n h
    have hsj : stageN ω j = stageN ω' j := stageN_congr j (fun i hi => h i (by omega))
    have hend : endId ω j false = endId ω' j false := by unfold endId; rw [hsj]
    refine ⟨l, hl, by rw [hj']; exact_mod_cast hjn, ?_⟩
    rw [hT']
    rw [hT, hend] at hx
    rw [← hs]
    exact ⟨x, y, hx, hxy⟩
  intro ω ω' h
  exact ⟨key ω ω' h, key ω' ω (fun i hi => (h i hi).symm)⟩

theorem measurableSet_longFromEv (n L0 N0 : ℕ) : MeasurableSet (LongFromEv n L0 N0) := by
  have : Nonempty Step := ⟨Step.east⟩
  exact (depsBelow_longFromEv n L0 N0).measurableSet

/-- The one-sided form of the transfer: a `W.lawZ`-lower bound for a pull-back through `shiftSeq · 0` is a
`W.lawN`-lower bound. -/
theorem lawZ_shift0_preimage_le (W : Weights) (F : Set (ℕ → Step)) :
    W.lawZ.real ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' F) ≤ W.lawN.real F := by
  have h : W.lawZ ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' F) ≤ W.lawN F := by
    rw [← zl_map_shift0 W]
    exact Measure.le_map_apply zl_measurable_shift0.aemeasurable F
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- `cellLdpLowerFrom` under the one-sided law. -/
theorem cellLdpLowerFrom_lawN (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, C ^ dL (gammaOf W) < (n : ℝ) →
      1 - δ / 2 ≤ W.lawN.real
        (LongFromEv n ⌊θ * √(n : ℝ)⌋₊ ⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊) := by
  obtain ⟨θ, hθ, C, hC, h⟩ := cellLdpLowerFrom W δ hδ hδ1
  exact ⟨θ, hθ, C, hC, fun n hn => (h n hn).trans (lawZ_shift0_preimage_le W _)⟩

/-- **Restart at a stopping time.** -/
theorem lawN_restart_ge (W : Weights) {τ : (ℕ → Step) → ℕ∞} {A B : Set (ℕ → Step)}
    (hA : ∀ n : ℕ, DepsBelow n (A ∩ {ω | τ ω = n})) (hB : MeasurableSet B) {a b : ℝ}
    (ha : 1 - a ≤ W.lawN.real (A ∩ {ω | τ ω ≠ ⊤})) (hb : 1 - b ≤ W.lawN.real B) :
    1 - (a + b) ≤ W.lawN.real (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) := by
  have : Nonempty Step := ⟨Step.east⟩
  have h := strongMarkov_inter (ν := W.nu) hA hB
  have h' : W.lawN (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) =
      W.lawN (A ∩ {ω | τ ω ≠ ⊤}) * W.lawN B := h
  have hreal : W.lawN.real (A ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ B}) =
      W.lawN.real (A ∩ {ω | τ ω ≠ ⊤}) * W.lawN.real B := by
    simp only [Measure.real, h', ENNReal.toReal_mul]
  rw [hreal]
  have h1 : 0 ≤ W.lawN.real (A ∩ {ω | τ ω ≠ ⊤}) := measureReal_nonneg
  have h2 : 0 ≤ W.lawN.real B := measureReal_nonneg
  have h3 : W.lawN.real (A ∩ {ω | τ ω ≠ ⊤}) ≤ 1 := measureReal_le_one
  have h4 : W.lawN.real B ≤ 1 := measureReal_le_one
  nlinarith [mul_nonneg h1 h2]

end BipolarUniversality.Section7

end
