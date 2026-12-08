/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Zwalk

/-!
# `drawupMax`: the discrete maximal drawup `D_n` of Lemma 8.2

`paper.txt:L5058-5062`, PDF p. 79: `D_n = max_{t ∈ [0,n] ∩ ℤ} (L⁰(t) - min_{u ∈ [0,t] ∩ ℤ} L⁰(u))`, with `L⁰` the first
coordinate of the walk `Zwalk ξ` (`Z⁰(0) = 0`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `D_n = max_{t ≤ n} (L⁰(t) - min_{u ≤ t} L⁰(u))`. -/
noncomputable def drawupMax (ξ : ℤ → Step) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun t =>
    (Zwalk ξ t).1 - (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1

end BipolarUniversality
