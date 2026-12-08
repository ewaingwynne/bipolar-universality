/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagNu

/-!
# `DiagWeights.lawZ`: the law of the increments of `Z⁰`

`paper.txt:L896-899`, PDF p. 15: `Z⁰ = (L⁰, R⁰) : ℤ → ℤ²` has i.i.d. increments distributed as in (1.25). As for the
frozen `Weights.lawZ`, the law of the increment sequence `ξ j = Z⁰(j) - Z⁰(j-1)`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The law of the two-sided i.i.d. increment sequence with step law `ν⁰`. -/
noncomputable def DiagWeights.lawZ (D : DiagWeights) : Measure (ℤ → Step) :=
  Measure.infinitePi fun _ => D.nu

end BipolarUniversality
