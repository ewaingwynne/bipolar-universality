/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarUniversality.Frozen.Defs.DiagWeights_c

/-! # `DiagWeights.nuMass`: the step masses `ν⁰` of (1.25)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The masses of `ν⁰` on the step set `I`. -/
noncomputable def DiagWeights.nuMass (D : DiagWeights) : Step → ℝ≥0∞
  | .east => D.c
  | .face x y => D.c * (D.ω y.succPNat x.succPNat : ℝ≥0∞)

end BipolarUniversality
