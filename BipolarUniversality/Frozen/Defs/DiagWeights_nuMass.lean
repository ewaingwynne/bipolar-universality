/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarUniversality.Frozen.Defs.DiagWeights_c

/-!
# `DiagWeights.nuMass`: the step masses `ν⁰` of (1.25)

(1.25), `paper.txt:L886-894`, PDF p. 15: `ν⁰(1,-1) = c`, `ν⁰(-h,h) = c ω⁰_{h+1,h+1}`. Written for all steps
`(-x, y)` exactly as the frozen `Weights.nuMass` ((1.6)): `ν⁰(-x,y) = c ω⁰_{y+1,x+1}`, which vanishes off the diagonal.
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
