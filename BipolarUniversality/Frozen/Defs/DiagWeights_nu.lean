/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.DiagWeights_nuMass

/-! # `DiagWeights.nu`: the step law `ν⁰`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The step distribution `ν⁰` on `I`, as a sum of Dirac masses. -/
noncomputable def DiagWeights.nu (D : DiagWeights) : Measure Step :=
  Measure.sum fun s => D.nuMass s • Measure.dirac s

end BipolarUniversality
