/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarUniversality.Frozen.Defs.MRight

/-! # `leftTiltedMass`: the unnormalized weight of (1.22)

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The unnormalized mass `(ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (1.22). -/
noncomputable def leftTiltedMass (W : Weights) {r : ℕ} (m : MRight r) : ℝ≥0∞ :=
  ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)

end BipolarUniversality
