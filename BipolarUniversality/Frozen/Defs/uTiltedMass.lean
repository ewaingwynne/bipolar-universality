/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarUniversality.Frozen.Defs.MRightMarked
public import BipolarUniversality.Frozen.Defs.uJump

/-!
# `uTiltedMass`: the unnormalized weight of (7.7)

(7.7), `paper.txt:L4745-4752`, PDF p. 75: `(U(j) - U(j-1)) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` for the pair `(m, z)`
whose marked vertex is at distance `j` from the sink.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The unnormalized mass `(U(j) - U(j-1)) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (7.7). -/
noncomputable def uTiltedMass (W : Weights) {r : ℕ} (p : MRightMarked r) : ℝ≥0∞ :=
  uJump W (p.2.2.2 : ℕ) * W.c ^ p.1 * (weight W.ω p.2.2.1 : ℝ≥0∞)

end BipolarUniversality
