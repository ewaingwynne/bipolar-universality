/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedMass

/-!
# `uTiltedTotal`: the normalizing constant `C_r` of (7.7)

`paper.txt:L4752-4757`, PDF p. 75.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `C_r`, the total unnormalized mass of (7.7). -/
noncomputable def uTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' p : MRightMarked r, uTiltedMass W p

end BipolarUniversality
