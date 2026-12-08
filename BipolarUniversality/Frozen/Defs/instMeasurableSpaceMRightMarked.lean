/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.MRightMarked

/-!
# The discrete measurable structure on marked maps

Definition 7.2, `paper.txt:L4739-4755`, PDF p. 75.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Marked maps carry the discrete σ-algebra. -/
instance instMeasurableSpaceMRightMarked (r : ℕ) : MeasurableSpace (MRightMarked r) := ⊤

end BipolarUniversality
