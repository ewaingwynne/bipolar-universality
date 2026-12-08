/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.uTiltedTotal
public import BipolarUniversality.Frozen.Defs.instMeasurableSpaceMRightMarked

/-!
# `uTiltedLaw`: the `U`-left-tilted map with a marked left boundary vertex (Definition 7.2)

(7.7), `paper.txt:L4739-4757`, PDF p. 75.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 7.2: the law (7.7) of `(M(r), z(r))`. -/
noncomputable def uTiltedLaw (W : Weights) (r : ℕ) : Measure (MRightMarked r) :=
  (uTiltedTotal W r)⁻¹ • Measure.sum fun p => uTiltedMass W p • Measure.dirac p

end BipolarUniversality
