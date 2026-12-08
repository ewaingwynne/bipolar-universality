/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.leftTiltedTotal
public import BipolarUniversality.Frozen.Defs.instMeasurableSpaceMRight

/-!
# `leftTiltedLaw`: the left-tilted Ω-weighted map `M̃(r)` (Definition 1.10)

(1.22), `paper.txt:L540-560`, PDF p. 10: `P[M̃(r) = m] = (ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)} / C̃_r` for
`m ∈ M_r`. Formalized as the normalized sum of weighted Dirac masses on `MRight r`; that it is a probability measure
is the anchor `def_1_10_prob`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Definition 1.10: the law (1.22) of the left-tilted Ω-weighted bipolar-oriented planar map with right boundary
length `r`. -/
noncomputable def leftTiltedLaw (W : Weights) (r : ℕ) : Measure (MRight r) :=
  (leftTiltedTotal W r)⁻¹ • Measure.sum fun m => leftTiltedMass W m • Measure.dirac m

end BipolarUniversality
